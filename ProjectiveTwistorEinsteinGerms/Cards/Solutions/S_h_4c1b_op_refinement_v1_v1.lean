module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1b_op_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b1_darboux_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1a_cal_restrict_and_comp_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Proof of Appendix H.4 Block C1b (`S_h_4c1b_op_refinement_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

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
    (_h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (_h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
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
    (_h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (_h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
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
  refine Prod.ext rfl (by ext i; fin_cases i <;> simp only [f1ContactToPhase, Matrix.cons_val_zero, mul_inv_rev] <;> ring)


private lemma h4c1_symplect_id {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactSymplect id (fun _ => 1) q = q := by
  ext i
  · fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact]
  · fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]

/-- Extract a finite buffered ball cover `(m, ref, center, rad)` of the compact sky `O.Q x0`
preserving `O.modPatch` coverage (`OpIsLocallyStandardModuleAtV2` Clause 1.4). -/


private lemma h4c1_extract_finite_ball_cover {ι : Type} (O : IndependentOperatorTuple ι)
    {W : Set MPt} {x0 : MPt} (hx0 : x0 ∈ W)
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hQ_hol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => O.Q y.1 ab1 ab2 y.2))
    (_ : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x0)
    (hCov : ∀ (ab1 ab2 : Bool) (q : ℂ × ℂ), ∃ i : ι,
      let τ := O.modPatch i
      (ab1 ≠ τ.1 → q.1 ≠ 0) ∧ (ab2 ≠ τ.2 → q.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) i) :
    ∃ (m : ℕ) (ref : Fin m → ι) (center : Fin m → P9Pt) (rad : Fin m → ℝ),
      (∀ a : Fin m, 0 < rad a ∧ Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a)) ∧
      (∀ (ab1 ab2 : Bool) (q : ℂ × ℂ), ∃ a : Fin m,
        let τ := O.modPatch (ref a)
        (ab1 ≠ τ.1 → q.1 ≠ 0) ∧ (ab2 ≠ τ.2 → q.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) (ref a) ∧
        atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) (ref a) ∈
          Metric.ball (center a) (rad a)) := by
  let D1 : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK_D1 : IsCompact D1 := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hChart : ∀ (ab1 ab2 : Bool), ∃ (L : List (ι × P9Pt × ℝ)),
      (∀ t ∈ L, 0 < t.2.2 ∧ Metric.closedBall t.2.1 t.2.2 ⊆ O.UY t.1) ∧
      ∀ w ∈ D1, ∃ t ∈ L,
        let τ := O.modPatch t.1
        (ab1 ≠ τ.1 → w.1 ≠ 0) ∧ (ab2 ≠ τ.2 → w.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w)) t.1 ∧
        atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w)) t.1 ∈ Metric.ball t.2.1 t.2.2 := by
    intro ab1 ab2
    have hloc : ∀ w ∈ D1, ∃ (i : ι) (c : P9Pt) (r δ : ℝ),
        0 < r ∧ 0 < δ ∧ Metric.closedBall c r ⊆ O.UY i ∧
        ∀ w' ∈ Metric.ball w δ,
          let τ := O.modPatch i
          (ab1 ≠ τ.1 → w'.1 ≠ 0) ∧ (ab2 ≠ τ.2 → w'.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w')) i ∧
          atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w')) i ∈ Metric.ball c r := by
      intro w _
      obtain ⟨i, hne1, hne2, hIn⟩ := hCov ab1 ab2 w
      let τ := O.modPatch i
      let q0 : ℂ × ℂ := p1p1Coord (ab1, ab2) τ w
      let c : P9Pt := atlasCoord O.phiY (O.Q x0 τ.1 τ.2 q0) i
      have hcU : c ∈ O.UY i := (hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ _ hIn)
      obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp (hAt.1 i) c hcU
      let r : ℝ := r0 / 2
      have hr_pos : 0 < r := half_pos hr0_pos
      have hr_cl : Metric.closedBall c r ⊆ O.UY i :=
        (Metric.closedBall_subset_ball (half_lt_self hr0_pos)).trans hr0_sub
      have hCont_p1 : ContinuousAt (p1p1Coord (ab1, ab2) τ) w := by
        refine ContinuousAt.prodMk ?_ ?_
        · dsimp only [p1p1Coord, p1FactorCoord]
          by_cases h1 : ab1 = τ.1
          · simp only [h1, ↓reduceIte]; exact continuous_fst.continuousAt
          · simp only [h1, ↓reduceIte]; exact continuous_fst.continuousAt.inv₀ (hne1 h1)
        · dsimp only [p1p1Coord, p1FactorCoord]
          by_cases h2 : ab2 = τ.2
          · simp only [h2, ↓reduceIte]; exact continuous_snd.continuousAt
          · simp only [h2, ↓reduceIte]; exact continuous_snd.continuousAt.inv₀ (hne2 h2)
      have hIn_ev := h4c1_atlas_inChart_open hAt (hQ_hol τ.1 τ.2) (y := (x0, q0)) ⟨hx0, trivial⟩ hIn
      have hDiff := h4c1_atlasCoord_diffAt hAt (hQ_hol τ.1 τ.2) (y := (x0, q0)) ⟨hx0, trivial⟩ hIn
      have hComp_cont : ContinuousAt (fun w' => (x0, p1p1Coord (ab1, ab2) τ w')) w :=
        continuousAt_const.prodMk hCont_p1
      have hEv_in := hComp_cont.eventually hIn_ev
      have hEv_mem := hComp_cont.eventually (hDiff.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds c hr_pos))
      have hEv_ne1 : ∀ᶠ w' : ℂ × ℂ in 𝓝 w, ab1 ≠ τ.1 → w'.1 ≠ 0 := by
        by_cases h1 : ab1 = τ.1
        · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
        · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hne1 h1))] with w' hw' _
          exact hw'
      have hEv_ne2 : ∀ᶠ w' : ℂ × ℂ in 𝓝 w, ab2 ≠ τ.2 → w'.2 ≠ 0 := by
        by_cases h2 : ab2 = τ.2
        · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
        · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hne2 h2))] with w' hw' _
          exact hw'
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hEv_ne1.and (hEv_ne2.and (hEv_in.and hEv_mem)))
      exact ⟨i, c, r, δ, hr_pos, hδ_pos, hr_cl, fun w' hw' => hδ (Metric.mem_ball.mp hw')⟩
    choose if_ cf rf δf hrf hδf hcl hcov using hloc
    obtain ⟨i0, _⟩ := hCov false false (0, 0)
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨F, hF_cov⟩ := hK_D1.elim_nhds_subcover (fun w => if h : w ∈ D1 then Metric.ball w (δf w h) else ∅)
      (fun w hw => by rw [dite_eq_left hw]; exact Metric.ball_mem_nhds w (hδf w hw))
    let F' : Finset (ℂ × ℂ) := F.filter (fun w => w ∈ D1)
    let L : List (ι × P9Pt × ℝ) := F'.toList.map fun w =>
      if h : w ∈ D1 then (if_ w h, cf w h, rf w h) else (i0, 0, 1)
    refine ⟨L, ?_, ?_⟩
    · intro t ht
      rw [List.mem_map] at ht
      obtain ⟨w, hwL, rfl⟩ := ht
      have hwD : w ∈ D1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hwL)).2
      rw [dite_eq_left hwD]; exact ⟨hrf w hwD, hcl w hwD⟩
    · intro w hw
      have hmem := hF_cov.2 hw; simp only [Set.mem_iUnion] at hmem
      obtain ⟨w0, hw0F, hbw⟩ := hmem
      by_cases hw0D : w0 ∈ D1
      · rw [dite_eq_left hw0D] at hbw
        refine ⟨(if_ w0 hw0D, cf w0 hw0D, rf w0 hw0D), ?_, hcov w0 hw0D w hbw⟩
        rw [List.mem_map]
        exact ⟨w0, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hw0F, hw0D⟩), by rw [dite_eq_left hw0D]⟩
      · simp [hw0D] at hbw
  choose Lf hLf_ok hLf_cov using hChart
  let L_all : List (ι × P9Pt × ℝ) := Lf false false ++ Lf false true ++ Lf true false ++ Lf true true
  refine ⟨L_all.length, fun a => (L_all.get a).1, fun a => (L_all.get a).2.1, fun a => (L_all.get a).2.2, ?_, ?_⟩
  · intro a
    have hmem : L_all.get a ∈ L_all := List.get_mem L_all a
    simp only [L_all, List.mem_append] at hmem
    rcases hmem with ((h | h) | h) | h
    · exact hLf_ok false false _ h
    · exact hLf_ok false true _ h
    · exact hLf_ok true false _ h
    · exact hLf_ok true true _ h
  · intro ab1 ab2 q
    obtain ⟨ab1', ab2', w, hw1, hw2, hSame_p1⟩ := h4c1_p1p1_unit_rep ab1 ab2 q
    have hwD : w ∈ D1 := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw1,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hw2⟩
    obtain ⟨t, htL, hne1', hne2', hIn', hMem'⟩ := hLf_cov ab1' ab2' w hwD
    have ht_all : t ∈ L_all := by
      simp only [L_all, List.mem_append]
      cases ab1' <;> cases ab2'
      · exact Or.inl (Or.inl (Or.inl htL))
      · exact Or.inl (Or.inl (Or.inr htL))
      · exact Or.inl (Or.inr htL)
      · exact Or.inr htL
    obtain ⟨a, ha_eq⟩ := List.mem_iff_get.mp ht_all
    let τ := O.modPatch (L_all.get a).1
    have hSame_τ : P1P1Same ab1 ab2 q τ.1 τ.2 (p1p1Coord (ab1', ab2') τ w) :=
      h4c1_p1p1Same_trans hSame_p1
        (h4c1_p1p1Same_coord (ab1', ab2') τ w (by dsimp only [τ]; rw [ha_eq]; exact hne1') (by dsimp only [τ]; rw [ha_eq]; exact hne2'))
    obtain ⟨hne1, hne2, hCoordEq⟩ := h4c1_p1p1Same_eq_coord (σ := (ab1, ab2)) (τ := τ) hSame_τ
    refine ⟨a, hne1, hne2, ?_, ?_⟩
    · dsimp only; rw [← hCoordEq]; dsimp only [τ]; rw [ha_eq]; exact hIn'
    · dsimp only; rw [← hCoordEq]; dsimp only [τ]; rw [ha_eq]; exact hMem'

/-- Restrict an `IsIndependentOperatorObjectV2 Lam O` along any finite open refinement
`(κ, ref, U')` satisfying `O.modPatch`-aligned coverage on `O.Q 0` (and optionally also at a
moving point `x2` with `h4IsOpLocalDataNear O x2`). -/


private lemma h4c1_op_restrict (h4c1a : T_h_4c1a_cal_restrict_and_comp_v1) {Lam : ℂ} {ι κ : Type} [Fintype κ] [Nonempty κ]
    {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    (ref : κ → ι) (U' : κ → Set P9Pt)
    (hOU' : ∀ a, IsOpen (U' a)) (hSubU' : ∀ a, U' a ⊆ O.UY (ref a))
    (hCov0_patch : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
      let τ := O.modPatch (ref a)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
      atlasCoord O.phiY (O.Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a) :
    ∃ (O' : IndependentOperatorTuple κ)
      (h_to : CalibratedAffineHom ι κ) (h_from : CalibratedAffineHom κ ι),
      IsIndependentOperatorObjectV2 Lam O' ∧
      IsOpFiniteRefinementV2 O O' ref ∧
      (h4HasOrder0SymbolLaw O → h4HasOrder0SymbolLaw O') ∧
      O'.UY = U' ∧
      (∀ a b, O'.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U' a ∧ O.phiY (ref a) (ref b) y ∈ U' b}) ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
        (h4CompAffHom (opToCalibratedAffine O') h_to h_from)
        (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O') (opToCalibratedAffine O')
        (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
        (idCalibratedAffineHom (opToCalibratedAffine O')) ∧
      (∀ x2 : MPt, h4IsOpLocalDataNear O x2 →
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
          let τ := O.modPatch (ref a)
          (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
          atlasCoord O.phiY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a) →
        h4IsOpLocalDataNear O' x2 ∧
        h4IsOpRefinementNear O O' ref x2 ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart O.OY (O.Q x2 ab1 ab2 z) i →
          atlasCoord O.phiY (O.Q x2 ab1 ab2 z) i ∈ h_to.Vsrc i) ∧
        (∀ᶠ x in 𝓝 x2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f
            (O.Q x ab1 ab2 z) (O'.Q x ab1 ab2 z) ∧
          ∀ (i : ι) (a : κ), AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
            let y := atlasCoord O.phiY (O.Q x ab1 ab2 z) i
            y ∈ h_to.Vsrc i → AtlasInChart O'.OY (h_to.f (i, y)) a →
            AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
            O'.tau x ab1 ab2 z a = (h_to.unit i a y)⁻¹ * O.tau x ab1 ab2 z i + h_to.shift i a y)) := by
  have ⟨hSQ, hSheaf, hTriple, hDarb, hU_sec, hO_sym, hO3_map, hO4_map, hPhaseCov,
    hU1_mem, hU1_diag, hU1_coc, hCal, hMod, hMarg⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hSky0 : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0 := hCal.1.2.2.2.self_of_nhds
  have hCov0 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
      AtlasInChart O.OY (O.Q 0 ab1 ab2 z) (ref a) ∧
      atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref a) ∈ U' a := by
    intro ab1 ab2 z
    obtain ⟨a, hne1, hne2, hIn, hMem⟩ := hCov0_patch ab1 ab2 z
    let τ := O.modPatch (ref a)
    have hSame := hSky0.1 ab1 ab2 z τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)
      (h4c1_p1p1Same_coord (ab1, ab2) τ z hne1 hne2)
    have hc := hAt.2.2.2.2.2.2.1 _ _ (ref a) _ hSame.1 (by rw [hSame.2]; exact hIn)
    exact ⟨a, hc.1, by dsimp only [atlasCoord]; rw [← hc.2, hSame.2]; exact hMem⟩
  obtain ⟨C', h_to, h_from, W_cov, hC', _, hU'_eq, hO'_eq0, hPhi'_eq0, hAlpha'_eq0, hc'_eq0, ha'_eq0,
    htau'_eq, he0', hbeta0', hW_cov_nhds, hW_cov_open, hW_cov_Q, hQ'_pt,
    hto_b, hfrom_b, hto_Vsrc, hto_us, hto_maps, hCmp_to, hCmp_from, hGerm_O, hGerm_O'⟩ :=
    h4c1a.1 Lam ι κ (opToCalibratedAffine O) ref U' hCal hOU' hSubU' hCov0
  have hO'_eq : ∀ a b, C'.O a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U' a ∧ O.phiY (ref a) (ref b) y ∈ U' b} := hO'_eq0
  have hPhi'_eq : ∀ a b, C'.phi a b = O.phiY (ref a) (ref b) := hPhi'_eq0
  have hAlpha'_eq : ∀ a, C'.alpha a = O.alphaY (ref a) := hAlpha'_eq0
  have hc'_eq : ∀ a b, C'.c a b = O.cY (ref a) (ref b) := hc'_eq0
  have ha'_eq : ∀ a b, C'.a a b = O.u1Shift (ref a) (ref b) := ha'_eq0
  let UOp' : κ → Set F1PhasePt := fun a => {q ∈ O.UOp (ref a) | f1PhaseToContact q ∈ U' a}
  let OOp' : κ → κ → Set F1PhasePt := fun a b => {q ∈ O.OOp (ref a) (ref b) | f1PhaseToContact q ∈ C'.O a b}
  let O3Op' : κ → κ → κ → Set F1PhasePt := fun a b c =>
    {q ∈ O.O3Op (ref a) (ref b) (ref c) |
      q ∈ OOp' a b ∧ f1ContactSymplect (C'.phi a b) (C'.c a b) q ∈ OOp' b c ∧ q ∈ OOp' a c}
  let O4Op' : κ → κ → κ → κ → Set F1PhasePt := fun a b c d =>
    {q ∈ O.O4Op (ref a) (ref b) (ref c) (ref d) |
      q ∈ O3Op' a b c ∧ q ∈ O3Op' a c d ∧ q ∈ O3Op' a b d ∧
      f1ContactSymplect (C'.phi a b) (C'.c a b) q ∈ O3Op' b c d}
  let O' : IndependentOperatorTuple κ :=
    { UOp := UOp'
      OOp := OOp'
      O3Op := O3Op'
      O4Op := O4Op'
      phiOp := fun a b => O.phiOp (ref a) (ref b)
      COp := fun a b c => O.COp (ref a) (ref b) (ref c)
      UY := C'.U
      OY := C'.O
      phiY := C'.phi
      alphaY := C'.alpha
      cY := C'.c
      u1Torsor := fun a b => O.u1Torsor (ref a) (ref b)
      u1Shift := C'.a
      Q := C'.Q
      tau := C'.tau
      e0 := C'.e0
      beta0 := C'.beta0
      modPatch := fun a => O.modPatch (ref a)
      modDom := fun x a => {pt : (ℂ × ℂ) × ℂ | pt.2 ≠ 0 ∧ AtlasInChart C'.O (C'.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) a}
      modAct := fun x a => O.modAct x (ref a)
      tauMod := fun x a b => O.tauMod x (ref a) (ref b)
      rootTrans := fun a b => O.rootTrans (ref a) (ref b)
      rootSquareId := fun a b => O.rootSquareId (ref a) (ref b)
      baseCanonFactor := fun a b => O.baseCanonFactor (ref a) (ref b)
      totalCanonCocycle := fun a b => O.totalCanonCocycle (ref a) (ref b)
      coneLocSys := O.coneLocSys
      coneFrame := O.coneFrame
      skyFrame := fun x a => O.skyFrame x (ref a) }
  have hOpToCal : opToCalibratedAffine O' = C' := by cases C'; rfl
  have hAt' : IsHoloAtlas 5 C'.U C'.O C'.phi := hC'.1.1
  have hc_ne : ∀ i j, ∀ y ∈ O.OY i j, O.cY i j y ≠ 0 := by
    intro i j y hy h0
    have h1 := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 _ _ hy)
    rw [h0, mul_zero, hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact one_ne_zero h1.symm
  -- Openness and conicity of UOp', OOp', O3Op', O4Op'
  have hUOp'_open : ∀ a, IsOpen (UOp' a) := fun a =>
    (h4c1_phaseToContact_continuousOn.mono (hU_sec (ref a)).1).isOpen_inter_preimage (hSQ.1 (ref a)).1 (hOU' a)
  have hUOp'_conic : ∀ a, f1IsConic (UOp' a) := fun a q hq c hc =>
    ⟨(hSQ.1 (ref a)).2 q hq.1 c hc, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp'_open : ∀ a b, IsOpen (OOp' a b) := fun a b =>
    (h4c1_phaseToContact_continuousOn.mono ((hSQ.2.1 (ref a) (ref b)).2.2.trans (hU_sec (ref a)).1)).isOpen_inter_preimage
      (hSQ.2.1 (ref a) (ref b)).1 (hAt'.2.1 a b).1
  have hOOp'_conic : ∀ a b, f1IsConic (OOp' a b) := fun a b q hq c hc =>
    ⟨(hSQ.2.1 (ref a) (ref b)).2.1 q hq.1 c hc, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp'_sub : ∀ a b, OOp' a b ⊆ UOp' a := fun a b q hq =>
    ⟨(hSQ.2.1 (ref a) (ref b)).2.2 hq.1, by rw [← hU'_eq]; exact (hAt'.2.1 a b).2 hq.2⟩
  have hOOp'_sym : ∀ a b, Set.MapsTo (f1ContactSymplect (C'.phi a b) (C'.c a b)) (OOp' a b) (OOp' b a) := by
    intro a b q hq
    rw [hPhi'_eq, hc'_eq]
    have hqSec : q ∈ f1ConicSector := (hU_sec (ref a)).1 ((hSQ.2.1 (ref a) (ref b)).2.2 hq.1)
    have hqO : f1PhaseToContact q ∈ O.OY (ref a) (ref b) := (hO_sym (ref a) (ref b)).1 hq.1
    refine ⟨(hO_sym (ref a) (ref b)).2 hq.1, ?_⟩
    rw [h4c1_phaseToContact_symplect _ _ hqSec (hc_ne _ _ _ hqO), ← hPhi'_eq a b]
    exact hAt'.2.2.2.2.1 a b hq.2
  have hSym_cont : ∀ a b, ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b)) (OOp' a b) := by
    intro a b; rw [hPhi'_eq, hc'_eq]
    exact h4c1_symplect_continuousOn
      (fun q hq => (hU_sec (ref a)).1 ((hSQ.2.1 (ref a) (ref b)).2.2 hq.1))
      (fun q hq => (hO_sym (ref a) (ref b)).1 hq.1)
      (hAt.2.2.2.1 (ref a) (ref b)).continuousOn
      (hCon.1.1 (ref a) (ref b)).continuousOn (hc_ne (ref a) (ref b))
  have hO3Op'_open : ∀ a b c, IsOpen (O3Op' a b c) := by
    intro a b c
    have h1 : IsOpen ((O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c)) :=
      ((hSQ.2.2.1 (ref a) (ref b) (ref c)).1.inter (hOOp'_open a b)).inter (hOOp'_open a c)
    have h2 : ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b))
        (O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c) :=
      (hSym_cont a b).mono fun _ h => h.1.2
    have heq : O3Op' a b c = (O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c) ∩
        (f1ContactSymplect (C'.phi a b) (C'.c a b)) ⁻¹' OOp' b c := by
      ext q; simp only [O3Op', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [heq]; exact h2.isOpen_inter_preimage h1 (hOOp'_open b c)
  have hO3Op'_conic : ∀ a b c, f1IsConic (O3Op' a b c) := fun a b c q hq lam hlam =>
    ⟨(hSQ.2.2.1 (ref a) (ref b) (ref c)).2.1 q hq.1 lam hlam,
     hOOp'_conic a b q hq.2.1 lam hlam,
     by rw [h4c1_symplect_conic _ _ hlam]; exact hOOp'_conic b c _ hq.2.2.1 lam hlam,
     hOOp'_conic a c q hq.2.2.2 lam hlam⟩
  have hO4Op'_open : ∀ a b c d, IsOpen (O4Op' a b c d) := by
    intro a b c d
    have h1 : IsOpen (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) :=
      (((hSQ.2.2.2.1 _ _ _ _).1.inter (hO3Op'_open a b c)).inter (hO3Op'_open a c d)).inter (hO3Op'_open a b d)
    have h2 : ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b))
        (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) :=
      (hSym_cont a b).mono fun _ h => h.1.1.2.2.1
    have heq : O4Op' a b c d = (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) ∩
        (f1ContactSymplect (C'.phi a b) (C'.c a b)) ⁻¹' O3Op' b c d := by
      ext q; simp only [O4Op', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [heq]; exact h2.isOpen_inter_preimage h1 (hO3Op'_open b c d)
  have hO4Op'_conic : ∀ a b c d, f1IsConic (O4Op' a b c d) := fun a b c d q hq lam hlam =>
    ⟨(hSQ.2.2.2.1 _ _ _ _).2.1 q hq.1 lam hlam,
     hO3Op'_conic a b c q hq.2.1 lam hlam,
     hO3Op'_conic a c d q hq.2.2.1 lam hlam,
     hO3Op'_conic a b d q hq.2.2.2.1 lam hlam,
     by rw [h4c1_symplect_conic _ _ hlam]; exact hO3Op'_conic b c d _ hq.2.2.2.2 lam hlam⟩
  -- Structured quantization and sheaf-locality for O'
  have hSQ' : f1IsStructuredQuantization O'.UOp O'.OOp O'.O3Op O'.O4Op O'.phiOp O'.COp
      (opClassicalSymbolMap O'.phiY O'.cY) := by
    have hClass_eq : ∀ a b, opClassicalSymbolMap O'.phiY O'.cY a b =
        fun f q => f (f1ContactSymplect (O.phiY (ref a) (ref b)) (O.cY (ref a) (ref b)) q) := by
      intro a b; funext f q; dsimp only [opClassicalSymbolMap, O']; rw [hPhi'_eq, hc'_eq]
    refine ⟨fun a => ⟨hUOp'_open a, hUOp'_conic a⟩,
      fun a b => ⟨hOOp'_open a b, hOOp'_conic a b, hOOp'_sub a b⟩,
      fun a b c => ⟨hO3Op'_open a b c, hO3Op'_conic a b c, fun _ h => h.2.1, fun _ h => h.2.2.2⟩,
      fun a b c d => ⟨hO4Op'_open a b c d, hO4Op'_conic a b c d,
        fun _ h => h.2.1, fun _ h => h.2.2.1, fun _ h => h.2.2.2.1⟩,
      fun a b => by
        rw [hClass_eq]; exact hSheaf (ref a) (ref b) (UOp' b) (OOp' a b)
          (hUOp'_open b) (hUOp'_conic b) (fun _ h => h.1)
          (hOOp'_open a b) (hOOp'_conic a b) (fun _ h => h.1)
          (fun q hq => hOOp'_sub b a (by simpa only [hPhi'_eq, hc'_eq] using hOOp'_sym a b hq)),
      fun a b c => by
        rw [hClass_eq]; exact hSheaf (ref a) (ref b) (OOp' b c) (O3Op' a b c)
          (hOOp'_open b c) (hOOp'_conic b c) (fun _ h => (hSQ.2.1 _ _).2.2 h.1)
          (hO3Op'_open a b c) (hO3Op'_conic a b c) (fun _ h => h.2.1.1)
          (fun q hq => by simpa only [hPhi'_eq, hc'_eq] using hq.2.2.1),
      fun a b c d => by
        rw [hClass_eq]; exact hSheaf (ref a) (ref b) (O3Op' b c d) (O4Op' a b c d)
          (hO3Op'_open b c d) (hO3Op'_conic b c d) (fun _ h => (hSQ.2.1 _ _).2.2 h.2.1.1)
          (hO4Op'_open a b c d) (hO4Op'_conic a b c d) (fun _ h => h.2.1.2.1.1)
          (fun q hq => by simpa only [hPhi'_eq, hc'_eq] using hq.2.2.2.2),
      fun a b c => ?_, fun a b c m P hP => ?_, fun a b c d => ?_⟩
    · have hC := hSQ.2.2.2.2.2.2.2.1 (ref a) (ref b) (ref c)
      have hSub : O3Op' a b c ⊆ O.O3Op (ref a) (ref b) (ref c) := fun _ h => h.1
      have hAna : f1ZIsAnalytic 0 (O3Op' a b c) (O.COp (ref a) (ref b) (ref c)) :=
        ⟨fun d hd q hq => hC.1.1 d hd q (hSub hq),
         hO3Op'_open a b c, hO3Op'_conic a b c,
         fun r => ⟨(hC.1.2.2.2.1 r).1.mono hSub, fun q hq => (hC.1.2.2.2.1 r).2 q (hSub hq)⟩,
         fun K hK hKsub => hC.1.2.2.2.2 K hK (hKsub.trans hSub)⟩
      exact ⟨hAna, ⟨fun d hd q hq => hC.2.1.1 d hd q (hSub hq), fun q hq => hC.2.1.2 q (hSub hq)⟩,
        fun d q hq => hC.2.2.1 d q (hSub hq), fun d q hq => hC.2.2.2 d q (hSub hq)⟩
    · exact hTriple (ref a) (ref b) (ref c) (UOp' c) (O3Op' a b c)
        (hUOp'_open c) (hUOp'_conic c) (fun _ h => h.1)
        (hO3Op'_open a b c) (hO3Op'_conic a b c) (fun _ h => h.1)
        (fun q hq => hOOp'_sub c a (by simpa only [hPhi'_eq, hc'_eq] using hOOp'_sym a c hq.2.2.2)) m P hP
    · intro k q hq; exact hSQ.2.2.2.2.2.2.2.2.2 (ref a) (ref b) (ref c) (ref d) k q hq.1
  -- Reusable helper: OpIsLocallyStandardModuleAtV2 O' x whenever x has full local data & patch cover
  have hModAt_transfer : ∀ (x : MPt) (Wx : Set MPt), IsOpen Wx → x ∈ Wx →
      (∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (Wx ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => O.Q y.1 ab1 ab2 y.2)) →
      IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x →
      OpIsLocallyStandardModuleAtV2 O x →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
        (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j)) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
        let τ := O.modPatch (ref a)
        (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
        atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a) →
      OpIsLocallyStandardModuleAtV2 O' x ∧
      (h4HasOrder0SymbolLawAt O x → h4HasOrder0SymbolLawAt O' x) ∧
      (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ), AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a)) := by
    intro x Wx hOWx hxW hQ_hol_x hSky_x hMod_x hCov_x hPatch_x
    have hCov_x_U' : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
        AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) ∈ U' a := by
      intro ab1 ab2 z
      obtain ⟨a, hne1, hne2, hIn, hMem⟩ := hPatch_x ab1 ab2 z
      let τ := O.modPatch (ref a)
      have hSame := hSky_x.1 ab1 ab2 z τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)
        (h4c1_p1p1Same_coord (ab1, ab2) τ z hne1 hne2)
      have hc := hAt.2.2.2.2.2.2.1 _ _ (ref a) _ hSame.1 (by rw [hSame.2]; exact hIn)
      exact ⟨a, hc.1, by dsimp only [atlasCoord]; rw [← hc.2, hSame.2]; exact hMem⟩
    have hCoord_x : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ), AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) := by
      intro ab1 ab2 z a hIn
      have hpt := hQ'_pt x ab1 ab2 z (hCov_x_U' ab1 ab2 z)
      have hS : AtlasSame O.OY O.phiY (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) := hpt.2.2 a hIn
      have hinv := hAt.2.2.2.2.2.1 (ref a) (O.Q x ab1 ab2 z).1 _ hS.1
      rw [hS.2] at hinv
      exact ⟨((hpt.2.1 a).mp hIn).1, hinv.symm⟩
    have hDom_sub : ∀ a, O'.modDom x a ⊆ O.modDom x (ref a) := by
      intro a ⟨q, t⟩ ⟨ht, hIn⟩
      exact (hMod_x.2.1 (ref a) q t).mpr ⟨ht, (hCoord_x _ _ q a hIn).1⟩
    have hDom_open : ∀ a, IsOpen (O'.modDom x a) := by
      intro a; rw [Metric.isOpen_iff]; intro ⟨q, t⟩ ⟨ht, hIn⟩
      have hInO : AtlasInChart O.OY (O.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 q) (ref a) ∧
          atlasCoord O.phiY (O.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 q) (ref a) ∈ U' a :=
        ((hQ'_pt x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 q (hCov_x_U' _ _ q)).2.1 a).mp hIn
      have hIn_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
        (h4c1_atlas_inChart_open hAt (hQ_hol_x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2) (y := (x, q)) ⟨hxW, trivial⟩ hInO.1)
      have hDiff := (h4c1_atlasCoord_diffAt hAt (hQ_hol_x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2) (y := (x, q)) ⟨hxW, trivial⟩ hInO.1).comp q
        ((differentiableAt_const x).prodMk differentiableAt_id)
      have hMem_ev := hDiff.continuousAt.preimage_mem_nhds ((hOU' a).mem_nhds hInO.2)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (Filter.inter_mem ((continuous_snd.continuousAt (x := (q, t))).preimage_mem_nhds (isOpen_ne.mem_nhds ht))
          ((continuous_fst.continuousAt (x := (q, t))).eventually (Filter.inter_mem hIn_ev hMem_ev)))
      refine ⟨δ, hδ_pos, fun ⟨q', t'⟩ hqt' => ?_⟩
      obtain ⟨ht', hIn', hMem'⟩ := hδ (Metric.mem_ball.mp hqt')
      exact ⟨ht', ((hQ'_pt x _ _ q' (hCov_x_U' _ _ q')).2.1 a).mpr ⟨hIn', hMem'⟩⟩
    have hLift_to_O : ∀ a U W, OpModDomLiftsInto O' x a U W → OpModDomLiftsInto O x (ref a) U W := by
      intro a U W ⟨hOU, hCU, hUsub, hOW, hCW, hWsub, hL⟩
      refine ⟨hOU, hCU, hUsub.trans (fun _ h => h.1), hOW, hCW, hWsub.trans (hDom_sub a), fun pt hpt => ?_⟩
      obtain ⟨hIn', hMem⟩ := hL pt hpt
      have hC := hCoord_x _ _ pt.1 a hIn'
      exact ⟨hC.1, by rwa [← hC.2]⟩
    have hOv_sub : ∀ a b, opModDomOv O' x a b ⊆ opModDomOv O x (ref a) (ref b) := fun a b pt h =>
      ⟨hDom_sub a h.1, h.2.1, h.2.2.1, (hCoord_x _ _ pt.1 a h.2.2.2.1).1, (hCoord_x _ _ pt.1 b h.2.2.2.2.1).1,
       by rw [← (hCoord_x _ _ pt.1 a h.2.2.2.1).2]; exact h.2.2.2.2.2.1.1, hDom_sub b h.2.2.2.2.2.2⟩
    have hDom3_sub : ∀ a b c, opModDom3 O' x a b c ⊆ opModDom3 O x (ref a) (ref b) (ref c) := fun a b c pt h =>
      ⟨⟨hOv_sub a b h.1.1, hOv_sub a c h.1.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
       (hCoord_x _ _ pt.1 c h.2.2.2.2.2.1).1,
       by rw [← (hCoord_x _ _ pt.1 a h.1.1.2.2.2.1).2]; exact h.2.2.2.2.2.2.1.1,
       hOv_sub b c h.2.2.2.2.2.2.2⟩
    have hOv_to_O : ∀ a b W_src W_tgt, OpModOvPair O' x a b W_src W_tgt →
        OpModOvPair O x (ref a) (ref b) W_src W_tgt := by
      intro a b W_src W_tgt ⟨hOs, hCs, hSub_s, hOt, hCt, hSub_t, hMap⟩
      exact ⟨hOs, hCs, hSub_s.trans (hOv_sub b a), hOt, hCt, hSub_t.trans (hOv_sub a b), hMap⟩
    have hModAt' : OpIsLocallyStandardModuleAtV2 O' x := by
      refine ⟨fun a => ⟨hDom_open a, fun pt hpt => ⟨hpt.1, fun c hc => ⟨mul_ne_zero hc hpt.1, hpt.2⟩⟩⟩,
        fun a q t => Iff.rfl,
        fun a pt hpt => ?_,
        fun ab1 ab2 q => ?_,
        fun a U W m d P1 P2 m1 m2 hL => hMod_x.2.2.2.2.1 (ref a) U W m d P1 P2 m1 m2 (hLift_to_O a U W hL),
        fun a U W m d P v hL => hMod_x.2.2.2.2.2.1 (ref a) U W m d P v (hLift_to_O a U W hL),
        fun a U W d v hL => hMod_x.2.2.2.2.2.2.1 (ref a) U W d v (hLift_to_O a U W hL),
        fun a U W m1 m2 d P Q v hL => hMod_x.2.2.2.2.2.2.2.1 (ref a) U W m1 m2 d P Q v (hLift_to_O a U W hL),
        fun a U W m d P1 P2 v hL => hMod_x.2.2.2.2.2.2.2.2.1 (ref a) U W m d P1 P2 v (hLift_to_O a U W hL),
        fun a U W m d c P v hL => hMod_x.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d c P v (hLift_to_O a U W hL),
        fun a U W m d P m1 m2 hL => hMod_x.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d P m1 m2 (hLift_to_O a U W hL),
        fun a U W m d c P v hL => hMod_x.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d c P v (hLift_to_O a U W hL),
        fun a U W P v hL => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W P v (hLift_to_O a U W hL),
        ?_,
        fun a b W_src W_tgt hOv => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) W_src W_tgt (hOv_to_O a b W_src W_tgt hOv),
        fun a b => ?_,
        fun a b U_src U_tgt W_src W_tgt hOv hLs hLt hUt hMap => ?_,
        fun a W d v hOv => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) W d v (hOv_to_O a a W W hOv),
        fun a b c W_k W_3 hWk hWk_sub hW3 hW3_sub hMap => ?_,
        fun a b q t hqt => ?_,
        fun a pt hpt => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) pt (hDom_sub a hpt),
        fun a b pt hpt => ?_⟩
      · have hC := hCoord_x _ _ pt.1 a hpt.2
        have hMemU' := ((hQ'_pt x _ _ pt.1 (hCov_x_U' _ _ pt.1)).2.1 a).mp hpt.2 |>.2
        exact ⟨by rw [hC.2]; exact (hCov_x _ _ pt.1 pt.2 hpt.1).1 (ref a) hC.1,
          by rw [h4c1_phaseToContact_contactToPhase _ hpt.1, hC.2]; exact hMemU'⟩
      · obtain ⟨a, hne1, hne2, hIn, hMem⟩ := hPatch_x ab1 ab2 q
        exact ⟨a, hne1, hne2, ((hQ'_pt x _ _ _ (hCov_x_U' _ _ _)).2.1 a).mpr ⟨hIn, hMem⟩⟩
      · -- Clause (3): shrink local straightening tube into U' a
        intro a pt0 hpt0
        obtain ⟨V, rZ, rTh, φ_st, straight, iso, isoInv, hOV, hPreV, hq0V, hrZ, hrTh,
          hVdom, hAna_st, hMap_st, hHom_st, hSymp_st, hLam0_st, hSheaf_st, hIso_st⟩ :=
          hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) pt0 (hDom_sub a hpt0)
        let q0 : H3ModQ := ![pt0.1.1, pt0.1.2]
        have hIn_a := hpt0.2
        have hInO : AtlasInChart O.OY (O.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt0.1) (ref a) ∧
            atlasCoord O.phiY (O.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt0.1) (ref a) ∈ U' a :=
          ((hQ'_pt x _ _ pt0.1 (hCov_x_U' _ _ pt0.1)).2.1 a).mp hIn_a
        have hq0_dom : ∀ᶠ q : H3ModQ in 𝓝 q0, q ∈ V ∧
            AtlasInChart O.OY (O.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 (q 0, q 1)) (ref a) ∧
            atlasCoord O.phiY (O.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 (q 0, q 1)) (ref a) ∈ U' a := by
          have hCont_q : ContinuousAt (fun q : H3ModQ => (x, (q 0, q 1))) q0 :=
            continuousAt_const.prodMk ((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt)
          have hIn_ev := hCont_q.eventually (h4c1_atlas_inChart_open hAt (hQ_hol_x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2) (y := (x, pt0.1)) ⟨hxW, trivial⟩ hInO.1)
          have hDiff := h4c1_atlasCoord_diffAt hAt (hQ_hol_x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2) (y := (x, pt0.1)) ⟨hxW, trivial⟩ hInO.1
          have hMem_ev := hCont_q.eventually (hDiff.continuousAt.preimage_mem_nhds ((hOU' a).mem_nhds hInO.2))
          exact Filter.inter_mem (hOV.mem_nhds hq0V) (Filter.inter_mem hIn_ev hMem_ev)
        obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.eventually_nhds_iff.mp hq0_dom
        let pt_std : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
        have hpt_std_mem : pt_std ∈ h3Tube V rZ rTh := by
          refine ⟨by simp [pt_std], ?_, by simp [pt_std, hrZ], by simp [pt_std, hrTh], by simp [pt_std, hrTh]⟩
          have heq : h3BaseQ pt_std = q0 := by ext i; fin_cases i <;> rfl
          simpa only [heq] using hq0V
        have hpt_std_lam : pt_std ∈ h3Lambda0Set := by
          refine ⟨by simp [pt_std], by simp [pt_std], by simp [pt_std], by simp [pt_std]⟩
        obtain ⟨t', ht'_ne, hφ_std⟩ := hLam0_st pt_std ⟨hpt_std_mem, hpt_std_lam⟩
        have hφ_std_y : f1PhaseToContact (φ_st pt_std) ∈ U' a := by
          rw [hφ_std, h4c1_phaseToContact_contactToPhase _ ht'_ne]
          have hq2 : (h3BaseQ pt_std 0, h3BaseQ pt_std 1) = pt0.1 := rfl
          rw [hq2]; exact hInO.2
        have hCont_p2c : ContinuousAt (fun w => f1PhaseToContact (φ_st w)) pt_std :=
          (h4c1_phaseToContact_continuousOn.continuousAt
            (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd) |>.mem_nhds
              ((hU_sec (ref a)).1 (hMap_st hpt_std_mem)))).comp
            (hAna_st pt_std hpt_std_mem).continuousAt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
          (hCont_p2c.preimage_mem_nhds ((hOU' a).mem_nhds hφ_std_y))
        let ε : ℝ := min ε1 (δ / 2)
        let rZ' : ℝ := min rZ (δ / 2)
        let rTh' : ℝ := min rTh (δ / 2)
        have hε_pos : 0 < ε := lt_min hε1_pos (half_pos hδ_pos)
        have hrZ'_pos : 0 < rZ' := lt_min hrZ (half_pos hδ_pos)
        have hrTh'_pos : 0 < rTh' := lt_min hrTh (half_pos hδ_pos)
        let V' : Set H3ModQ := Metric.ball q0 ε
        have hV'_sub : V' ⊆ V := fun q hq => (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))).1
        have hTube_sub : h3Tube V' rZ' rTh' ⊆ h3Tube V rZ rTh := fun w hw =>
          ⟨hw.1, hV'_sub hw.2.1, lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
           lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
        have hMap_UOp' : Set.MapsTo φ_st (h3Tube V' rZ' rTh') (UOp' a) := by
          intro w hw
          refine ⟨hMap_st (hTube_sub hw), ?_⟩
          have hp0 : w.2 0 ≠ 0 := hw.1
          let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
          have hdist : dist wn pt_std < δ := by
            rw [Prod.dist_eq]
            refine max_lt ?_ ?_
            · rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
              · simpa [wn, pt_std, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · have hq := Metric.mem_ball.mp hw.2.1
                have h0 := (dist_le_pi_dist (![w.1 1, w.1 2] : H3ModQ) q0 0).trans_lt hq
                exact h0.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · have hq := Metric.mem_ball.mp hw.2.1
                have h1 := (dist_le_pi_dist (![w.1 1, w.1 2] : H3ModQ) q0 1).trans_lt hq
                exact h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
              · simp [wn, pt_std, inv_mul_cancel₀ hp0, hδ_pos]
              · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh' := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
                simpa [wn, pt_std, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh' := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
                simpa [wn, pt_std, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          have hMem := hδ hdist
          have hHom := hHom_st w (hTube_sub hw) (w.2 0)⁻¹ (inv_ne_zero hp0)
          dsimp only [wn] at hMem; rw [hHom, h4c1_phaseToContact_conic (inv_ne_zero hp0)] at hMem
          exact hMem
        refine ⟨V', rZ', rTh', φ_st, straight, iso, isoInv,
          Metric.isOpen_ball, (convex_ball q0 ε).isPreconnected, Metric.mem_ball_self hε_pos,
          hrZ'_pos, hrTh'_pos, ?_, hAna_st.mono hTube_sub, hMap_UOp',
          fun q hq => hHom_st q (hTube_sub hq), fun q hq => hSymp_st q (hTube_sub hq),
          fun q ⟨hq1, hq2⟩ => ?_,
          fun V1 V2 hOV1 hCV1 hV1sub hOV2 hCV2 hV2sub hM =>
            hSheaf_st V1 V2 hOV1 hCV1 (hV1sub.trans fun _ h => h.1) hOV2 hCV2 (hV2sub.trans hTube_sub) hM,
          fun V'' hOV'' hV''sub => ?_⟩
        · intro q hq t ht
          have hq1 := hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))
          exact ⟨ht, ((hQ'_pt x _ _ (q 0, q 1) (hCov_x_U' _ _ _)).2.1 a).mpr hq1.2⟩
        · obtain ⟨t'', ht''_ne, hφ''⟩ := hLam0_st q ⟨hTube_sub hq1, hq2⟩
          have hq1_mem := hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq1.2.1) (min_le_left _ _))
          have hIn'' : AtlasInChart C'.O (C'.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 (h3BaseQ q 0, h3BaseQ q 1)) a :=
            ((hQ'_pt x _ _ _ (hCov_x_U' _ _ _)).2.1 a).mpr hq1_mem.2
          exact ⟨t'', ht''_ne, by rw [hφ'', (hCoord_x _ _ _ a hIn'').2]⟩
        · have hW_eq : {pt ∈ O'.modDom x a | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} =
              {pt ∈ O.modDom x (ref a) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} := by
            ext ⟨q, t⟩; simp only [Set.mem_ofPred_eq]
            refine ⟨fun ⟨h1, h2⟩ => ⟨hDom_sub a h1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
            have hq1 := hε1 (lt_of_lt_of_le (Metric.mem_ball.mp (hV''sub h2)) (min_le_left _ _))
            exact ⟨((hMod_x.2.1 (ref a) q t).mp h1).1, ((hQ'_pt x _ _ q (hCov_x_U' _ _ q)).2.1 a).mpr hq1.2⟩
          have hIso'' := hIso_st V'' hOV'' (hV''sub.trans hV'_sub)
          rw [hW_eq]
          refine ⟨hIso''.1, hIso''.2.1, hIso''.2.2.1, hIso''.2.2.2.1, hIso''.2.2.2.2.1,
            fun U' rZ1 rTh1 hrZ1 hrZ1' hrTh1 hrTh1' hOU' hCU' hU'sub hM =>
              hIso''.2.2.2.2.2 U' rZ1 rTh1 hrZ1 (hrZ1'.trans (min_le_left _ _)) hrTh1
                (hrTh1'.trans (min_le_left _ _)) hOU' hCU' (hU'sub.trans fun _ h => h.1) hM⟩
      · obtain ⟨inv, hinv⟩ := hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b)
        exact ⟨inv, fun W_src W_tgt h1 h2 => hinv W_src W_tgt (hOv_to_O a b W_src W_tgt h1) (hOv_to_O b a W_tgt W_src h2)⟩
      · exact hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) U_src U_tgt W_src W_tgt
          (hOv_to_O a b W_src W_tgt hOv) (hLift_to_O b U_src W_src hLs) (hLift_to_O a U_tgt W_tgt hLt)
          (hUt.trans fun _ h => h.1) (by simpa only [O', hPhi'_eq, hc'_eq] using hMap)
      · exact hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) (ref c) W_k W_3 hWk
          (fun pt hpt => ⟨hOv_sub c b (hWk_sub hpt).1, hOv_sub c a (hWk_sub hpt).2⟩)
          hW3 (hW3_sub.trans (hDom3_sub a b c)) hMap
      · exact hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) q t (hOv_sub a b hqt)
      · dsimp only [O']; rw [hc'_eq, (hCoord_x _ _ pt.1 a hpt.1.2).2]
        exact hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ref a) (ref b) pt (hOv_sub a b hpt)
    refine ⟨hModAt', fun hSym0 a U W P v hL hP hv pt hpt => ?_, hDom_sub, hCoord_x⟩
    have h1 := hSym0 (ref a) U W P v (hLift_to_O a U W hL) hP hv pt hpt
    dsimp only [O'] at h1 ⊢
    rw [(hCoord_x _ _ pt.1 a (hL.2.2.2.2.2.2 pt hpt).1).2]
    exact h1
  -- Helper: patch-aligned open coverage propagates from x0 to an open neighborhood W_p ∈ 𝓝 x0!
  have hPatch_nbhd : ∀ (x0 : MPt) (Wx : Set MPt), IsOpen Wx → x0 ∈ Wx →
      (∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (Wx ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => O.Q y.1 ab1 ab2 y.2)) →
      (∀ x ∈ Wx, IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
        let τ := O.modPatch (ref a)
        (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
        atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a) →
      ∃ Wp : Set MPt, Wp ∈ 𝓝 x0 ∧ IsOpen Wp ∧ Wp ⊆ Wx ∧
        ∀ x ∈ Wp, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
          let τ := O.modPatch (ref a)
          (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
          atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a := by
    intro x0 Wx hOWx hx0W hQ_hol_x hSky_x hP0
    let D1 : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
    have hK_D1 : IsCompact D1 := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
    have hChart : ∀ (ab1 ab2 : Bool), ∃ δ > 0, Metric.ball x0 δ ⊆ Wx ∧
        ∀ x ∈ Metric.ball x0 δ, ∀ w ∈ D1, ∃ a : κ,
          let τ := O.modPatch (ref a)
          (ab1 ≠ τ.1 → w.1 ≠ 0) ∧ (ab2 ≠ τ.2 → w.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w)) (ref a) ∧
          atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w)) (ref a) ∈ U' a := by
      intro ab1 ab2
      have hloc : ∀ w ∈ D1, ∃ (a : κ) (δw : ℝ), 0 < δw ∧ Metric.ball x0 δw ⊆ Wx ∧
          ∀ x ∈ Metric.ball x0 δw, ∀ w' ∈ Metric.ball w δw,
            let τ := O.modPatch (ref a)
            (ab1 ≠ τ.1 → w'.1 ≠ 0) ∧ (ab2 ≠ τ.2 → w'.2 ≠ 0) ∧
            AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w')) (ref a) ∧
            atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w')) (ref a) ∈ U' a := by
        intro w _
        obtain ⟨a, hne1, hne2, hIn, hMem⟩ := hP0 ab1 ab2 w
        let τ := O.modPatch (ref a)
        have hCont_p1 : ContinuousAt (fun p : MPt × (ℂ × ℂ) => (p.1, p1p1Coord (ab1, ab2) τ p.2)) (x0, w) := by
          refine continuous_fst.continuousAt.prodMk (ContinuousAt.prodMk ?_ ?_)
          · dsimp only [p1p1Coord, p1FactorCoord]; by_cases h1 : ab1 = τ.1
            · simp only [h1, ↓reduceIte]; exact (continuous_fst.comp continuous_snd).continuousAt
            · simp only [h1, ↓reduceIte]; exact (continuous_fst.comp continuous_snd).continuousAt.inv₀ (hne1 h1)
          · dsimp only [p1p1Coord, p1FactorCoord]; by_cases h2 : ab2 = τ.2
            · simp only [h2, ↓reduceIte]; exact (continuous_snd.comp continuous_snd).continuousAt
            · simp only [h2, ↓reduceIte]; exact (continuous_snd.comp continuous_snd).continuousAt.inv₀ (hne2 h2)
        have hIn_ev := hCont_p1.eventually (h4c1_atlas_inChart_open hAt (hQ_hol_x τ.1 τ.2) (y := (x0, p1p1Coord (ab1, ab2) τ w)) ⟨hx0W, trivial⟩ hIn)
        have hDiff := h4c1_atlasCoord_diffAt hAt (hQ_hol_x τ.1 τ.2) (y := (x0, p1p1Coord (ab1, ab2) τ w)) ⟨hx0W, trivial⟩ hIn
        have hMem_ev := hCont_p1.eventually (hDiff.continuousAt.preimage_mem_nhds ((hOU' a).mem_nhds hMem))
        have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, w), p.1 ∈ Wx :=
          continuous_fst.continuousAt.eventually (hOWx.mem_nhds hx0W)
        have hNe1 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, w), ab1 ≠ τ.1 → p.2.1 ≠ 0 := by
          by_cases h1 : ab1 = τ.1
          · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
          · filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hne1 h1))] with p hp _; exact hp
        have hNe2 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, w), ab2 ≠ τ.2 → p.2.2 ≠ 0 := by
          by_cases h2 : ab2 = τ.2
          · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
          · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hne2 h2))] with p hp _; exact hp
        obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hW_ev.and (hNe1.and (hNe2.and (hIn_ev.and hMem_ev))))
        refine ⟨a, r, hr_pos, fun x hx => ?_, fun x hx w' hw' => ?_⟩
        · have hd : dist (x, w) (x0, w) < r := by rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hx) hr_pos
          exact (hr hd).1
        · have hd : dist (x, w') (x0, w) < r := by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hw')
          exact (hr hd).2
      choose af δf hδf hWf hCovf using hloc
      obtain ⟨F, hF_cov⟩ := hK_D1.elim_nhds_subcover (fun w => if h : w ∈ D1 then Metric.ball w (δf w h) else ∅)
        (fun w hw => by rw [dite_eq_left hw]; exact Metric.ball_mem_nhds w (hδf w hw))
      let F' : Finset (ℂ × ℂ) := F.filter (fun w => w ∈ D1)
      have hF'_ne : F'.Nonempty := by
        have h00 : ((0 : ℂ), (0 : ℂ)) ∈ D1 := ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩
        have hmem := hF_cov.2 h00; simp only [Set.mem_iUnion] at hmem
        obtain ⟨w, hwF, hbw⟩ := hmem
        by_cases hwD : w ∈ D1
        · exact ⟨w, Finset.mem_filter.mpr ⟨hwF, hwD⟩⟩
        · simp [hwD] at hbw
      let δ_min : ℝ := F'.inf' hF'_ne fun w => if h : w ∈ D1 then δf w h else 1
      have hδ_pos : 0 < δ_min := by
        rw [Finset.lt_inf'_iff]; intro w hw
        have hwD := (Finset.mem_filter.mp hw).2; rw [dite_eq_left hwD]; exact hδf w hwD
      obtain ⟨w0, hw0⟩ := hF'_ne
      have hw0D := (Finset.mem_filter.mp hw0).2
      have hle0 : δ_min ≤ δf w0 hw0D := by
        have := Finset.inf'_le (f := fun w => if h : w ∈ D1 then δf w h else 1) hw0; rwa [dite_eq_left hw0D] at this
      refine ⟨δ_min, hδ_pos, (Metric.ball_subset_ball hle0).trans (hWf w0 hw0D), fun x hx w hw => ?_⟩
      have hmem := hF_cov.2 hw; simp only [Set.mem_iUnion] at hmem
      obtain ⟨w1, hw1F, hbw⟩ := hmem
      by_cases hw1D : w1 ∈ D1
      · rw [dite_eq_left hw1D] at hbw
        have hle : δ_min ≤ δf w1 hw1D := by
          have := Finset.inf'_le (f := fun w => if h : w ∈ D1 then δf w h else 1) (Finset.mem_filter.mpr ⟨hw1F, hw1D⟩)
          rwa [dite_eq_left hw1D] at this
        exact ⟨af w1 hw1D, hCovf w1 hw1D x (Metric.ball_subset_ball hle hx) w hbw⟩
      · simp [hw1D] at hbw
    choose δc hδc_pos hδc_sub hδc_cov using hChart
    let δ : ℝ := min (min (δc false false) (δc false true)) (min (δc true false) (δc true true))
    have hδ_pos : 0 < δ := lt_min (lt_min (hδc_pos false false) (hδc_pos false true))
      (lt_min (hδc_pos true false) (hδc_pos true true))
    have hδ_le : ∀ a b : Bool, δ ≤ δc a b := fun a b => by
      cases a <;> cases b
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨Metric.ball x0 δ, Metric.ball_mem_nhds x0 hδ_pos, Metric.isOpen_ball,
      (Metric.ball_subset_ball (hδ_le false false)).trans (hδc_sub false false), fun x hx ab1 ab2 z => ?_⟩
    obtain ⟨ab1', ab2', w, hw1, hw2, hSame_p1⟩ := h4c1_p1p1_unit_rep ab1 ab2 z
    have hwD : w ∈ D1 := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw1,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hw2⟩
    obtain ⟨a, hne1', hne2', hIn', hMem'⟩ := hδc_cov ab1' ab2' x (Metric.ball_subset_ball (hδ_le ab1' ab2') hx) w hwD
    let τ := O.modPatch (ref a)
    have hSame_τ := h4c1_p1p1Same_trans hSame_p1 (h4c1_p1p1Same_coord (ab1', ab2') τ w hne1' hne2')
    obtain ⟨hne1, hne2, hCoordEq⟩ := h4c1_p1p1Same_eq_coord (σ := (ab1, ab2)) (τ := τ) hSame_τ
    exact ⟨a, hne1, hne2, by rw [← hCoordEq]; exact hIn', by rw [← hCoordEq]; exact hMem'⟩
  -- Build open neighborhood W0 around 0
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hCal.1.2.2.1
  obtain ⟨W_hol_o, hW_hol_sub, hW_hol_is, h0_hol⟩ := mem_nhds_iff.mp hW_hol_nhds
  obtain ⟨W_sky_o, hW_sky_sub, hW_sky_is, h0_sky⟩ := mem_nhds_iff.mp hCal.1.2.2.2
  obtain ⟨W_covO, hW_covO_nhds, hW_covO_is, hCovO_at⟩ := hPhaseCov
  obtain ⟨W_modO, hW_modO_nhds, hW_modO_is, hModO_at, hSkyFrame_ana, hRoot_ana, hRoot_diag,
    hRoot_coc, hRoot_p1, hBase_ana, hBase_diag, hBase_coc, hCone_sys, hCone_ana, hFrame_ana,
    hFrame_ne, hConeH⟩ := hMod
  obtain ⟨W_p0, hWp0_nhds, hWp0_is, hWp0_sub, hWp0⟩ := hPatch_nbhd 0 (W_hol_o ∩ W_sky_o)
    (hW_hol_is.inter hW_sky_is) ⟨h0_hol, h0_sky⟩
    (fun ab1 ab2 p hp => hQ_hol ab1 ab2 p ⟨hW_hol_sub hp.1.1, hp.2⟩)
    (fun x hx => hW_sky_sub hx.2) hCov0_patch
  let W0 : Set MPt := W_cov ∩ W_covO ∩ W_modO ∩ W_p0
  have hW0_is : IsOpen W0 := ((hW_cov_open.inter hW_covO_is).inter hW_modO_is).inter hWp0_is
  have hW0_nhds : W0 ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hW_cov_nhds hW_covO_nhds) hW_modO_nhds) hWp0_nhds
  -- Phase-space sky coverage on W0
  have hPhaseCov' : ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
      (∀ a b, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b) ∧
      (∀ a b c, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.O3Op a b c) ∧
      (∀ a b c d, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) d →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.O4Op a b c d) := by
    refine ⟨W0, hW0_nhds, hW0_is, fun x hx ab1 ab2 z t ht => ?_⟩
    have hxC := hx.1.1.1
    have hxO := hCovO_at x hx.1.1.2 ab1 ab2 z t ht
    have hEqC : ∀ a, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a ∈ U' a := by
      intro a ha
      have h1 := ((hW_cov_Q x hxC ab1 ab2 z).2.2 a).mp ha
      have hS : AtlasSame O.OY O.phiY (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) :=
        (hW_cov_Q x hxC ab1 ab2 z).2.1 a ha
      have hinv := hAt.2.2.2.2.2.1 (ref a) (O.Q x ab1 ab2 z).1 _ hS.1
      rw [hS.2] at hinv; dsimp only at hinv
      exact ⟨h1.1, hinv.symm, by rw [hinv.symm]; exact h1.2⟩
    have hOvC : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a ∈ C'.O a b ∧
        C'.phi a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) = atlasCoord C'.phi (C'.Q x ab1 ab2 z) b :=
      fun a b ha hb => h4c1_atlas_in_overlap hAt' ha hb
    have hInOOp : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ OOp' a b := by
      intro a b ha hb
      have hEa := hEqC a ha; have hEb := hEqC b hb
      exact ⟨by rw [hEa.2.1]; exact hxO.2.1 (ref a) (ref b) hEa.1 hEb.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hOvC a b ha hb).1⟩
    have hInO3 : ∀ a b c, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasInChart C'.O (C'.Q x ab1 ab2 z) b → AtlasInChart C'.O (C'.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ O3Op' a b c := by
      intro a b c ha hb hc
      have hEa := hEqC a ha; have hEb := hEqC b hb; have hEc := hEqC c hc
      have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
        dsimp only [f1ContactSymplect]
        rw [h4c1_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
      have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
        have h1 := (hOvC a b ha hb).1; rw [hO'_eq] at h1
        rw [hc'_eq]; exact hc_ne (ref a) (ref b) _ h1.1
      have ht' : (C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hcnz) ht
      have hxO' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht'
      refine ⟨by rw [hEa.2.1]; exact hxO.2.2.1 (ref a) (ref b) (ref c) hEa.1 hEb.1 hEc.1,
        hInOOp a b ha hb, ?_, hInOOp a c ha hc⟩
      rw [hSym_eq]
      exact ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩
    refine ⟨fun a ha => ⟨by rw [(hEqC a ha).2.1]; exact hxO.1 (ref a) (hEqC a ha).1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hEqC a ha).2.2⟩,
      hInOOp, hInO3, fun a b c d ha hb hc hd => ?_⟩
    have hEa := hEqC a ha; have hEb := hEqC b hb; have hEc := hEqC c hc; have hEd := hEqC d hd
    have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
          ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
      dsimp only [f1ContactSymplect]
      rw [h4c1_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
    have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
      have h1 := (hOvC a b ha hb).1; rw [hO'_eq] at h1
      rw [hc'_eq]; exact hc_ne (ref a) (ref b) _ h1.1
    have ht' : (C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hcnz) ht
    have hxO' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht'
    refine ⟨by rw [hEa.2.1]; exact hxO.2.2.2 (ref a) (ref b) (ref c) (ref d) hEa.1 hEb.1 hEc.1 hEd.1,
      hInO3 a b c ha hb hc, hInO3 a c d ha hc hd, hInO3 a b d ha hb hd, ?_⟩
    rw [hSym_eq]
    have hInOOp' : ∀ u v, AtlasInChart C'.O (C'.Q x ab1 ab2 z) u → AtlasInChart C'.O (C'.Q x ab1 ab2 z) v →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) u) ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) ∈ OOp' u v := by
      intro u v hu hv
      exact ⟨by rw [(hEqC u hu).2.1]; exact hxO'.2.1 (ref u) (ref v) (hEqC u hu).1 (hEqC v hv).1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC u v hu hv).1⟩
    have hcnz_bc : C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b) ≠ 0 := by
      have h1 := (hOvC b c hb hc).1; rw [hO'_eq] at h1
      rw [hc'_eq]; exact hc_ne (ref b) (ref c) _ h1.1
    have ht'' : (C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b))⁻¹ *
        ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) ≠ 0 := mul_ne_zero (inv_ne_zero hcnz_bc) ht'
    have hxO'' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht''
    have hSym_bc : f1ContactSymplect (C'.phi b c) (C'.c b c)
        (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b) ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t)) =
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) c)
          ((C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b))⁻¹ *
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t)) := by
      dsimp only [f1ContactSymplect]
      rw [h4c1_phaseToContact_contactToPhase _ ht', (hOvC b c hb hc).2]; rfl
    refine ⟨by rw [hEb.2.1]; exact hxO'.2.2.1 (ref b) (ref c) (ref d) hEb.1 hEc.1 hEd.1,
      hInOOp' b c hb hc, ?_, hInOOp' b d hb hd⟩
    rw [hSym_bc]
    exact ⟨by rw [hEc.2.1]; exact hxO''.2.1 (ref c) (ref d) hEc.1 hEd.1,
      by rw [h4c1_phaseToContact_contactToPhase _ ht'']; exact (hOvC c d hc hd).1⟩
  -- OpIsLocallyStandardModuleV2 O'
  have hMod' : OpIsLocallyStandardModuleV2 O' := by
    refine ⟨W0, hW0_nhds, hW0_is, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact (hModAt_transfer x (W_hol_o ∩ W_sky_o) (hW_hol_is.inter hW_sky_is) (hWp0_sub hx.2)
        (fun ab1 ab2 p hp => hQ_hol ab1 ab2 p ⟨hW_hol_sub hp.1.1, hp.2⟩)
        (hW_sky_sub (hWp0_sub hx.2).2) (hModO_at x hx.1.2)
        (fun ab1 ab2 z t ht => ⟨(hCovO_at x hx.1.1.2 ab1 ab2 z t ht).1, (hCovO_at x hx.1.1.2 ab1 ab2 z t ht).2.1⟩)
        (hWp0 x hx.2)).1
    · intro a x hx pt hpt
      have hdomO : pt ∈ O.modDom x (ref a) :=
        (hModAt_transfer x (W_hol_o ∩ W_sky_o) (hW_hol_is.inter hW_sky_is) (hWp0_sub hx.2)
          (fun ab1 ab2 p hp => hQ_hol ab1 ab2 p ⟨hW_hol_sub hp.1.1, hp.2⟩)
          (hW_sky_sub (hWp0_sub hx.2).2) (hModO_at x hx.1.2)
          (fun ab1 ab2 z t ht => ⟨(hCovO_at x hx.1.1.2 ab1 ab2 z t ht).1, (hCovO_at x hx.1.1.2 ab1 ab2 z t ht).2.1⟩)
          (hWp0 x hx.2)).2.2.1 a hpt
      exact hSkyFrame_ana (ref a) x hx.1.2 pt hdomO
    · intro a b ab1 ab2 x hx p ha hb
      exact hRoot_ana (ref a) (ref b) ab1 ab2 x hx.1.2 p
        (((hW_cov_Q x hx.1.1.1 ab1 ab2 p).2.2 a).mp ha).1 (((hW_cov_Q x hx.1.1.1 ab1 ab2 p).2.2 b).mp hb).1
    · intro a ab1 ab2 x hx p ha
      exact hRoot_diag (ref a) ab1 ab2 x hx.1.2 p (((hW_cov_Q x hx.1.1.1 ab1 ab2 p).2.2 a).mp ha).1
    · intro a b c ab1 ab2 x hx p ha hb hc
      exact hRoot_coc (ref a) (ref b) (ref c) ab1 ab2 x hx.1.2 p
        (((hW_cov_Q x hx.1.1.1 ab1 ab2 p).2.2 a).mp ha).1
        (((hW_cov_Q x hx.1.1.1 ab1 ab2 p).2.2 b).mp hb).1
        (((hW_cov_Q x hx.1.1.1 ab1 ab2 p).2.2 c).mp hc).1
    · intro a b x σ τ p hx h1 h2 ha hb
      exact hRoot_p1 (ref a) (ref b) x σ τ p hx.1.2 h1 h2
        (((hW_cov_Q x hx.1.1.1 σ.1 σ.2 p).2.2 a).mp ha).1 (((hW_cov_Q x hx.1.1.1 σ.1 σ.2 p).2.2 b).mp hb).1
    · intro a b
      exact ⟨(hBase_ana (ref a) (ref b)).1.mono fun _ hx => hx.1.2,
        fun x hx => (hBase_ana (ref a) (ref b)).2 x hx.1.2⟩
    · intro a x hx; exact hBase_diag (ref a) x hx.1.2
    · intro a b c x hx; exact hBase_coc (ref a) (ref b) (ref c) x hx.1.2
    · intro x hx; exact hCone_sys x hx.1.2
    · intro I J q hq; exact (hCone_ana I J q hq).mono fun _ hx => hx.1.2
    · exact hFrame_ana.mono fun _ hx => hx.1.2
    · intro x hx; exact hFrame_ne x hx.1.2
    · obtain ⟨hH, hH1, hH2, hH3⟩ := hConeH
      exact ⟨hH, fun x hx => hH1 x hx.1.2, fun I q hq => (hH2 I q hq).mono fun _ hx => hx.1.2,
        fun x hx => hH3 x hx.1.2⟩
  -- OpHasSymbolAndRootMargins O'
  have hMarg' : OpHasSymbolAndRootMargins O' := by
    obtain ⟨hGev, W_m, hWm_nhds, rLo, rHi, fLo, fHi, hrLo, hrLe, hfLo, hfLe, hfB, hrB⟩ := hMarg
    refine ⟨fun a b K hK hKsub => hGev (ref a) (ref b) K hK (hKsub.trans fun _ h => h.1),
      W_m ∩ W_cov, Filter.inter_mem hWm_nhds hW_cov_nhds, rLo, rHi, fLo, fHi, hrLo, hrLe, hfLo, hfLe,
      fun x hx => hfB x hx.1, fun a b ab1 ab2 x hx p hp1 hp2 ha hb =>
        hrB (ref a) (ref b) ab1 ab2 x hx.1 p hp1 hp2
          (((hW_cov_Q x hx.2 ab1 ab2 p).2.2 a).mp ha).1 (((hW_cov_Q x hx.2 ab1 ab2 p).2.2 b).mp hb).1⟩
  -- Full IsIndependentOperatorObjectV2 Lam O'
  have hO' : IsIndependentOperatorObjectV2 Lam O' := by
    refine ⟨hSQ', fun a b V_s V_t hOVs hCVs hVsSub hOVt hCVt hVtSub hMap => ?_,
      fun a b c V_k V_i hOVk hCVk hVkSub hOVi hCVi hViSub hMap => ?_,
      fun a y hy w => by dsimp only [O']; rw [hAlpha'_eq]; exact hDarb (ref a) y (hSubU' a (by rwa [← hU'_eq])) w,
      fun a => ⟨fun q hq => (hU_sec (ref a)).1 hq.1, fun q hq => by dsimp only [O']; rw [hU'_eq]; exact hq.2⟩,
      fun a b => ⟨fun q hq => hq.2, hOOp'_sym a b⟩,
      fun a b c q hq => hq.2.2.1,
      fun a b c d q hq => hq.2.2.2.2,
      hPhaseCov', fun a b => ?_, fun a => ?_, fun a b c => ?_,
      by rw [hOpToCal]; exact hC', hMod', hMarg'⟩
    · dsimp only [O']; rw [hPhi'_eq, hc'_eq]
      exact hSheaf (ref a) (ref b) V_s V_t hOVs hCVs (hVsSub.trans fun _ h => h.1)
        hOVt hCVt (hVtSub.trans fun _ h => h.1) (by simpa only [O', hPhi'_eq, hc'_eq] using hMap)
    · dsimp only [O']
      exact hTriple (ref a) (ref b) (ref c) V_k V_i hOVk hCVk (hVkSub.trans fun _ h => h.1)
        hOVi hCVi (hViSub.trans fun _ h => h.1) (by simpa only [O', hPhi'_eq, hc'_eq] using hMap)
    · have hU := hU1_mem (ref a) (ref b)
      have hSub : OOp' a b ⊆ O.OOp (ref a) (ref b) := fun _ h => h.1
      have hAna : f1ZIsAnalytic 0 (OOp' a b) (O.u1Torsor (ref a) (ref b)) :=
        ⟨fun d hd q hq => hU.1.1 d hd q (hSub hq),
         hOOp'_open a b, hOOp'_conic a b,
         fun r => ⟨(hU.1.2.2.2.1 r).1.mono hSub, fun q hq => (hU.1.2.2.2.1 r).2 q (hSub hq)⟩,
         fun K hK hKsub => hU.1.2.2.2.2 K hK (hKsub.trans hSub)⟩
      exact ⟨hAna, ⟨fun d hd q hq => hU.2.1.1 d hd q (hSub hq), fun q hq => hU.2.1.2 q (hSub hq)⟩,
        fun q hq => by dsimp only [O']; rw [hc'_eq, ha'_eq]; exact hU.2.2 q (hSub hq)⟩
    · exact ⟨fun q hq => (hU1_diag (ref a)).1 q hq.1, fun q hq => (hU1_diag (ref a)).2 q hq.1⟩
    · exact ⟨fun q hq => (hU1_coc (ref a) (ref b) (ref c)).1 q hq.1,
        fun q hq => (hU1_coc (ref a) (ref b) (ref c)).2 q hq.1⟩
  -- IsOpFiniteRefinementV2 O O' ref
  have hRef' : IsOpFiniteRefinementV2 O O' ref := by
    obtain ⟨W_pc, hWpc_nhds, _, hWpc⟩ := hPhaseCov'
    refine ⟨fun a => ⟨rfl, by dsimp only [O']; rw [hU'_eq]; exact hSubU' a, fun _ h => h.1⟩,
      fun a b => ⟨fun y hy => by dsimp only [O'] at hy; rw [hO'_eq] at hy; exact hy.1, fun _ h => h.1⟩,
      fun a b c _ h => h.1, fun a b c d _ h => h.1,
      Filter.mem_of_superset hW_cov_nhds fun x hx ab1 ab2 z =>
        ⟨(hW_cov_Q x hx ab1 ab2 z).1, fun a ha => ⟨(hW_cov_Q x hx ab1 ab2 z).2.1 a ha, htau'_eq x ab1 ab2 z a⟩⟩,
      Filter.mem_of_superset hWpc_nhds fun x hx ab1 ab2 z t ht => ⟨(hWpc x hx ab1 ab2 z t ht).1, (hWpc x hx ab1 ab2 z t ht).2.1⟩,
      fun a b y _ => ⟨congrFun (hPhi'_eq a b) y, congrFun (hc'_eq a b) y, congrFun (ha'_eq a b) y⟩,
      fun a y _ => congrFun (hAlpha'_eq a) y,
      fun a b _ _ _ => rfl, fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun a b c _ _ _ => rfl,
      Filter.mem_of_superset hW0_nhds fun x hx =>
        ⟨(hModAt_transfer x (W_hol_o ∩ W_sky_o) (hW_hol_is.inter hW_sky_is) (hWp0_sub hx.2)
          (fun ab1 ab2 p hp => hQ_hol ab1 ab2 p ⟨hW_hol_sub hp.1.1, hp.2⟩)
          (hW_sky_sub (hWp0_sub hx.2).2) (hModO_at x hx.1.2)
          (fun ab1 ab2 z t ht => ⟨(hCovO_at x hx.1.1.2 ab1 ab2 z t ht).1, (hCovO_at x hx.1.1.2 ab1 ab2 z t ht).2.1⟩)
          (hWp0 x hx.2)).2.2.1,
         fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
         fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      he0', hbeta0', rfl, rfl⟩
  -- Order-0 symbol law preservation
  have hSym_pres : h4HasOrder0SymbolLaw O → h4HasOrder0SymbolLaw O' := by
    intro hSym
    filter_upwards [hSym, hW0_nhds] with x hxS hx0
    exact (hModAt_transfer x (W_hol_o ∩ W_sky_o) (hW_hol_is.inter hW_sky_is) (hWp0_sub hx0.2)
      (fun ab1 ab2 p hp => hQ_hol ab1 ab2 p ⟨hW_hol_sub hp.1.1, hp.2⟩)
      (hW_sky_sub (hWp0_sub hx0.2).2) (hModO_at x hx0.1.2)
      (fun ab1 ab2 z t ht => ⟨(hCovO_at x hx0.1.1.2 ab1 ab2 z t ht).1, (hCovO_at x hx0.1.1.2 ab1 ab2 z t ht).2.1⟩)
      (hWp0 x hx0.2)).2.1 hxS
  -- Moving-point transfer at arbitrary x2
  have hMove : ∀ x2 : MPt, h4IsOpLocalDataNear O x2 →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
        let τ := O.modPatch (ref a)
        (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
        atlasCoord O.phiY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a) →
      h4IsOpLocalDataNear O' x2 ∧
      h4IsOpRefinementNear O O' ref x2 ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
        AtlasInChart O.OY (O.Q x2 ab1 ab2 z) i →
        atlasCoord O.phiY (O.Q x2 ab1 ab2 z) i ∈ h_to.Vsrc i) ∧
      (∀ᶠ x in 𝓝 x2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f
          (O.Q x ab1 ab2 z) (O'.Q x ab1 ab2 z) ∧
        ∀ (i : ι) (a : κ), AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          let y := atlasCoord O.phiY (O.Q x ab1 ab2 z) i
          y ∈ h_to.Vsrc i → AtlasInChart O'.OY (h_to.f (i, y)) a →
          AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          O'.tau x ab1 ab2 z a = (h_to.unit i a y)⁻¹ * O.tau x ab1 ab2 z i + h_to.shift i a y) := by
    intro x2 ⟨W2, hW2_nhds, hW2_is, hQ2_hol, hW2_at⟩ hP2
    obtain ⟨Wp2, hWp2_nhds, hWp2_is, hWp2_sub, hWp2⟩ := hPatch_nbhd x2 W2 hW2_is
      (mem_of_mem_nhds hW2_nhds) hQ2_hol (fun x hx => (hW2_at x hx).1) hP2
    have hCov2_U' : ∀ x ∈ Wp2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
        AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) ∈ U' a := by
      intro x hx ab1 ab2 z
      obtain ⟨a, hne1, hne2, hIn, hMem⟩ := hWp2 x hx ab1 ab2 z
      let τ := O.modPatch (ref a)
      have hSame := (hW2_at x (hWp2_sub hx)).1.1 ab1 ab2 z τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)
        (h4c1_p1p1Same_coord (ab1, ab2) τ z hne1 hne2)
      have hc := hAt.2.2.2.2.2.2.1 _ _ (ref a) _ hSame.1 (by rw [hSame.2]; exact hIn)
      exact ⟨a, hc.1, by dsimp only [atlasCoord]; rw [← hc.2, hSame.2]; exact hMem⟩
    have hQ2'_hol : ∀ ab1 ab2, IsAtlasHolOn C'.O C'.phi (Wp2 ×ˢ Set.univ)
        (fun y : MPt × (ℂ × ℂ) => C'.Q y.1 ab1 ab2 y.2) := by
      intro ab1 ab2 ⟨x, z⟩ ⟨hx, _⟩
      obtain ⟨a, haIn, haMem⟩ := hCov2_U' x hx ab1 ab2 z
      have hIn_ev := h4c1_atlas_inChart_open hAt (hQ2_hol ab1 ab2) (y := (x, z)) ⟨hWp2_sub hx, trivial⟩ haIn
      have hDiff := h4c1_atlasCoord_diffAt hAt (hQ2_hol ab1 ab2) (y := (x, z)) ⟨hWp2_sub hx, trivial⟩ haIn
      have hMem_ev := hDiff.continuousAt.preimage_mem_nhds ((hOU' a).mem_nhds haMem)
      have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ Wp2 :=
        continuous_fst.continuousAt.eventually (hWp2_is.mem_nhds hx)
      refine ⟨a, ?_, ?_⟩
      · filter_upwards [hW_ev, hIn_ev, hMem_ev] with p hpW hpIn hpMem
        exact ((hQ'_pt p.1 ab1 ab2 p.2 (hCov2_U' p.1 hpW ab1 ab2 p.2)).2.1 a).mpr ⟨hpIn, hpMem⟩
      · refine hDiff.congr_of_eventuallyEq ?_
        filter_upwards [hW_ev, hIn_ev, hMem_ev] with p hpW hpIn hpMem
        have hIn' := ((hQ'_pt p.1 ab1 ab2 p.2 (hCov2_U' p.1 hpW ab1 ab2 p.2)).2.1 a).mpr ⟨hpIn, hpMem⟩
        have hS : AtlasSame O.OY O.phiY (ref a, atlasCoord C'.phi (C'.Q p.1 ab1 ab2 p.2) a) (O.Q p.1 ab1 ab2 p.2) :=
          (hQ'_pt p.1 ab1 ab2 p.2 (hCov2_U' p.1 hpW ab1 ab2 p.2)).2.2 a hIn'
        have hinv := hAt.2.2.2.2.2.1 (ref a) (O.Q p.1 ab1 ab2 p.2).1 _ hS.1
        rw [hS.2] at hinv; exact hinv.symm
    have hCoord2 : ∀ x ∈ Wp2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
        AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a ∈ U' a := by
      intro x hx ab1 ab2 z a ha
      have h1 := ((hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).2.1 a).mp ha
      have hS : AtlasSame O.OY O.phiY (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) :=
        (hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).2.2 a ha
      have hinv := hAt.2.2.2.2.2.1 (ref a) (O.Q x ab1 ab2 z).1 _ hS.1
      rw [hS.2] at hinv; dsimp only at hinv; exact ⟨h1.1, hinv.symm, by rw [hinv.symm]; exact h1.2⟩
    have hQ2'_coord_ev : ∀ x ∈ Wp2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
        AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) =ᶠ[𝓝 (x, z)]
          (fun y : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q y.1 ab1 ab2 y.2) (ref a)) := by
      intro x hx ab1 ab2 z a ha
      have hIn_ev := h4c1_atlas_inChart_open hAt' (hQ2'_hol ab1 ab2) (y := (x, z)) ⟨hx, trivial⟩ ha
      have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ Wp2 :=
        continuous_fst.continuousAt.eventually (hWp2_is.mem_nhds hx)
      filter_upwards [hW_ev, hIn_ev] with p hpW hpIn
      exact (hCoord2 p.1 hpW ab1 ab2 p.2 a hpIn).2.1
    have hPhase2 : ∀ x ∈ Wp2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ a, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
        (∀ a b, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
          f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b) ∧
        (∀ a b c, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
          AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c →
          f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.O3Op a b c) ∧
        (∀ a b c d, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
          AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) d →
          f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.O4Op a b c d) := by
      intro x hx ab1 ab2 z t ht
      have hxO := (hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z t ht
      have hOvC : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
          atlasCoord C'.phi (C'.Q x ab1 ab2 z) a ∈ C'.O a b ∧
          C'.phi a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) = atlasCoord C'.phi (C'.Q x ab1 ab2 z) b :=
        fun a b ha hb => h4c1_atlas_in_overlap hAt' ha hb
      have hInOOp : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ OOp' a b := by
        intro a b ha hb
        have hEa := hCoord2 x hx ab1 ab2 z a ha; have hEb := hCoord2 x hx ab1 ab2 z b hb
        exact ⟨by rw [hEa.2.1]; exact hxO.2.1 (ref a) (ref b) hEa.1 hEb.1,
          by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hOvC a b ha hb).1⟩
      have hInO3 : ∀ a b c, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
          AtlasInChart C'.O (C'.Q x ab1 ab2 z) b → AtlasInChart C'.O (C'.Q x ab1 ab2 z) c →
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ O3Op' a b c := by
        intro a b c ha hb hc
        have hEa := hCoord2 x hx ab1 ab2 z a ha; have hEb := hCoord2 x hx ab1 ab2 z b hb
        have hEc := hCoord2 x hx ab1 ab2 z c hc
        have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
            f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
              ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
          dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
        have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
          have h1 := (hOvC a b ha hb).1; rw [hO'_eq] at h1
          rw [hc'_eq]; exact hc_ne (ref a) (ref b) _ h1.1
        have ht' : (C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hcnz) ht
        have hxO' := (hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z _ ht'
        refine ⟨by rw [hEa.2.1]; exact hxO.2.2.1 (ref a) (ref b) (ref c) hEa.1 hEb.1 hEc.1,
          hInOOp a b ha hb, ?_, hInOOp a c ha hc⟩
        rw [hSym_eq]
        exact ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
          by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩
      refine ⟨fun a ha => ⟨by rw [(hCoord2 x hx ab1 ab2 z a ha).2.1]; exact hxO.1 (ref a) (hCoord2 x hx ab1 ab2 z a ha).1,
          by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hCoord2 x hx ab1 ab2 z a ha).2.2⟩,
        hInOOp, hInO3, fun a b c d ha hb hc hd => ?_⟩
      have hEa := hCoord2 x hx ab1 ab2 z a ha; have hEb := hCoord2 x hx ab1 ab2 z b hb
      have hEc := hCoord2 x hx ab1 ab2 z c hc; have hEd := hCoord2 x hx ab1 ab2 z d hd
      have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
        dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
      have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
        have h1 := (hOvC a b ha hb).1; rw [hO'_eq] at h1
        rw [hc'_eq]; exact hc_ne (ref a) (ref b) _ h1.1
      have ht' : (C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hcnz) ht
      have hxO' := (hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z _ ht'
      have hcnz_bc : C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b) ≠ 0 := by
        have h1 := (hOvC b c hb hc).1; rw [hO'_eq] at h1
        rw [hc'_eq]; exact hc_ne (ref b) (ref c) _ h1.1
      have ht'' : (C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b))⁻¹ *
          ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) ≠ 0 := mul_ne_zero (inv_ne_zero hcnz_bc) ht'
      have hxO'' := (hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z _ ht''
      have hSym_bc : f1ContactSymplect (C'.phi b c) (C'.c b c)
          (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b) ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t)) =
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) c)
            ((C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b))⁻¹ *
              ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t)) := by
        dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht', (hOvC b c hb hc).2]; rfl
      refine ⟨by rw [hEa.2.1]; exact hxO.2.2.2 (ref a) (ref b) (ref c) (ref d) hEa.1 hEb.1 hEc.1 hEd.1,
        hInO3 a b c ha hb hc, hInO3 a c d ha hc hd, hInO3 a b d ha hb hd, ?_⟩
      rw [hSym_eq]
      refine ⟨by rw [hEb.2.1]; exact hxO'.2.2.1 (ref b) (ref c) (ref d) hEb.1 hEc.1 hEd.1,
        ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
         by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩,
        by rw [hSym_bc]; exact ⟨by rw [hEc.2.1]; exact hxO''.2.1 (ref c) (ref d) hEc.1 hEd.1,
          by rw [h4c1_phaseToContact_contactToPhase _ ht'']; exact (hOvC c d hc hd).1⟩,
        ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref d) hEb.1 hEd.1,
         by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b d hb hd).1⟩⟩
    have hSky2' : ∀ x ∈ Wp2, IsSkyAt C'.O C'.phi C'.alpha C'.c C'.Q x := by
      intro x hx
      have hSx := (hW2_at x (hWp2_sub hx)).1
      have hSkyKod_eq2 : ∀ v (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
          AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
          skyKod C'.phi C'.alpha C'.Q x v ab1 ab2 z a =
            skyKod O.phiY O.alphaY O.Q x v ab1 ab2 z (ref a) := by
        intro v ab1 ab2 z a ha
        have hEq_x : (fun x' => atlasCoord C'.phi (C'.Q x' ab1 ab2 z) a) =ᶠ[𝓝 x]
            (fun x' => atlasCoord O.phiY (O.Q x' ab1 ab2 z) (ref a)) :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually (hQ2'_coord_ev x hx ab1 ab2 z a ha)
        dsimp only [skyKod]; rw [hAlpha'_eq, (hCoord2 x hx ab1 ab2 z a ha).2.1, hEq_x.fderiv_eq]
      have hSame'_iff : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ),
          AtlasSame C'.O C'.phi (C'.Q x ab1 ab2 z) (C'.Q x ab1' ab2' z') ↔
            AtlasSame O.OY O.phiY (O.Q x ab1 ab2 z) (O.Q x ab1' ab2' z') := by
        intro ab1 ab2 z ab1' ab2' z'
        obtain ⟨a1, ha1In, ha1S⟩ := (hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).1
        obtain ⟨a2, ha2In, ha2S⟩ := (hQ'_pt x ab1' ab2' z' (hCov2_U' x hx ab1' ab2' z')).1
        have h1U : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1 ∈ U' a1 := (hCoord2 x hx ab1 ab2 z a1 ha1In).2.2
        have h2U : atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2 ∈ U' a2 := (hCoord2 x hx ab1' ab2' z' a2 ha2In).2.2
        constructor
        · intro hS'
          have hS12' : AtlasSame C'.O C'.phi (a1, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1)
              (a2, atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2) :=
            h4c1_atlas_same_trans hAt' (h4c1_atlas_same_symm hAt' ⟨ha1In, rfl⟩)
              (h4c1_atlas_same_trans hAt' hS' ⟨ha2In, rfl⟩)
          have hS12 : AtlasSame O.OY O.phiY (ref a1, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1)
              (ref a2, atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2) :=
            ⟨by have h1 := hS12'.1; rw [hO'_eq] at h1; exact h1.1, by rw [← hPhi'_eq]; exact hS12'.2⟩
          exact h4c1_atlas_same_trans hAt (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt ha1S) hS12) ha2S
        · intro hS
          have hres := h4c1_atlas_same_trans hAt (h4c1_atlas_same_trans hAt ha1S hS) (h4c1_atlas_same_symm hAt ha2S)
          have hS12' : AtlasSame C'.O C'.phi (a1, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1)
              (a2, atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2) :=
            ⟨by rw [hO'_eq]; exact ⟨hres.1, h1U, by rw [hres.2]; exact h2U⟩, by rw [hPhi'_eq]; exact hres.2⟩
          exact h4c1_atlas_same_trans hAt'
            (⟨ha1In, rfl⟩ : AtlasSame C'.O C'.phi (C'.Q x ab1 ab2 z) (a1, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1))
            (h4c1_atlas_same_trans hAt' hS12' (h4c1_atlas_same_symm hAt'
              (⟨ha2In, rfl⟩ : AtlasSame C'.O C'.phi (C'.Q x ab1' ab2' z') (a2, atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2))))
      refine ⟨fun a b z a' b' z' hp => (hSame'_iff a b z a' b' z').mpr (hSx.1 a b z a' b' z' hp),
        ⟨fun a b z a' b' z' hs => hSx.2.1.1 a b z a' b' z' ((hSame'_iff a b z a' b' z').mp hs),
         fun a b z j hIn => by
          have hEq_z : (fun z' => atlasCoord C'.phi (C'.Q x a b z') j) =ᶠ[𝓝 z]
              (fun z' => atlasCoord O.phiY (O.Q x a b z') (ref j)) :=
            (continuous_const.prodMk continuous_id).continuousAt.eventually (hQ2'_coord_ev x hx a b z j hIn)
          rw [hEq_z.fderiv_eq]; exact hSx.2.1.2 a b z (ref j) (hCoord2 x hx a b z j hIn).1⟩,
        fun a b z j hIn w => by
          have hEq_z : (fun z' => atlasCoord C'.phi (C'.Q x a b z') j) =ᶠ[𝓝 z]
              (fun z' => atlasCoord O.phiY (O.Q x a b z') (ref j)) :=
            (continuous_const.prodMk continuous_id).continuousAt.eventually (hQ2'_coord_ev x hx a b z j hIn)
          rw [hAlpha'_eq, (hCoord2 x hx a b z j hIn).2.1, hEq_z.fderiv_eq]
          exact hSx.2.2.1 a b z (ref j) (hCoord2 x hx a b z j hIn).1 w,
        ?_, ?_, ?_, fun a b z j hIn => by
          rw [(hQ2'_coord_ev x hx a b z j hIn).fderiv_eq]
          exact hSx.2.2.2.2.2.2 a b z (ref j) (hCoord2 x hx a b z j hIn).1⟩
      · obtain ⟨s, hs, hsnz⟩ := hSx.2.2.2.1
        refine ⟨fun a b z j => s a b z (ref j),
          ⟨fun a b j => (hs.1 a b (ref j)).mono fun z hz => (hCoord2 x hx a b z j hz).1,
           fun a b z i j hi hj => by rw [hc'_eq, (hCoord2 x hx a b z i hi).2.1]; exact hs.2.1 a b z (ref i) (ref j) (hCoord2 x hx a b z i hi).1 (hCoord2 x hx a b z j hj).1,
           fun b z j hz h1 h2 => hs.2.2.1 b z (ref j) hz (hCoord2 x hx false b z j h1).1 (hCoord2 x hx true b _ j h2).1,
           fun a z j hz h1 h2 => hs.2.2.2 a z (ref j) hz (hCoord2 x hx a false z j h1).1 (hCoord2 x hx a true _ j h2).1⟩,
          fun a b z j hIn => hsnz a b z (ref j) (hCoord2 x hx a b z j hIn).1⟩
      · intro v hv
        apply hSx.2.2.2.2.1 v; intro a b z j hIn
        obtain ⟨a0, ha0In, _⟩ := (hQ'_pt x a b z (hCov2_U' x hx a b z)).1
        have hEq0 := hv a b z a0 ha0In; rw [hSkyKod_eq2 v a b z a0 ha0In] at hEq0
        have hIn0 := (hCoord2 x hx a b z a0 ha0In).1
        have h0j := (h4c1_atlas_in_overlap hAt hIn0 hIn).1
        have hIn0_ev := h4c1_atlas_inChart_open hAt (hQ2_hol a b) (y := (x, z)) ⟨hWp2_sub hx, trivial⟩ hIn0
        have hDiff0 := h4c1_atlasCoord_diffAt hAt (hQ2_hol a b) (y := (x, z)) ⟨hWp2_sub hx, trivial⟩ hIn0
        have hCoordEq : (fun x' => atlasCoord O.phiY (O.Q x' a b z) j) =ᶠ[𝓝 x]
            (fun x' => O.phiY (ref a0) j (atlasCoord O.phiY (O.Q x' a b z) (ref a0))) := by
          filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hIn0_ev,
            (continuous_id.prodMk continuous_const).continuousAt.eventually
              (hDiff0.continuousAt.preimage_mem_nhds ((hAt.2.1 (ref a0) j).1.mem_nhds h0j))] with x' hx1 hx2
          exact (hAt.2.2.2.2.2.2.1 (O.Q x' a b z).1 (ref a0) j (O.Q x' a b z).2 hx1 hx2).2.symm
        have hDiff0_x : DifferentiableAt ℂ (fun x' : MPt => atlasCoord O.phiY (O.Q x' a b z) (ref a0)) x :=
          DifferentiableAt.comp (g := fun y : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q y.1 a b y.2) (ref a0))
            (f := fun x' : MPt => (x', z)) x hDiff0 ((differentiableAt_id (x := x)).prodMk (differentiableAt_const z))
        have hPhi_diff := (hAt.2.2.2.1 (ref a0) j).differentiableAt ((hAt.2.1 (ref a0) j).1.mem_nhds h0j)
        have hCoordJ : atlasCoord O.phiY (O.Q x a b z) j = O.phiY (ref a0) j (atlasCoord O.phiY (O.Q x a b z) (ref a0)) :=
          hCoordEq.self_of_nhds
        dsimp only [skyKod] at hEq0 ⊢
        have hF : fderiv ℂ (fun x' => O.phiY (ref a0) j (atlasCoord O.phiY (O.Q x' a b z) (ref a0))) x =
            (fderiv ℂ (O.phiY (ref a0) j) (atlasCoord O.phiY (O.Q x a b z) (ref a0))).comp
              (fderiv ℂ (fun x' => atlasCoord O.phiY (O.Q x' a b z) (ref a0)) x) :=
          (hPhi_diff.hasFDerivAt.comp x hDiff0_x.hasFDerivAt).fderiv
        rw [hCoordEq.fderiv_eq, hF, ContinuousLinearMap.comp_apply,
          hCoordJ, hCon.2.2.2.2 (ref a0) j _ h0j, hEq0, mul_zero]
      · intro s hs
        let sC : Bool → Bool → ℂ × ℂ → ι → ℂ := fun a b z j =>
          let a0 := (hCov2_U' x hx a b z).choose
          O.cY (ref a0) j (atlasCoord O.phiY (O.Q x a b z) (ref a0)) * s a b z a0
        have hsC_eq : ∀ a b z j (i : κ), AtlasInChart O.OY (O.Q x a b z) j →
            AtlasInChart C'.O (C'.Q x a b z) i →
            sC a b z j = O.cY (ref i) j (atlasCoord O.phiY (O.Q x a b z) (ref i)) * s a b z i := by
          intro a b z j i hInj hIni
          let a0 := (hCov2_U' x hx a b z).choose
          have ha0 := (hCov2_U' x hx a b z).choose_spec
          have ha0_in : AtlasInChart C'.O (C'.Q x a b z) a0 := ((hQ'_pt x a b z (hCov2_U' x hx a b z)).2.1 a0).mpr ha0
          have hs_tr := hs.2.1 a b z i a0 hIni ha0_in
          rw [hc'_eq, (hCoord2 x hx a b z i hIni).2.1] at hs_tr
          have hov_i0 := h4c1_atlas_in_overlap hAt (hCoord2 x hx a b z i hIni).1 ha0.1
          have hcoc := hCon.1.2.2 (ref i) (ref a0) j _ hov_i0.1 (by rw [hov_i0.2]; exact (h4c1_atlas_in_overlap hAt ha0.1 hInj).1)
          rw [hov_i0.2] at hcoc
          change O.cY (ref a0) j (atlasCoord O.phiY (O.Q x a b z) (ref a0)) * s a b z a0 = _
          rw [hs_tr, ← mul_assoc, hcoc]
        have hsC : IsSkyLineSection O.OY O.phiY O.cY (O.Q x) 0 0 sC := by
          refine ⟨fun a b j z hz => ?_, fun a b z i j hi hj => ?_,
            fun b z j hz h1 h2 => ?_, fun a z j hz h1 h2 => ?_⟩
          · obtain ⟨i, hiIn, hiMem⟩ := hCov2_U' x hx a b z
            have hiIn' : AtlasInChart C'.O (C'.Q x a b z) i := ((hQ'_pt x a b z (hCov2_U' x hx a b z)).2.1 i).mpr ⟨hiIn, hiMem⟩
            have hIn_i_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
              (h4c1_atlas_inChart_open hAt' (hQ2'_hol a b) ⟨hx, trivial⟩ hiIn')
            have hIn_j_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
              (h4c1_atlas_inChart_open hAt (hQ2_hol a b) ⟨hWp2_sub hx, trivial⟩ hz)
            have hDiff_i := (h4c1_atlasCoord_diffAt hAt (hQ2_hol a b) ⟨hWp2_sub hx, trivial⟩ hiIn).comp z
              ((differentiableAt_const x).prodMk differentiableAt_id)
            have hij := (h4c1_atlas_in_overlap hAt hiIn hz).1
            have hprod := (((hCon.1.1 (ref i) j).differentiableAt ((hAt.2.1 (ref i) j).1.mem_nhds hij)).comp z hDiff_i).mul
              ((hs.1 a b i).differentiableAt (Filter.mem_of_superset hIn_i_ev fun _ h => h))
            refine (hprod.congr_of_eventuallyEq ?_).differentiableWithinAt
            filter_upwards [hIn_i_ev, hIn_j_ev] with z' hz'i hz'j
            exact hsC_eq a b z' j i hz'j hz'i
          · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x a b z (hCov2_U' x hx a b z)).1
            rw [hsC_eq a b z j k hj hkIn, hsC_eq a b z i k hi hkIn, ← mul_assoc]
            have hov_ki := h4c1_atlas_in_overlap hAt (hCoord2 x hx a b z k hkIn).1 hi
            have hcoc := hCon.1.2.2 (ref k) i j _ hov_ki.1 (by rw [hov_ki.2]; exact (h4c1_atlas_in_overlap hAt hi hj).1)
            rw [hov_ki.2] at hcoc; rw [hcoc]
          · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x false b z (hCov2_U' x hx false b z)).1
            have hS := hSx.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
            have hkIn2 : AtlasInChart C'.O (C'.Q x true b (z.1⁻¹, z.2)) k := by
              have hS'i := h4c1_atlas_same_symm hAt' ((hSame'_iff false b z true b (z.1⁻¹, z.2)).mpr hS)
              exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
            rw [hsC_eq false b z j k h1 hkIn, hsC_eq true b (z.1⁻¹, z.2) j k h2 hkIn2]
            have hCoordEq : atlasCoord O.phiY (O.Q x false b z) (ref k) = atlasCoord O.phiY (O.Q x true b (z.1⁻¹, z.2)) (ref k) := by
              have hc := (hAt.2.2.2.2.2.2.1 _ _ (ref k) _ hS.1 (by rw [hS.2]; exact (hCoord2 x hx true b _ k hkIn2).1)).2
              rw [hS.2] at hc; exact hc.symm
            rw [hCoordEq, hs.2.2.1 b z k hz hkIn hkIn2]; simp
          · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x a false z (hCov2_U' x hx a false z)).1
            have hS := hSx.1 a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩
            have hkIn2 : AtlasInChart C'.O (C'.Q x a true (z.1, z.2⁻¹)) k := by
              have hS'i := h4c1_atlas_same_symm hAt' ((hSame'_iff a false z a true (z.1, z.2⁻¹)).mpr hS)
              exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
            rw [hsC_eq a false z j k h1 hkIn, hsC_eq a true (z.1, z.2⁻¹) j k h2 hkIn2]
            have hCoordEq : atlasCoord O.phiY (O.Q x a false z) (ref k) = atlasCoord O.phiY (O.Q x a true (z.1, z.2⁻¹)) (ref k) := by
              have hc := (hAt.2.2.2.2.2.2.1 _ _ (ref k) _ hS.1 (by rw [hS.2]; exact (hCoord2 x hx a true _ k hkIn2).1)).2
              rw [hS.2] at hc; exact hc.symm
            rw [hCoordEq, hs.2.2.2 a z k hz hkIn hkIn2]; simp
        obtain ⟨v, hv⟩ := hSx.2.2.2.2.2.1 sC hsC
        refine ⟨v, fun a b z i hIn => ?_⟩
        have h1 := hv a b z (ref i) (hCoord2 x hx a b z i hIn).1
        rw [hsC_eq a b z (ref i) i (hCoord2 x hx a b z i hIn).1 hIn,
          hCon.1.2.1 (ref i) (atlasCoord O.phiY (O.Q x a b z) (ref i)) ((hAt.2.1 (ref i) _).2 (hAt.2.2.2.2.1 _ _ (hCoord2 x hx a b z i hIn).1)), one_mul] at h1
        rw [h1, hSkyKod_eq2 v a b z i hIn]
    have hLoc2' : h4IsOpLocalDataNear O' x2 := by
      refine ⟨Wp2, hWp2_nhds, hWp2_is, hQ2'_hol, fun x hx => ?_⟩
      have hT := hModAt_transfer x W2 hW2_is (hWp2_sub hx) hQ2_hol (hW2_at x (hWp2_sub hx)).1
        (hW2_at x (hWp2_sub hx)).2.2.2.1
        (fun ab1 ab2 z t ht => ⟨((hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z t ht).1, ((hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z t ht).2.1⟩)
        (hWp2 x hx)
      refine ⟨hSky2' x hx, fun ab1 ab2 z a b ha hb => ?_, hPhase2 x hx, hT.1,
        hT.2.1 (hW2_at x (hWp2_sub hx)).2.2.2.2.1,
        (hW2_at x (hWp2_sub hx)).2.2.2.2.2.1, (hW2_at x (hWp2_sub hx)).2.2.2.2.2.2⟩
      dsimp only [O']; rw [htau'_eq, htau'_eq, hc'_eq, ha'_eq, (hCoord2 x hx ab1 ab2 z a ha).2.1]
      exact (hW2_at x (hWp2_sub hx)).2.1 ab1 ab2 z (ref a) (ref b) (hCoord2 x hx ab1 ab2 z a ha).1 (hCoord2 x hx ab1 ab2 z b hb).1
    have hRef2' : h4IsOpRefinementNear O O' ref x2 := by
      filter_upwards [hWp2_nhds] with x hx
      have hT := hModAt_transfer x W2 hW2_is (hWp2_sub hx) hQ2_hol (hW2_at x (hWp2_sub hx)).1
        (hW2_at x (hWp2_sub hx)).2.2.2.1
        (fun ab1 ab2 z t ht => ⟨((hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z t ht).1, ((hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z t ht).2.1⟩)
        (hWp2 x hx)
      exact ⟨fun ab1 ab2 z =>
          ⟨(hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).1,
           fun a ha => ⟨(hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).2.2 a ha, htau'_eq x ab1 ab2 z a⟩⟩,
        fun ab1 ab2 z t ht => ⟨(hPhase2 x hx ab1 ab2 z t ht).1, (hPhase2 x hx ab1 ab2 z t ht).2.1⟩,
        hT.2.2.1, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨hLoc2', hRef2', fun ab1 ab2 z i hi => ?_, ?_⟩
    · rw [hto_Vsrc i]
      obtain ⟨a, haIn, haMem⟩ := hCov2_U' x2 (mem_of_mem_nhds hWp2_nhds) ab1 ab2 z
      have hov := h4c1_atlas_in_overlap hAt hi haIn
      exact ⟨(hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ _ hi), a, hov.1, by dsimp only [opToCalibratedAffine]; rw [hov.2]; exact haMem⟩
    · filter_upwards [hWp2_nhds] with x hx ab1 ab2 z
      obtain ⟨a0, ha0In, ha0S⟩ := (hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).1
      have ha0U := (hCoord2 x hx ab1 ab2 z a0 ha0In).2.2
      refine ⟨(hto_maps _ _).mpr ⟨a0, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0, ha0U,
        h4c1_atlas_same_symm hAt ha0S, h4c1_atlas_same_symm hAt' ⟨ha0In, rfl⟩⟩, ?_⟩
      intro i a hi _ _ _ haIn
      dsimp only [O']; rw [htau'_eq, (hto_us i a _).1, (hto_us i a _).2]
      exact (hW2_at x (hWp2_sub hx)).2.1 ab1 ab2 z i (ref a) hi (hCoord2 x hx ab1 ab2 z a haIn).1
  exact ⟨O', h_to, h_from, hO', hRef', hSym_pres, hU'_eq, hO'_eq, hto_b, hfrom_b,
    by rw [hOpToCal]; exact hCmp_to, by rw [hOpToCal]; exact hCmp_from,
    by rw [hOpToCal]; exact hGerm_O, by rw [hOpToCal]; exact hGerm_O', hMove⟩


private lemma h4c1_op_refinement_trans {Lam : ℂ} {ι κ μ : Type} [Fintype κ] [Fintype μ]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple κ} {O2 : IndependentOperatorTuple μ}
    {ref1 : κ → ι} {ref2 : μ → κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hRef1 : IsOpFiniteRefinementV2 O O1 ref1)
    (hRef2 : IsOpFiniteRefinementV2 O1 O2 ref2) :
    IsOpFiniteRefinementV2 O O2 (fun a => ref1 (ref2 a)) := by
  have hAt1 := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  dsimp only [opToCalibratedAffine] at hAt1
  obtain ⟨r1_U, r1_O, r1_O3, r1_O4, r1_Q, _, r1_phiY, r1_alp, r1_u1, r1_phiOp, r1_COp, r1_mod,
    r1_root, r1_rsq, r1_base, r1_tot, r1_e0, r1_b0, r1_cone, r1_cf⟩ := hRef1
  obtain ⟨r2_U, r2_O, r2_O3, r2_O4, r2_Q, r2_pc, r2_phiY, r2_alp, r2_u1, r2_phiOp, r2_COp, r2_mod,
    r2_root, r2_rsq, r2_base, r2_tot, r2_e0, r2_b0, r2_cone, r2_cf⟩ := hRef2
  refine ⟨fun a => ⟨(r2_U a).1.trans (r1_U (ref2 a)).1,
      (r2_U a).2.1.trans (r1_U (ref2 a)).2.1, (r2_U a).2.2.trans (r1_U (ref2 a)).2.2⟩,
    fun a b => ⟨(r2_O a b).1.trans (r1_O (ref2 a) (ref2 b)).1,
      (r2_O a b).2.trans (r1_O (ref2 a) (ref2 b)).2⟩,
    fun a b c => (r2_O3 a b c).trans (r1_O3 (ref2 a) (ref2 b) (ref2 c)),
    fun a b c d => (r2_O4 a b c d).trans (r1_O4 (ref2 a) (ref2 b) (ref2 c) (ref2 d)),
    ?_, r2_pc,
    fun a b y hy => by
      have h2 := r2_phiY a b y hy
      have h1 := r1_phiY (ref2 a) (ref2 b) y ((r2_O a b).1 hy)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩,
    fun a y hy => (r2_alp a y hy).trans (r1_alp (ref2 a) y ((r2_U a).2.1 hy)),
    fun a b d q hq => (r2_u1 a b d q hq).trans (r1_u1 (ref2 a) (ref2 b) d q ((r2_O a b).2 hq)),
    fun a b V_s V_t m P hOVs hCVs hVs hOVt hCVt hVt hM hP d q hq => by
      have hM1 : Set.MapsTo (f1ContactSymplect (O1.phiY (ref2 a) (ref2 b)) (O1.cY (ref2 a) (ref2 b))) V_t V_s := by
        intro q' hq'
        have hy : f1PhaseToContact q' ∈ O2.OY a b := (hO2.2.2.2.2.2.1 a b).1 (hVt hq')
        have hR := r2_phiY a b (f1PhaseToContact q') hy
        have hEq : f1ContactSymplect (O1.phiY (ref2 a) (ref2 b)) (O1.cY (ref2 a) (ref2 b)) q' =
            f1ContactSymplect (O2.phiY a b) (O2.cY a b) q' := by
          dsimp only [f1ContactSymplect]; rw [hR.1, hR.2.1]
        rw [hEq]; exact hM hq'
      exact (r2_phiOp a b V_s V_t m P hOVs hCVs hVs hOVt hCVt hVt hM hP d q hq).trans
        (r1_phiOp (ref2 a) (ref2 b) V_s V_t m P hOVs hCVs (hVs.trans (r2_U b).2.2)
          hOVt hCVt (hVt.trans (r2_O a b).2) hM1 hP d q hq),
    fun a b c d q hq => (r2_COp a b c d q hq).trans
      (r1_COp (ref2 a) (ref2 b) (ref2 c) d q (r2_O3 a b c hq)),
    ?_,
    fun a b x ab1 ab2 p => (r2_root a b x ab1 ab2 p).trans (r1_root (ref2 a) (ref2 b) x ab1 ab2 p),
    fun a b x ab1 ab2 p => (r2_rsq a b x ab1 ab2 p).trans (r1_rsq (ref2 a) (ref2 b) x ab1 ab2 p),
    fun a b x => (r2_base a b x).trans (r1_base (ref2 a) (ref2 b) x),
    fun a b x ab1 ab2 p => (r2_tot a b x ab1 ab2 p).trans (r1_tot (ref2 a) (ref2 b) x ab1 ab2 p),
    r2_e0.trans r1_e0, r2_b0.trans r1_b0, r2_cone.trans r1_cone, r2_cf.trans r1_cf⟩
  · filter_upwards [r1_Q, r2_Q] with x hx1 hx2 ab1 ab2 z
    have hTrans : ∀ a : μ, AtlasInChart O2.OY (O2.Q x ab1 ab2 z) a →
        AtlasSame O.OY O.phiY (ref1 (ref2 a), atlasCoord O2.phiY (O2.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
        O2.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref1 (ref2 a)) := by
      intro a ha
      obtain ⟨hS2, hT2⟩ := (hx2 ab1 ab2 z).2 a ha
      have hIn1 : AtlasInChart O1.OY (O1.Q x ab1 ab2 z) (ref2 a) := by
        have hm := hAt1.2.2.2.2.1 (ref2 a) _ hS2.1; rwa [hS2.2] at hm
      have hCoord1 : atlasCoord O2.phiY (O2.Q x ab1 ab2 z) a = atlasCoord O1.phiY (O1.Q x ab1 ab2 z) (ref2 a) := by
        have hinv := hAt1.2.2.2.2.2.1 (ref2 a) _ _ hS2.1; rw [hS2.2] at hinv; exact hinv.symm
      obtain ⟨hS1, hT1⟩ := (hx1 ab1 ab2 z).2 (ref2 a) hIn1
      exact ⟨by rw [hCoord1]; exact hS1, hT2.trans hT1⟩
    obtain ⟨a0, ha0In, _⟩ := (hx2 ab1 ab2 z).1
    exact ⟨⟨a0, ha0In, (hTrans a0 ha0In).1⟩, hTrans⟩
  · filter_upwards [r2_Q, r1_mod, r2_mod] with x hQ2 hx1 hx2
    have hC21 : ∀ a (ab1 ab2 : Bool) (q : ℂ × ℂ), AtlasInChart O2.OY (O2.Q x ab1 ab2 q) a →
        AtlasInChart O1.OY (O1.Q x ab1 ab2 q) (ref2 a) ∧
        atlasCoord O2.phiY (O2.Q x ab1 ab2 q) a = atlasCoord O1.phiY (O1.Q x ab1 ab2 q) (ref2 a) := by
      intro a ab1 ab2 q hIn
      have hS2 := ((hQ2 ab1 ab2 q).2 a hIn).1
      have hIn1 : AtlasInChart O1.OY (O1.Q x ab1 ab2 q) (ref2 a) := by
        have hm := hAt1.2.2.2.2.1 (ref2 a) _ hS2.1; rwa [hS2.2] at hm
      have hinv := hAt1.2.2.2.2.2.1 (ref2 a) _ _ hS2.1; rw [hS2.2] at hinv
      exact ⟨hIn1, hinv.symm⟩
    refine ⟨fun a => (hx2.1 a).trans (hx1.1 (ref2 a)), fun a U W m d P v hL hP hv => ?_,
      fun a b W_s W_t d v hOv hv => ?_, fun a q => (hx2.2.2.2 a q).trans (hx1.2.2.2 (ref2 a) q)⟩
    · have hL1 : OpModDomLiftsInto O1 x (ref2 a) U W := by
        refine ⟨hL.1, hL.2.1, hL.2.2.1.trans (r2_U a).2.2, hL.2.2.2.1, hL.2.2.2.2.1,
          hL.2.2.2.2.2.1.trans (hx2.1 a), fun pt hpt => ?_⟩
        obtain ⟨hIn2, hMem⟩ := hL.2.2.2.2.2.2 pt hpt
        have hEqP : O2.modPatch a = O1.modPatch (ref2 a) := (r2_U a).1
        rw [hEqP] at hIn2 hMem
        have hC := hC21 a _ _ pt.1 hIn2
        exact ⟨hC.1, by rwa [← hC.2]⟩
      exact fun k pt hpt => (hx2.2.1 a U W m d P v hL hP hv k pt hpt).trans
        (hx1.2.1 (ref2 a) U W m d P v hL1 hP hv k pt hpt)
    · have hOvSub : ∀ u v_idx, opModDomOv O2 x u v_idx ⊆ opModDomOv O1 x (ref2 u) (ref2 v_idx) := by
        intro u v_idx pt hpt
        have hEqU : O2.modPatch u = O1.modPatch (ref2 u) := (r2_U u).1
        have hEqV : O2.modPatch v_idx = O1.modPatch (ref2 v_idx) := (r2_U v_idx).1
        have hCU := hC21 u _ _ pt.1 hpt.2.2.2.1
        have hCV := hC21 v_idx _ _ pt.1 hpt.2.2.2.2.1
        refine ⟨hx2.1 u hpt.1,
          by simpa only [← hEqU, ← hEqV] using hpt.2.1,
          by simpa only [← hEqU, ← hEqV] using hpt.2.2.1,
          by simpa only [← hEqU] using hCU.1,
          by simpa only [← hEqU] using hCV.1,
          ?_,
          hx2.1 v_idx (by simpa only [← hEqU, ← hEqV] using hpt.2.2.2.2.2.2)⟩
        have hM := (r2_O u v_idx).2 hpt.2.2.2.2.2.1
        rw [← hEqU, ← hCU.2]; exact hM
      have hOv1 : OpModOvPair O1 x (ref2 a) (ref2 b) W_s W_t :=
        ⟨hOv.1, hOv.2.1, hOv.2.2.1.trans (hOvSub b a), hOv.2.2.2.1, hOv.2.2.2.2.1,
         hOv.2.2.2.2.2.1.trans (hOvSub a b), fun pt hpt => by
          rw [← (r2_U a).1, ← (r2_U b).1]; exact hOv.2.2.2.2.2.2 pt hpt⟩
      exact fun k pt hpt => (hx2.2.2.1 a b W_s W_t d v hOv hv k pt hpt).trans
        (hx1.2.2.1 (ref2 a) (ref2 b) W_s W_t d v hOv1 hv k pt hpt)

/-- Pull back the operator structure of `O0` directly onto a calibrated-affine finite refinement
`C1` (`h4IsCalibratedAffineFiniteRefinement (opToCalibratedAffine O0) C1 ref1`), keeping
`opToCalibratedAffine O' = C1` literally. -/


private lemma h4c1_op_lift_cal {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    (C' : CalibratedAffineTuple κ) (ref : κ → ι) (W_sky' : Set MPt)
    (hC' : IsCalibratedAffineObject Lam C')
    (hRefC : h4IsCalibratedAffineFiniteRefinement (opToCalibratedAffine O) C' ref)
    (hWsky'_nhds : W_sky' ∈ 𝓝 (0 : MPt)) (hWsky'_is : IsOpen W_sky')
    (hWsky'_cov : ∀ x ∈ W_sky', ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
      let τ := O.modPatch (ref a)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart C'.O (C'.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) a) :
    ∃ O' : IndependentOperatorTuple κ,
      opToCalibratedAffine O' = C' ∧
      IsIndependentOperatorObjectV2 Lam O' ∧
      IsOpFiniteRefinementV2 O O' ref ∧
      (h4HasOrder0SymbolLaw O → h4HasOrder0SymbolLaw O') := by
  have ⟨hSQ, hSheaf, hTriple, hDarb, hU_sec, hO_sym, hO3_map, hO4_map, hPhaseCov,
    hU1_mem, hU1_diag, hU1_coc, hCal, hMod, hMarg⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  dsimp only [opToCalibratedAffine, h4IsCalibratedAffineFiniteRefinement] at hRefC
  have hAt' : IsHoloAtlas 5 C'.U C'.O C'.phi := hC'.1.1
  have hc_ne : ∀ i j, ∀ y ∈ O.OY i j, O.cY i j y ≠ 0 := by
    intro i j y hy h0
    have h1 := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 _ _ hy)
    rw [h0, mul_zero, hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact one_ne_zero h1.symm
  let UOp' : κ → Set F1PhasePt := fun a => {q ∈ O.UOp (ref a) | f1PhaseToContact q ∈ C'.U a}
  let OOp' : κ → κ → Set F1PhasePt := fun a b => {q ∈ O.OOp (ref a) (ref b) | f1PhaseToContact q ∈ C'.O a b}
  let O3Op' : κ → κ → κ → Set F1PhasePt := fun a b c =>
    {q ∈ O.O3Op (ref a) (ref b) (ref c) |
      q ∈ OOp' a b ∧ f1ContactSymplect (C'.phi a b) (C'.c a b) q ∈ OOp' b c ∧ q ∈ OOp' a c}
  let O4Op' : κ → κ → κ → κ → Set F1PhasePt := fun a b c d =>
    {q ∈ O.O4Op (ref a) (ref b) (ref c) (ref d) |
      q ∈ O3Op' a b c ∧ q ∈ O3Op' a c d ∧ q ∈ O3Op' a b d ∧
      f1ContactSymplect (C'.phi a b) (C'.c a b) q ∈ O3Op' b c d}
  let O' : IndependentOperatorTuple κ :=
    { UOp := UOp'
      OOp := OOp'
      O3Op := O3Op'
      O4Op := O4Op'
      phiOp := fun a b => O.phiOp (ref a) (ref b)
      COp := fun a b c => O.COp (ref a) (ref b) (ref c)
      UY := C'.U
      OY := C'.O
      phiY := C'.phi
      alphaY := C'.alpha
      cY := C'.c
      u1Torsor := fun a b => O.u1Torsor (ref a) (ref b)
      u1Shift := C'.a
      Q := C'.Q
      tau := C'.tau
      e0 := C'.e0
      beta0 := C'.beta0
      modPatch := fun a => O.modPatch (ref a)
      modDom := fun x a => {pt : (ℂ × ℂ) × ℂ | pt.2 ≠ 0 ∧ AtlasInChart C'.O (C'.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) a}
      modAct := fun x a => O.modAct x (ref a)
      tauMod := fun x a b => O.tauMod x (ref a) (ref b)
      rootTrans := fun a b => O.rootTrans (ref a) (ref b)
      rootSquareId := fun a b => O.rootSquareId (ref a) (ref b)
      baseCanonFactor := fun a b => O.baseCanonFactor (ref a) (ref b)
      totalCanonCocycle := fun a b => O.totalCanonCocycle (ref a) (ref b)
      coneLocSys := O.coneLocSys
      coneFrame := O.coneFrame
      skyFrame := fun x a => O.skyFrame x (ref a) }
  have hOpToCal : opToCalibratedAffine O' = C' := by cases C'; rfl
  have hSym_eq_O : ∀ a b, ∀ q ∈ OOp' a b,
      f1ContactSymplect (C'.phi a b) (C'.c a b) q =
        f1ContactSymplect (O.phiY (ref a) (ref b)) (O.cY (ref a) (ref b)) q := by
    intro a b q hq
    have hR := hRefC.2.2.1 a b (f1PhaseToContact q) hq.2
    dsimp only [f1ContactSymplect]; rw [hR.1, hR.2.1]
  have hUOp'_open : ∀ a, IsOpen (UOp' a) := fun a =>
    (h4c1_phaseToContact_continuousOn.mono (hU_sec (ref a)).1).isOpen_inter_preimage (hSQ.1 (ref a)).1 (hAt'.1 a)
  have hUOp'_conic : ∀ a, f1IsConic (UOp' a) := fun a q hq c hc =>
    ⟨(hSQ.1 (ref a)).2 q hq.1 c hc, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp'_open : ∀ a b, IsOpen (OOp' a b) := fun a b =>
    (h4c1_phaseToContact_continuousOn.mono ((hSQ.2.1 (ref a) (ref b)).2.2.trans (hU_sec (ref a)).1)).isOpen_inter_preimage
      (hSQ.2.1 (ref a) (ref b)).1 (hAt'.2.1 a b).1
  have hOOp'_conic : ∀ a b, f1IsConic (OOp' a b) := fun a b q hq c hc =>
    ⟨(hSQ.2.1 (ref a) (ref b)).2.1 q hq.1 c hc, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp'_sub : ∀ a b, OOp' a b ⊆ UOp' a := fun a b q hq =>
    ⟨(hSQ.2.1 (ref a) (ref b)).2.2 hq.1, (hAt'.2.1 a b).2 hq.2⟩
  have hOOp'_sym : ∀ a b, Set.MapsTo (f1ContactSymplect (C'.phi a b) (C'.c a b)) (OOp' a b) (OOp' b a) := by
    intro a b q hq
    rw [hSym_eq_O a b q hq]
    have hqSec : q ∈ f1ConicSector := (hU_sec (ref a)).1 ((hSQ.2.1 (ref a) (ref b)).2.2 hq.1)
    have hqO : f1PhaseToContact q ∈ O.OY (ref a) (ref b) := (hO_sym (ref a) (ref b)).1 hq.1
    refine ⟨(hO_sym (ref a) (ref b)).2 hq.1, ?_⟩
    rw [h4c1_phaseToContact_symplect _ _ hqSec (hc_ne _ _ _ hqO), ← (hRefC.2.2.1 a b _ hq.2).1]
    exact hAt'.2.2.2.2.1 a b hq.2
  have hSym_cont : ∀ a b, ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b)) (OOp' a b) := by
    intro a b
    refine (h4c1_symplect_continuousOn
      (fun q hq => (hU_sec (ref a)).1 ((hSQ.2.1 (ref a) (ref b)).2.2 hq.1))
      (fun q hq => (hO_sym (ref a) (ref b)).1 hq.1)
      (hAt.2.2.2.1 (ref a) (ref b)).continuousOn
      (hCon.1.1 (ref a) (ref b)).continuousOn (hc_ne (ref a) (ref b))).congr
      (fun q hq => hSym_eq_O a b q hq)
  have hO3Op'_open : ∀ a b c, IsOpen (O3Op' a b c) := by
    intro a b c
    have h1 : IsOpen (O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c) :=
      ((hSQ.2.2.1 (ref a) (ref b) (ref c)).1.inter (hOOp'_open a b)).inter (hOOp'_open a c)
    have h2 : ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b))
        (O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c) :=
      (hSym_cont a b).mono fun _ h => h.1.2
    have heq : O3Op' a b c = (O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c) ∩
        (f1ContactSymplect (C'.phi a b) (C'.c a b)) ⁻¹' OOp' b c := by
      ext q; simp only [O3Op', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [heq]; exact h2.isOpen_inter_preimage h1 (hOOp'_open b c)
  have hO3Op'_conic : ∀ a b c, f1IsConic (O3Op' a b c) := fun a b c q hq lam hlam =>
    ⟨(hSQ.2.2.1 (ref a) (ref b) (ref c)).2.1 q hq.1 lam hlam,
     hOOp'_conic a b q hq.2.1 lam hlam,
     by rw [h4c1_symplect_conic _ _ hlam]; exact hOOp'_conic b c _ hq.2.2.1 lam hlam,
     hOOp'_conic a c q hq.2.2.2 lam hlam⟩
  have hO4Op'_open : ∀ a b c d, IsOpen (O4Op' a b c d) := by
    intro a b c d
    have h1 : IsOpen (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) :=
      (((hSQ.2.2.2.1 _ _ _ _).1.inter (hO3Op'_open a b c)).inter (hO3Op'_open a c d)).inter (hO3Op'_open a b d)
    have h2 : ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b))
        (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) :=
      (hSym_cont a b).mono fun _ h => h.1.1.2.2.1
    have heq : O4Op' a b c d = (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) ∩
        (f1ContactSymplect (C'.phi a b) (C'.c a b)) ⁻¹' O3Op' b c d := by
      ext q; simp only [O4Op', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [heq]; exact h2.isOpen_inter_preimage h1 (hO3Op'_open b c d)
  have hO4Op'_conic : ∀ a b c d, f1IsConic (O4Op' a b c d) := fun a b c d q hq lam hlam =>
    ⟨(hSQ.2.2.2.1 _ _ _ _).2.1 q hq.1 lam hlam,
     hO3Op'_conic a b c q hq.2.1 lam hlam,
     hO3Op'_conic a c d q hq.2.2.1 lam hlam,
     hO3Op'_conic a b d q hq.2.2.2.1 lam hlam,
     by rw [h4c1_symplect_conic _ _ hlam]; exact hO3Op'_conic b c d _ hq.2.2.2.2 lam hlam⟩
  have hSheaf' : ∀ a b, f1IsSheafLocalOpMap (UOp' b) (OOp' a b) (O.phiOp (ref a) (ref b))
      (f1ContactSymplect (C'.phi a b) (C'.c a b)) := by
    intro a b V_s V_t hOVs hCVs hVs hOVt hCVt hVt hMap
    have hMapO : Set.MapsTo (f1ContactSymplect (O.phiY (ref a) (ref b)) (O.cY (ref a) (ref b))) V_t V_s :=
      fun q hq => by rw [← hSym_eq_O a b q (hVt hq)]; exact hMap hq
    have hLoc := hSheaf (ref a) (ref b) V_s V_t hOVs hCVs (hVs.trans fun _ h => h.1)
      hOVt hCVt (hVt.trans fun _ h => h.1) hMapO
    refine ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1,
      fun m P hP => ⟨(hLoc.2.2.2.2.1 m P hP).1, fun q hq => by
        dsimp only; rw [hSym_eq_O a b q (hVt hq)]; exact (hLoc.2.2.2.2.1 m P hP).2 q hq⟩,
      hLoc.2.2.2.2.2.1, hLoc.2.2.2.2.2.2⟩
  have hSQ' : f1IsStructuredQuantization O'.UOp O'.OOp O'.O3Op O'.O4Op O'.phiOp O'.COp
      (opClassicalSymbolMap O'.phiY O'.cY) := by
    refine ⟨fun a => ⟨hUOp'_open a, hUOp'_conic a⟩,
      fun a b => ⟨hOOp'_open a b, hOOp'_conic a b, hOOp'_sub a b⟩,
      fun a b c => ⟨hO3Op'_open a b c, hO3Op'_conic a b c, fun _ h => h.2.1, fun _ h => h.2.2.2⟩,
      fun a b c d => ⟨hO4Op'_open a b c d, hO4Op'_conic a b c d,
        fun _ h => h.2.1, fun _ h => h.2.2.1, fun _ h => h.2.2.2.1⟩,
      fun a b => hSheaf' a b (UOp' b) (OOp' a b) (hUOp'_open b) (hUOp'_conic b) Subset.rfl
        (hOOp'_open a b) (hOOp'_conic a b) Subset.rfl (fun q hq => hOOp'_sub b a (hOOp'_sym a b hq)),
      fun a b c => hSheaf' a b (OOp' b c) (O3Op' a b c) (hOOp'_open b c) (hOOp'_conic b c) (hOOp'_sub b c)
        (hO3Op'_open a b c) (hO3Op'_conic a b c) (fun _ h => h.2.1) (fun _ h => h.2.2.1),
      fun a b c d => hSheaf' a b (O3Op' b c d) (O4Op' a b c d) (hO3Op'_open b c d) (hO3Op'_conic b c d)
        (fun _ h => hOOp'_sub b c h.2.1) (hO4Op'_open a b c d) (hO4Op'_conic a b c d)
        (fun _ h => h.2.1.2.1) (fun _ h => h.2.2.2.2),
      fun a b c => ?_, fun a b c m P hP => ?_, fun a b c d k q hq => hSQ.2.2.2.2.2.2.2.2.2 (ref a) (ref b) (ref c) (ref d) k q hq.1⟩
    · have hC := hSQ.2.2.2.2.2.2.2.1 (ref a) (ref b) (ref c)
      have hSub : O3Op' a b c ⊆ O.O3Op (ref a) (ref b) (ref c) := fun _ h => h.1
      have hAna : f1ZIsAnalytic 0 (O3Op' a b c) (O.COp (ref a) (ref b) (ref c)) :=
        ⟨fun d hd q hq => hC.1.1 d hd q (hSub hq),
         hO3Op'_open a b c, hO3Op'_conic a b c,
         fun r => ⟨(hC.1.2.2.2.1 r).1.mono hSub, fun q hq => (hC.1.2.2.2.1 r).2 q (hSub hq)⟩,
         fun K hK hKsub => hC.1.2.2.2.2 K hK (hKsub.trans hSub)⟩
      exact ⟨hAna, ⟨fun d hd q hq => hC.2.1.1 d hd q (hSub hq), fun q hq => hC.2.1.2 q (hSub hq)⟩,
        fun d q hq => hC.2.2.1 d q (hSub hq), fun d q hq => hC.2.2.2 d q (hSub hq)⟩
    · exact hTriple (ref a) (ref b) (ref c) (UOp' c) (O3Op' a b c)
        (hUOp'_open c) (hUOp'_conic c) (fun _ h => h.1)
        (hO3Op'_open a b c) (hO3Op'_conic a b c) (fun _ h => h.1)
        (fun q hq => hOOp'_sub c a (by rw [← hSym_eq_O a c q hq.2.2.2]; exact hOOp'_sym a c hq.2.2.2)) m P hP
  -- Build open neighborhood W0 around 0 from hRefC, hPhaseCov, hMod, hC'.1.2.2.1, W_sky'
  obtain ⟨W_ref, hWref_sub, hWref_is, h0_ref⟩ := mem_nhds_iff.mp hRefC.2.2.2.2.1
  obtain ⟨W_hol', hWhol'_nhds, hQ'_hol⟩ := hC'.1.2.2.1
  obtain ⟨W_hol'_o, hWhol'_sub, hWhol'_is, h0_hol'⟩ := mem_nhds_iff.mp hWhol'_nhds
  obtain ⟨W_covO, hWcovO_nhds, hWcovO_is, hCovO_at⟩ := hPhaseCov
  obtain ⟨W_modO, hWmodO_nhds, hWmodO_is, hModO_at, hSkyFrame_ana, hRoot_ana, hRoot_diag,
    hRoot_coc, hRoot_p1, hBase_ana, hBase_diag, hBase_coc, hCone_sys, hCone_ana, hFrame_ana,
    hFrame_ne, hConeH⟩ := hMod
  let W0 : Set MPt := W_ref ∩ W_hol'_o ∩ W_covO ∩ W_modO ∩ W_sky'
  have hW0_is : IsOpen W0 := (((hWref_is.inter hWhol'_is).inter hWcovO_is).inter hWmodO_is).inter hWsky'_is
  have h0_W0 : (0 : MPt) ∈ W0 := ⟨⟨⟨⟨h0_ref, h0_hol'⟩, mem_of_mem_nhds hWcovO_nhds⟩,
    mem_of_mem_nhds hWmodO_nhds⟩, mem_of_mem_nhds hWsky'_nhds⟩
  have hW0_nhds : W0 ∈ 𝓝 (0 : MPt) := hW0_is.mem_nhds h0_W0
  have hCoord_W0 : ∀ x ∈ W0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord C'.phi (C'.Q x ab1 ab2 z) a ∈ C'.U a := by
    intro x hx ab1 ab2 z a ha
    have hS := ((hWref_sub hx.1.1.1.1 ab1 ab2 z).2 a ha).1
    have hInO : AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) := by
      have hm := hAt.2.2.2.2.1 (ref a) _ hS.1; rwa [hS.2] at hm
    have hinv := hAt.2.2.2.2.2.1 (ref a) _ _ hS.1; rw [hS.2] at hinv
    exact ⟨hInO, hinv.symm, (hAt'.2.1 a _).2 (hAt'.2.2.2.2.1 _ _ ha)⟩
  have hPhaseCov' : ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
      (∀ a b, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b) ∧
      (∀ a b c, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.O3Op a b c) ∧
      (∀ a b c d, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) d →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.O4Op a b c d) := by
    refine ⟨W0, hW0_nhds, hW0_is, fun x hx ab1 ab2 z t ht => ?_⟩
    have hxO := hCovO_at x hx.1.1.2 ab1 ab2 z t ht
    have hOvC : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a ∈ C'.O a b ∧
        C'.phi a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) = atlasCoord C'.phi (C'.Q x ab1 ab2 z) b :=
      fun a b ha hb => h4c1_atlas_in_overlap hAt' ha hb
    have hInOOp : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ OOp' a b := by
      intro a b ha hb
      have hEa := hCoord_W0 x hx ab1 ab2 z a ha; have hEb := hCoord_W0 x hx ab1 ab2 z b hb
      exact ⟨by rw [hEa.2.1]; exact hxO.2.1 (ref a) (ref b) hEa.1 hEb.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hOvC a b ha hb).1⟩
    have hInO3 : ∀ a b c, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasInChart C'.O (C'.Q x ab1 ab2 z) b → AtlasInChart C'.O (C'.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ O3Op' a b c := by
      intro a b c ha hb hc
      have hEa := hCoord_W0 x hx ab1 ab2 z a ha; have hEb := hCoord_W0 x hx ab1 ab2 z b hb
      have hEc := hCoord_W0 x hx ab1 ab2 z c hc
      have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
        dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
      have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
        rw [(hRefC.2.2.1 a b _ (hOvC a b ha hb).1).2.1]
        exact hc_ne (ref a) (ref b) _ (hRefC.2.1 a b (hOvC a b ha hb).1)
      have ht' := mul_ne_zero (inv_ne_zero hcnz) ht
      have hxO' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht'
      refine ⟨by rw [hEa.2.1]; exact hxO.2.2.1 (ref a) (ref b) (ref c) hEa.1 hEb.1 hEc.1,
        hInOOp a b ha hb, ?_, hInOOp a c ha hc⟩
      rw [hSym_eq]
      exact ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩
    refine ⟨fun a ha => ⟨by rw [(hCoord_W0 x hx ab1 ab2 z a ha).2.1]; exact hxO.1 (ref a) (hCoord_W0 x hx ab1 ab2 z a ha).1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hCoord_W0 x hx ab1 ab2 z a ha).2.2⟩,
      hInOOp, hInO3, fun a b c d ha hb hc hd => ?_⟩
    have hEa := hCoord_W0 x hx ab1 ab2 z a ha; have hEb := hCoord_W0 x hx ab1 ab2 z b hb
    have hEc := hCoord_W0 x hx ab1 ab2 z c hc; have hEd := hCoord_W0 x hx ab1 ab2 z d hd
    have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
          ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
      dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
    have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
      rw [(hRefC.2.2.1 a b _ (hOvC a b ha hb).1).2.1]
      exact hc_ne (ref a) (ref b) _ (hRefC.2.1 a b (hOvC a b ha hb).1)
    have ht' := mul_ne_zero (inv_ne_zero hcnz) ht
    have hxO' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht'
    have hcnz_bc : C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b) ≠ 0 := by
      rw [(hRefC.2.2.1 b c _ (hOvC b c hb hc).1).2.1]
      exact hc_ne (ref b) (ref c) _ (hRefC.2.1 b c (hOvC b c hb hc).1)
    have ht'' := mul_ne_zero (inv_ne_zero hcnz_bc) ht'
    have hxO'' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht''
    have hSym_bc : f1ContactSymplect (C'.phi b c) (C'.c b c)
        (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b) ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t)) =
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) c)
          ((C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b))⁻¹ *
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t)) := by
      dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht', (hOvC b c hb hc).2]; rfl
    refine ⟨by rw [hEa.2.1]; exact hxO.2.2.2 (ref a) (ref b) (ref c) (ref d) hEa.1 hEb.1 hEc.1 hEd.1,
      hInO3 a b c ha hb hc, hInO3 a c d ha hc hd, hInO3 a b d ha hb hd, ?_⟩
    rw [hSym_eq]
    refine ⟨by rw [hEb.2.1]; exact hxO'.2.2.1 (ref b) (ref c) (ref d) hEb.1 hEc.1 hEd.1,
      ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
       by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩,
      by rw [hSym_bc]; exact ⟨by rw [hEc.2.1]; exact hxO''.2.1 (ref c) (ref d) hEc.1 hEd.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht'']; exact (hOvC c d hc hd).1⟩,
      ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref d) hEb.1 hEd.1,
       by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b d hb hd).1⟩⟩
  have hModAt' : ∀ x ∈ W0, OpIsLocallyStandardModuleAtV2 O' x ∧
      (h4HasOrder0SymbolLawAt O x → h4HasOrder0SymbolLawAt O' x) ∧
      (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) := by
    intro x hx
    have hMod_x := hModO_at x hx.1.2
    have hDom_sub : ∀ a, O'.modDom x a ⊆ O.modDom x (ref a) := fun a ⟨q, t⟩ ⟨ht, hIn⟩ =>
      (hMod_x.2.1 (ref a) q t).mpr ⟨ht, (hCoord_W0 x hx _ _ q a hIn).1⟩
    have hDom_open : ∀ a, IsOpen (O'.modDom x a) := by
      intro a; rw [Metric.isOpen_iff]; intro ⟨q, t⟩ ⟨ht, hIn⟩
      have hIn_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
        (h4c1_atlas_inChart_open hAt' (hQ'_hol _ _) ⟨hWhol'_sub hx.1.1.1.2, trivial⟩ hIn)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (Filter.inter_mem
          ((continuous_snd.continuousAt (x := (q, t))).preimage_mem_nhds (isOpen_ne.mem_nhds ht))
          ((continuous_fst.continuousAt (x := (q, t))).eventually hIn_ev))
      exact ⟨δ, hδ_pos, fun ⟨q', t'⟩ hqt' => hδ (Metric.mem_ball.mp hqt')⟩
    have hLift_to_O : ∀ a U W, OpModDomLiftsInto O' x a U W → OpModDomLiftsInto O x (ref a) U W := by
      intro a U W ⟨hOU, hCU, hUsub, hOW, hCW, hWsub, hL⟩
      refine ⟨hOU, hCU, hUsub.trans fun _ h => h.1, hOW, hCW, hWsub.trans (hDom_sub a), fun pt hpt => ?_⟩
      obtain ⟨hIn', hMem⟩ := hL pt hpt
      have hC := hCoord_W0 x hx _ _ pt.1 a hIn'
      exact ⟨hC.1, by rwa [← hC.2.1]⟩
    have hOv_sub : ∀ a b, opModDomOv O' x a b ⊆ opModDomOv O x (ref a) (ref b) := fun a b pt h =>
      ⟨hDom_sub a h.1, h.2.1, h.2.2.1, (hCoord_W0 x hx _ _ pt.1 a h.2.2.2.1).1, (hCoord_W0 x hx _ _ pt.1 b h.2.2.2.2.1).1,
       by rw [← (hCoord_W0 x hx _ _ pt.1 a h.2.2.2.1).2.1]; exact h.2.2.2.2.2.1.1, hDom_sub b h.2.2.2.2.2.2⟩
    have hDom3_sub : ∀ a b c, opModDom3 O' x a b c ⊆ opModDom3 O x (ref a) (ref b) (ref c) := fun a b c pt h =>
      ⟨⟨hOv_sub a b h.1.1, hOv_sub a c h.1.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
       (hCoord_W0 x hx _ _ pt.1 c h.2.2.2.2.2.1).1,
       by rw [← (hCoord_W0 x hx _ _ pt.1 a h.1.1.2.2.2.1).2.1]; exact h.2.2.2.2.2.2.1.1,
       hOv_sub b c h.2.2.2.2.2.2.2⟩
    have hOv_to_O : ∀ a b W_src W_tgt, OpModOvPair O' x a b W_src W_tgt →
        OpModOvPair O x (ref a) (ref b) W_src W_tgt := by
      intro a b W_src W_tgt ⟨hOs, hCs, hSub_s, hOt, hCt, hSub_t, hMap⟩
      exact ⟨hOs, hCs, hSub_s.trans (hOv_sub b a), hOt, hCt, hSub_t.trans (hOv_sub a b), hMap⟩
    have hModX : OpIsLocallyStandardModuleAtV2 O' x := by
      refine ⟨fun a => ⟨hDom_open a, fun pt hpt => ⟨hpt.1, fun c hc => ⟨mul_ne_zero hc hpt.1, hpt.2⟩⟩⟩,
        fun _ _ _ => Iff.rfl,
        fun a pt hpt => by
          have hC := hCoord_W0 x hx _ _ pt.1 a hpt.2
          exact ⟨by rw [hC.2.1]; exact (hCovO_at x hx.1.1.2 _ _ pt.1 pt.2 hpt.1).1 (ref a) hC.1,
            by rw [h4c1_phaseToContact_contactToPhase _ hpt.1]; exact hC.2.2⟩,
        hWsky'_cov x hx.2,
        fun a U W m d P1 P2 m1 m2 hL => hMod_x.2.2.2.2.1 (ref a) U W m d P1 P2 m1 m2 (hLift_to_O a U W hL),
        fun a U W m d P v hL => hMod_x.2.2.2.2.2.1 (ref a) U W m d P v (hLift_to_O a U W hL),
        fun a U W d v hL => hMod_x.2.2.2.2.2.2.1 (ref a) U W d v (hLift_to_O a U W hL),
        fun a U W m1 m2 d P Q v hL => hMod_x.2.2.2.2.2.2.2.1 (ref a) U W m1 m2 d P Q v (hLift_to_O a U W hL),
        fun a U W m d P1 P2 v hL => hMod_x.2.2.2.2.2.2.2.2.1 (ref a) U W m d P1 P2 v (hLift_to_O a U W hL),
        fun a U W m d c P v hL => hMod_x.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d c P v (hLift_to_O a U W hL),
        fun a U W m d P m1 m2 hL => hMod_x.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d P m1 m2 (hLift_to_O a U W hL),
        fun a U W m d c P v hL => hMod_x.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d c P v (hLift_to_O a U W hL),
        fun a U W P v hL => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W P v (hLift_to_O a U W hL),
        ?_,
        fun a b W_src W_tgt hOv => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) W_src W_tgt (hOv_to_O a b W_src W_tgt hOv),
        fun a b => let ⟨inv, hinv⟩ := hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b);
          ⟨inv, fun W_s W_t h1 h2 => hinv W_s W_t (hOv_to_O a b W_s W_t h1) (hOv_to_O b a W_t W_s h2)⟩,
        fun a b U_s U_t W_s W_t hOv hLs hLt hUt hMap =>
          hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) U_s U_t W_s W_t
            (hOv_to_O a b W_s W_t hOv) (hLift_to_O b U_s W_s hLs) (hLift_to_O a U_t W_t hLt)
            (hUt.trans fun _ h => h.1) (fun q hq => by rw [← hSym_eq_O a b q (hUt hq)]; exact hMap hq),
        fun a W d v hOv => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) W d v (hOv_to_O a a W W hOv),
        fun a b c W_k W_3 hWk hWk_sub hW3 hW3_sub hMap =>
          hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) (ref c) W_k W_3 hWk
            (fun pt hpt => ⟨hOv_sub c b (hWk_sub hpt).1, hOv_sub c a (hWk_sub hpt).2⟩)
            hW3 (hW3_sub.trans (hDom3_sub a b c)) hMap,
        fun a b q t hqt => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) q t
          (hOv_sub a b hqt),
        fun a pt hpt => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) pt (hDom_sub a hpt),
        fun a b pt hpt => by
          have hC := hCoord_W0 x hx _ _ pt.1 a hpt.1.2
          have hOvC : atlasCoord C'.phi (C'.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) a ∈ C'.O a b := by
            have hMem := hpt.2.2.2.2.2.1.2
            rwa [h4c1_phaseToContact_contactToPhase _ hpt.1.1] at hMem
          dsimp only [O']
          rw [(hRefC.2.2.1 a b _ hOvC).2.1, hC.2.1]
          exact hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ref a) (ref b) pt (hOv_sub a b hpt)⟩
      intro a pt0 hpt0
      obtain ⟨V, rZ, rTh, φ_st, straight, iso, isoInv, hOV, hPreV, hq0V, hrZ, hrTh,
        hVdom, hAna_st, hMap_st, hHom_st, hSymp_st, hLam0_st, hSheaf_st, hIso_st⟩ :=
        hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) pt0 (hDom_sub a hpt0)
      let q0 : H3ModQ := ![pt0.1.1, pt0.1.2]
      have hCont_q : ContinuousAt (fun q : H3ModQ => (x, (q 0, q 1))) q0 :=
        continuousAt_const.prodMk ((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt)
      have hIn_ev := hCont_q.eventually (h4c1_atlas_inChart_open hAt' (hQ'_hol _ _) ⟨hWhol'_sub hx.1.1.1.2, trivial⟩ hpt0.2)
      obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem (hOV.mem_nhds hq0V) hIn_ev)
      let pt_std : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
      have hpt_std_mem : pt_std ∈ h3Tube V rZ rTh :=
        ⟨by simp [pt_std], by have heq : h3BaseQ pt_std = q0 := (by ext i; fin_cases i <;> rfl); simpa only [heq] using hq0V,
         by simp [pt_std, hrZ], by simp [pt_std, hrTh], by simp [pt_std, hrTh]⟩
      obtain ⟨t', ht'_ne, hφ_std⟩ := hLam0_st pt_std ⟨hpt_std_mem, ⟨by simp [pt_std], by simp [pt_std], by simp [pt_std], by simp [pt_std]⟩⟩
      have hφ_std_y : f1PhaseToContact (φ_st pt_std) ∈ C'.U a := by
        rw [hφ_std, h4c1_phaseToContact_contactToPhase _ ht'_ne]
        have hq2 : (h3BaseQ pt_std 0, h3BaseQ pt_std 1) = pt0.1 := rfl
        rw [hq2, ← (hCoord_W0 x hx _ _ pt0.1 a hpt0.2).2.1]; exact (hCoord_W0 x hx _ _ pt0.1 a hpt0.2).2.2
      have hCont_p2c : ContinuousAt (fun w => f1PhaseToContact (φ_st w)) pt_std :=
        (h4c1_phaseToContact_continuousOn.continuousAt
          (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd) |>.mem_nhds
            ((hU_sec (ref a)).1 (hMap_st hpt_std_mem)))).comp (hAna_st pt_std hpt_std_mem).continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hCont_p2c.preimage_mem_nhds ((hAt'.1 a).mem_nhds hφ_std_y))
      let ε := min ε1 (δ / 2); let rZ' := min rZ (δ / 2); let rTh' := min rTh (δ / 2)
      have hε_pos : 0 < ε := lt_min hε1_pos (half_pos hδ_pos)
      have hrZ'_pos : 0 < rZ' := lt_min hrZ (half_pos hδ_pos)
      have hrTh'_pos : 0 < rTh' := lt_min hrTh (half_pos hδ_pos)
      let V' : Set H3ModQ := Metric.ball q0 ε
      have hV'_sub : V' ⊆ V := fun q hq => (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))).1
      have hTube_sub : h3Tube V' rZ' rTh' ⊆ h3Tube V rZ rTh := fun w hw =>
        ⟨hw.1, hV'_sub hw.2.1, lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
         lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
      have hMap_UOp' : Set.MapsTo φ_st (h3Tube V' rZ' rTh') (UOp' a) := by
        intro w hw
        refine ⟨hMap_st (hTube_sub hw), ?_⟩
        have hp0 : w.2 0 ≠ 0 := hw.1
        let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
        have hdist : dist wn pt_std < δ := by
          rw [Prod.dist_eq]; refine max_lt ?_ ?_
          · rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
            · simpa [wn, pt_std, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · exact ((dist_le_pi_dist (![w.1 1, w.1 2] : H3ModQ) q0 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · exact ((dist_le_pi_dist (![w.1 1, w.1 2] : H3ModQ) q0 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
            · simp [wn, pt_std, inv_mul_cancel₀ hp0, hδ_pos]
            · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh' := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
              simpa [wn, pt_std, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh' := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
              simpa [wn, pt_std, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        have hMem := hδ hdist
        have hHom := hHom_st w (hTube_sub hw) (w.2 0)⁻¹ (inv_ne_zero hp0)
        dsimp only [wn] at hMem; rw [hHom, h4c1_phaseToContact_conic (inv_ne_zero hp0)] at hMem; exact hMem
      refine ⟨V', rZ', rTh', φ_st, straight, iso, isoInv,
        Metric.isOpen_ball, (convex_ball q0 ε).isPreconnected, Metric.mem_ball_self hε_pos,
        hrZ'_pos, hrTh'_pos, fun q hq t ht => ⟨ht, (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))).2⟩,
        hAna_st.mono hTube_sub, hMap_UOp', fun q hq => hHom_st q (hTube_sub hq), fun q hq => hSymp_st q (hTube_sub hq),
        fun q ⟨hq1, hq2⟩ => by
          obtain ⟨t'', ht''_ne, hφ''⟩ := hLam0_st q ⟨hTube_sub hq1, hq2⟩
          have hIn'' := (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq1.2.1) (min_le_left _ _))).2
          exact ⟨t'', ht''_ne, by dsimp only [O']; rw [hφ'', ← (hCoord_W0 x hx _ _ _ a hIn'').2.1]⟩,
        fun V1 V2 hOV1 hCV1 hV1 hOV2 hCV2 hV2 hM =>
          hSheaf_st V1 V2 hOV1 hCV1 (hV1.trans fun _ h => h.1) hOV2 hCV2 (hV2.trans hTube_sub) hM,
        fun V'' hOV'' hV''sub => ?_⟩
      have hW_eq : {pt ∈ O'.modDom x a | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} =
          {pt ∈ O.modDom x (ref a) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} := by
        ext ⟨q, t⟩; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨h1, h2⟩ => ⟨hDom_sub a h1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
        exact ⟨((hMod_x.2.1 (ref a) q t).mp h1).1, (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp (hV''sub h2)) (min_le_left _ _))).2⟩
      have hIso'' := hIso_st V'' hOV'' (hV''sub.trans hV'_sub)
      rw [hW_eq]
      exact ⟨hIso''.1, hIso''.2.1, hIso''.2.2.1, hIso''.2.2.2.1, hIso''.2.2.2.2.1,
        fun U' rZ1 rTh1 hrZ1 hrZ1' hrTh1 hrTh1' hOU' hCU' hU'sub hM =>
          hIso''.2.2.2.2.2 U' rZ1 rTh1 hrZ1 (hrZ1'.trans (min_le_left _ _)) hrTh1
            (hrTh1'.trans (min_le_left _ _)) hOU' hCU' (hU'sub.trans fun _ h => h.1) hM⟩
    refine ⟨hModX, fun hSym0 a U W P v hL hP hv pt hpt => ?_, hDom_sub⟩
    have h1 := hSym0 (ref a) U W P v (hLift_to_O a U W hL) hP hv pt hpt
    dsimp only [O'] at h1 ⊢
    rw [(hCoord_W0 x hx _ _ pt.1 a (hL.2.2.2.2.2.2 pt hpt).1).2.1]; exact h1
  have hMod' : OpIsLocallyStandardModuleV2 O' := by
    refine ⟨W0, hW0_nhds, hW0_is, fun x hx => (hModAt' x hx).1,
      fun a x hx pt hpt => hSkyFrame_ana (ref a) x hx.1.2 pt ((hModAt' x hx).2.2 a hpt),
      fun a b ab1 ab2 x hx p ha hb => hRoot_ana (ref a) (ref b) ab1 ab2 x hx.1.2 p
        (hCoord_W0 x hx ab1 ab2 p a ha).1 (hCoord_W0 x hx ab1 ab2 p b hb).1,
      fun a ab1 ab2 x hx p ha => hRoot_diag (ref a) ab1 ab2 x hx.1.2 p (hCoord_W0 x hx ab1 ab2 p a ha).1,
      fun a b c ab1 ab2 x hx p ha hb hc => hRoot_coc (ref a) (ref b) (ref c) ab1 ab2 x hx.1.2 p
        (hCoord_W0 x hx ab1 ab2 p a ha).1 (hCoord_W0 x hx ab1 ab2 p b hb).1 (hCoord_W0 x hx ab1 ab2 p c hc).1,
      fun a b x σ τ p hx h1 h2 ha hb => hRoot_p1 (ref a) (ref b) x σ τ p hx.1.2 h1 h2
        (hCoord_W0 x hx σ.1 σ.2 p a ha).1 (hCoord_W0 x hx σ.1 σ.2 p b hb).1,
      fun a b => ⟨(hBase_ana (ref a) (ref b)).1.mono fun _ hx => hx.1.2, fun x hx => (hBase_ana (ref a) (ref b)).2 x hx.1.2⟩,
      fun a x hx => hBase_diag (ref a) x hx.1.2,
      fun a b c x hx => hBase_coc (ref a) (ref b) (ref c) x hx.1.2,
      fun x hx => hCone_sys x hx.1.2,
      fun I J q hq => (hCone_ana I J q hq).mono fun _ hx => hx.1.2,
      hFrame_ana.mono fun _ hx => hx.1.2, fun x hx => hFrame_ne x hx.1.2, ?_⟩
    obtain ⟨hH, hH1, hH2, hH3⟩ := hConeH
    exact ⟨hH, fun x hx => hH1 x hx.1.2, fun I q hq => (hH2 I q hq).mono fun _ hx => hx.1.2, fun x hx => hH3 x hx.1.2⟩
  have hMarg' : OpHasSymbolAndRootMargins O' := by
    obtain ⟨hGev, W_m, hWm_nhds, rLo, rHi, fLo, fHi, hrLo, hrLe, hfLo, hfLe, hfB, hrB⟩ := hMarg
    refine ⟨fun a b K hK hKsub => hGev (ref a) (ref b) K hK (hKsub.trans fun _ h => h.1),
      W_m ∩ W0, Filter.inter_mem hWm_nhds hW0_nhds, rLo, rHi, fLo, fHi, hrLo, hrLe, hfLo, hfLe,
      fun x hx => hfB x hx.1, fun a b ab1 ab2 x hx p hp1 hp2 ha hb =>
        hrB (ref a) (ref b) ab1 ab2 x hx.1 p hp1 hp2
          (hCoord_W0 x hx.2 ab1 ab2 p a ha).1 (hCoord_W0 x hx.2 ab1 ab2 p b hb).1⟩
  have hO' : IsIndependentOperatorObjectV2 Lam O' := by
    refine ⟨hSQ', hSheaf',
      fun a b c V_k V_i hOVk hCVk hVk hOVi hCVi hVi hMap =>
        hTriple (ref a) (ref b) (ref c) V_k V_i hOVk hCVk (hVk.trans fun _ h => h.1)
          hOVi hCVi (hVi.trans fun _ h => h.1)
          (fun q hq => by rw [← hSym_eq_O a c q (hVi hq).2.2.2]; exact hMap hq),
      fun a y hy w => by dsimp only [O']; rw [hRefC.2.2.2.1 a y hy]; exact hDarb (ref a) y (hRefC.1 a hy) w,
      fun a => ⟨fun _ h => (hU_sec (ref a)).1 h.1, fun _ h => h.2⟩,
      fun a b => ⟨fun _ h => h.2, hOOp'_sym a b⟩,
      fun _ _ _ _ h => h.2.2.1, fun _ _ _ _ _ h => h.2.2.2.2,
      hPhaseCov', fun a b => ?_, fun a => ⟨fun q hq => (hU1_diag (ref a)).1 q hq.1, fun q hq => (hU1_diag (ref a)).2 q hq.1⟩,
      fun a b c => ⟨fun q hq => (hU1_coc (ref a) (ref b) (ref c)).1 q hq.1, fun q hq => (hU1_coc (ref a) (ref b) (ref c)).2 q hq.1⟩,
      by rw [hOpToCal]; exact hC', hMod', hMarg'⟩
    have hU := hU1_mem (ref a) (ref b)
    have hSub : OOp' a b ⊆ O.OOp (ref a) (ref b) := fun _ h => h.1
    exact ⟨⟨fun d hd q hq => hU.1.1 d hd q (hSub hq),
         hOOp'_open a b, hOOp'_conic a b,
         fun r => ⟨(hU.1.2.2.2.1 r).1.mono hSub, fun q hq => (hU.1.2.2.2.1 r).2 q (hSub hq)⟩,
         fun K hK hKsub => hU.1.2.2.2.2 K hK (hKsub.trans hSub)⟩,
      ⟨fun d hd q hq => hU.2.1.1 d hd q (hSub hq), fun q hq => hU.2.1.2 q (hSub hq)⟩,
      fun q hq => by
        dsimp only [O']
        rw [(hRefC.2.2.1 a b _ hq.2).2.1, (hRefC.2.2.1 a b _ hq.2).2.2]
        exact hU.2.2 q hq.1⟩
  have hRef' : IsOpFiniteRefinementV2 O O' ref := by
    obtain ⟨W_pc, hWpc_nhds, _, hWpc⟩ := hPhaseCov'
    exact ⟨fun a => ⟨rfl, hRefC.1 a, fun _ h => h.1⟩,
      fun a b => ⟨hRefC.2.1 a b, fun _ h => h.1⟩,
      fun _ _ _ _ h => h.1, fun _ _ _ _ _ h => h.1,
      hRefC.2.2.2.2.1,
      Filter.mem_of_superset hWpc_nhds fun x hx ab1 ab2 z t ht => ⟨(hWpc x hx ab1 ab2 z t ht).1, (hWpc x hx ab1 ab2 z t ht).2.1⟩,
      hRefC.2.2.1, hRefC.2.2.2.1,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      Filter.mem_of_superset hW0_nhds fun x hx =>
        ⟨(hModAt' x hx).2.2, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
         fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      hRefC.2.2.2.2.2.1, hRefC.2.2.2.2.2.2, rfl, rfl⟩
  exact ⟨O', hOpToCal, hO', hRef', fun hSym => by
    filter_upwards [hSym, hW0_nhds] with x hxS hx0; exact (hModAt' x hx0).2.1 hxS⟩

/-- Part (2) of `T_h_4c1_direct_quantizer_v1`: arbitrary finite closed-star Darboux ball refinement
of any `IsIndependentOperatorObjectV2 Lam O`. -/


private lemma h4c1_part2 (h4b1 : T_h_4b1_darboux_refinement_v1) (h4c1a : T_h_4c1a_cal_restrict_and_comp_v1)
    (Lam : ℂ) (ι : Type) (O : IndependentOperatorTuple ι) (ρ_req : ι → P9Pt → ℝ)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hρ : ∀ (i : ι) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i →
      0 < ρ_req i (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i)) :
    ∃ (n : ℕ) (O' : IndependentOperatorTuple (Fin n))
      (ref : Fin n → ι) (center : Fin n → P9Pt) (rad : Fin n → ℝ)
      (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι),
      IsIndependentOperatorObjectV2 Lam O' ∧
      IsOpFiniteRefinementV2 O O' ref ∧
      (h4HasOrder0SymbolLaw O → h4HasOrder0SymbolLaw O') ∧
      (∀ a : Fin n, 0 < rad a ∧ O'.UY a = Metric.ball (center a) (rad a) ∧
        Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a)) ∧
      (∀ a : Fin n,
        ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          ∀ b : Fin n, (O'.OY a b).Nonempty →
            AtlasInChart O.OY (O.Q 0 ab1 ab2 z) (ref b) ∧
            Metric.closedBall (center b) (rad b) ⊆
              Metric.ball (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref b))
                (ρ_req (ref b) (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref b)))) ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
        (h4CompAffHom (opToCalibratedAffine O') h_to h_from)
        (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O') (opToCalibratedAffine O')
        (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
        (idCalibratedAffineHom (opToCalibratedAffine O')) := by
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hCal.1.2.2.1
  obtain ⟨W_mod, hW_mod_nhds, _, hMod_at, _⟩ := hMod
  obtain ⟨m0, ref0, c0, r0, hBall0, hCov0⟩ := h4c1_extract_finite_ball_cover O (mem_of_mem_nhds hW_hol_nhds)
    hCal.1.1 hQ_hol hCal.1.2.2.2.self_of_nhds (hMod_at 0 (mem_of_mem_nhds hW_mod_nhds)).2.2.2.1
  have hm0_pos : 0 < m0 := by
    obtain ⟨a, _⟩ := hCov0 false false (0, 0); exact Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨a⟩).ne'
  have : Nonempty (Fin m0) := ⟨⟨0, hm0_pos⟩⟩
  obtain ⟨O0, h_to0, h_from0, hO0, hRef0, hSym0, _, _, hto0_b, hfrom0_b,
    hCmp_to0, hCmp_from0, hGerm_O0, hGerm_0O, _⟩ :=
    h4c1_op_restrict h4c1a hO ref0 (fun a => Metric.ball (c0 a) (r0 a))
      (fun _ => Metric.isOpen_ball)
      (fun a => Metric.ball_subset_closedBall.trans (hBall0 a).2) hCov0
  have hCal0 := hO0.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDarb0 : h4IsDarbouxCalibratedAffine (opToCalibratedAffine O0) := hO0.2.2.2.1
  obtain ⟨W_mod0, hW_mod0_nhds, hW_mod0_is, hMod0_at, _⟩ := hO0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRef0_0 := hRef0.2.2.2.2.1.self_of_nhds
  have hAtO := hCal.1.1
  dsimp only [opToCalibratedAffine] at hAtO
  have hCoord0_eq : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : Fin m0),
      AtlasInChart O0.OY (O0.Q 0 ab1 ab2 z) i →
      AtlasInChart O.OY (O.Q 0 ab1 ab2 z) (ref0 i) ∧
      atlasCoord O0.phiY (O0.Q 0 ab1 ab2 z) i = atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref0 i) := by
    intro ab1 ab2 z i hi
    have hS := ((hRef0_0 ab1 ab2 z).2 i hi).1
    have hInO : AtlasInChart O.OY (O.Q 0 ab1 ab2 z) (ref0 i) := by
      have hm := hAtO.2.2.2.2.1 (ref0 i) (O.Q 0 ab1 ab2 z).1 hS.1; rwa [hS.2] at hm
    have hinv := hAtO.2.2.2.2.2.1 (ref0 i) (O.Q 0 ab1 ab2 z).1 _ hS.1
    rw [hS.2] at hinv; exact ⟨hInO, hinv.symm⟩
  obtain ⟨n1, C1, ref1, center, rad, h_to1, h_from1, W_sky1, hC1, _, hRef1, hBall1, hStar1,
    hto1_b, hfrom1_b, hCmp_to1, hCmp_from1, hGerm_01, hGerm_10, hWsky1_nhds, hWsky1_is, _, hWsky1_cov⟩ :=
    h4b1.2.2.2 Lam m0 (opToCalibratedAffine O0) O0.modPatch W_mod0 (fun i y => ρ_req (ref0 i) y)
      hCal0 hDarb0 hW_mod0_nhds hW_mod0_is
      (fun x hx => (hMod0_at x hx).2.2.2.1)
      (fun i ab1 ab2 z hi => by
        dsimp only [opToCalibratedAffine] at hi ⊢
        have hC := hCoord0_eq ab1 ab2 z i hi
        rw [hC.2]; exact hρ (ref0 i) ab1 ab2 z hC.1)
  obtain ⟨O', hOpToCal', hO', hRef1', hSym1'⟩ :=
    h4c1_op_lift_cal hO0 C1 ref1 W_sky1 hC1 hRef1 hWsky1_nhds hWsky1_is hWsky1_cov
  have hRef_all : IsOpFiniteRefinementV2 O O' (fun a => ref0 (ref1 a)) :=
    h4c1_op_refinement_trans hO0 hO' hRef0 hRef1'
  obtain ⟨hto_b, hfrom_b, hCmp_to, hCmp_from, hGerm_O, hGerm_O'⟩ :=
    h4c1a.2.2 Lam ι (Fin m0) (Fin n1) (opToCalibratedAffine O) (opToCalibratedAffine O0) C1 h_to0 h_from0 h_to1 h_from1 hCal hCal0 hC1 hto0_b hfrom0_b hto1_b hfrom1_b
      hCmp_to0 hCmp_from0 hCmp_to1 hCmp_from1 hGerm_O0 hGerm_0O hGerm_01 hGerm_10
  refine ⟨n1, O', fun a => ref0 (ref1 a), center, rad,
    h4CompAffHom (opToCalibratedAffine O0) h_to0 h_to1,
    h4CompAffHom (opToCalibratedAffine O0) h_from1 h_from0,
    hO', hRef_all, fun h => hSym1' (hSym0 h),
    fun a => ⟨(hBall1 a).1,
      by rw [show O'.UY a = C1.U a from congrArg (fun C => C.U a) hOpToCal']; exact (hBall1 a).2.1,
      (hBall1 a).2.2.trans (hRef0.1 (ref1 a)).2.1⟩,
    ?_, hto_b, hfrom_b, by rw [hOpToCal']; exact hCmp_to, by rw [hOpToCal']; exact hCmp_from,
    by rw [hOpToCal']; exact hGerm_O, by rw [hOpToCal']; exact hGerm_O'⟩
  intro a
  obtain ⟨ab1, ab2, z, hSt⟩ := hStar1 a
  refine ⟨ab1, ab2, z, fun b hne => ?_⟩
  have hne1 : (C1.O a b).Nonempty := by
    rwa [show C1.O a b = O'.OY a b from (congrArg (fun C => C.O a b) hOpToCal').symm]
  obtain ⟨hIn0, hSub0⟩ := hSt b hne1
  have hC0 := hCoord0_eq ab1 ab2 z (ref1 b) hIn0
  exact ⟨hC0.1, by rw [← hC0.2]; exact hSub0⟩

/-- Part (3) of `T_h_4c1_direct_quantizer_v1`: finite buffered ball refinement of any
`IsIndependentOperatorObjectV2 Lam O` preserving both `O.Q 0` and an open neighborhood of a
moving sky `O.Q x2`. -/


private lemma h4c1_part3 (h4c1a : T_h_4c1a_cal_restrict_and_comp_v1) (Lam : ℂ) (ι : Type) (O : IndependentOperatorTuple ι) (x2 : MPt)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLoc2 : h4IsOpLocalDataNear O x2) :
    ∃ (n : ℕ) (O' : IndependentOperatorTuple (Fin n))
      (ref : Fin n → ι) (center : Fin n → P9Pt) (rad : Fin n → ℝ)
      (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι),
      IsIndependentOperatorObjectV2 Lam O' ∧
      IsOpFiniteRefinementV2 O O' ref ∧
      (h4HasOrder0SymbolLaw O → h4HasOrder0SymbolLaw O') ∧
      h4IsOpLocalDataNear O' x2 ∧
      h4IsOpRefinementNear O O' ref x2 ∧
      (∀ a : Fin n, 0 < rad a ∧ O'.UY a = Metric.ball (center a) (rad a) ∧
        Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a)) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
        AtlasInChart O.OY (O.Q x2 ab1 ab2 z) i →
        atlasCoord O.phiY (O.Q x2 ab1 ab2 z) i ∈ h_to.Vsrc i) ∧
      (∀ᶠ x in 𝓝 x2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f
          (O.Q x ab1 ab2 z) (O'.Q x ab1 ab2 z) ∧
        ∀ (i : ι) (a : Fin n), AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          let y := atlasCoord O.phiY (O.Q x ab1 ab2 z) i
          y ∈ h_to.Vsrc i → AtlasInChart O'.OY (h_to.f (i, y)) a →
          AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          O'.tau x ab1 ab2 z a = (h_to.unit i a y)⁻¹ * O.tau x ab1 ab2 z i + h_to.shift i a y) ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
        (h4CompAffHom (opToCalibratedAffine O') h_to h_from)
        (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O') (opToCalibratedAffine O')
        (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
        (idCalibratedAffineHom (opToCalibratedAffine O')) := by
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hCal.1.2.2.1
  obtain ⟨W_mod, hW_mod_nhds, _, hMod_at, _⟩ := hMod
  obtain ⟨m0, ref0, c0, r0, hBall0, hCov0⟩ := h4c1_extract_finite_ball_cover O (mem_of_mem_nhds hW_hol_nhds)
    hCal.1.1 hQ_hol hCal.1.2.2.2.self_of_nhds (hMod_at 0 (mem_of_mem_nhds hW_mod_nhds)).2.2.2.1
  have ⟨W2, hW2_nhds, _, hQ2_hol, hW2_at⟩ := hLoc2
  have hx2_W2 : x2 ∈ W2 := mem_of_mem_nhds hW2_nhds
  obtain ⟨m2, ref2, c2, r2, hBall2, hCov2⟩ := h4c1_extract_finite_ball_cover O hx2_W2
    hCal.1.1 hQ2_hol (hW2_at x2 hx2_W2).1 (hW2_at x2 hx2_W2).2.2.2.1.2.2.2.1
  have hm0_pos : 0 < m0 := by
    obtain ⟨a, _⟩ := hCov0 false false (0, 0); exact Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨a⟩).ne'
  have : Nonempty (Fin (m0 + m2)) := ⟨⟨0, Nat.add_pos_left hm0_pos m2⟩⟩
  let ref : Fin (m0 + m2) → ι := Fin.addCases ref0 ref2
  let center : Fin (m0 + m2) → P9Pt := Fin.addCases c0 c2
  let rad : Fin (m0 + m2) → ℝ := Fin.addCases r0 r2
  have hBall_all : ∀ a : Fin (m0 + m2), 0 < rad a ∧ Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a) := by
    intro a; refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · simp only [ref, center, rad, Fin.addCases_left]; exact hBall0 i
    · simp only [ref, center, rad, Fin.addCases_right]; exact hBall2 j
  have hCov0_all : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : Fin (m0 + m2),
      let τ := O.modPatch (ref a)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
      atlasCoord O.phiY (O.Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ Metric.ball (center a) (rad a) := by
    intro ab1 ab2 z
    obtain ⟨i, hi⟩ := hCov0 ab1 ab2 z
    refine ⟨Fin.castAdd m2 i, ?_⟩
    simpa only [ref, center, rad, Fin.addCases_left] using hi
  have hCov2_all : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : Fin (m0 + m2),
      let τ := O.modPatch (ref a)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
      atlasCoord O.phiY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ Metric.ball (center a) (rad a) := by
    intro ab1 ab2 z
    obtain ⟨j, hj⟩ := hCov2 ab1 ab2 z
    refine ⟨Fin.natAdd m0 j, ?_⟩
    simpa only [ref, center, rad, Fin.addCases_right] using hj
  obtain ⟨O', h_to, h_from, hO', hRef', hSym', hU'_eq, _, hto_b, hfrom_b,
    hCmp_to, hCmp_from, hGerm_O, hGerm_O', hMove⟩ :=
    h4c1_op_restrict h4c1a hO ref (fun a => Metric.ball (center a) (rad a))
      (fun _ => Metric.isOpen_ball) (fun a => Metric.ball_subset_closedBall.trans (hBall_all a).2) hCov0_all
  obtain ⟨hLoc2', hRef2', hVsrc2, hMaps2⟩ := hMove x2 hLoc2 hCov2_all
  exact ⟨m0 + m2, O', ref, center, rad, h_to, h_from, hO', hRef', hSym', hLoc2', hRef2',
    fun a => ⟨(hBall_all a).1, by rw [hU'_eq], (hBall_all a).2⟩, hVsrc2, hMaps2,
    hto_b, hfrom_b, hCmp_to, hCmp_from, hGerm_O, hGerm_O'⟩


theorem S_h_4c1b_op_refinement_v1_v1
    (h4b1 : T_h_4b1_darboux_refinement_v1)
    (h4c1a : T_h_4c1a_cal_restrict_and_comp_v1) :
    T_h_4c1b_op_refinement_v1 :=
  ⟨h4c1_part2 h4b1 h4c1a, h4c1_part3 h4c1a⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
