module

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
# Proof of Appendix H.4 Block C1a (`S_h_4c1a_cal_restrict_and_comp_v1_v1`)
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


private lemma h4c1_rootTrans_sq_det (σ τ : P1P1Chart) (q : H3ModQ)
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    let χ : H3ModQ → H3ModQ := fun w =>
      let p := p1p1Coord σ τ (w 0, w 1)
      ![p.1, p.2]
    (h4P1RootTrans σ τ (q 0, q 1)) ^ 2 =
      fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
      fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0] := by
  intro χ
  have h1d : ∀ (a b : Bool) (z : ℂ), (a ≠ b → z ≠ 0) →
      (if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹) ^ 2 =
      if a = b then 1 else -(z ^ 2)⁻¹ := by
    intro a b z hab
    cases a <;> cases b <;> simp [h4P1Phase]
    · rw [mul_pow, Complex.I_sq]; ring
    · field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hd0 : HasFDerivAt (fun w : H3ModQ => χ w 0)
      ((if σ.1 = τ.1 then (1 : ℂ) else -(q 0 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) q := by
    by_cases h : σ.1 = τ.1
    · have heq : (fun w : H3ModQ => χ w 0) = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte, one_smul]; exact ContinuousLinearMap.hasFDerivAt _
    · have heq : (fun w : H3ModQ => χ w 0) = fun w => (w 0)⁻¹ :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte]
      exact (hasDerivAt_inv (h1 h)).comp_hasFDerivAt q
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt
  have hd1 : HasFDerivAt (fun w : H3ModQ => χ w 1)
      ((if σ.2 = τ.2 then (1 : ℂ) else -(q 1 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) q := by
    by_cases h : σ.2 = τ.2
    · have heq : (fun w : H3ModQ => χ w 1) = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte, one_smul]; exact ContinuousLinearMap.hasFDerivAt _
    · have heq : (fun w : H3ModQ => χ w 1) = fun w => (w 1)⁻¹ :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte]
      exact (hasDerivAt_inv (h2 h)).comp_hasFDerivAt q
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt
  rw [hd0.fderiv, hd1.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    mul_one, mul_zero, sub_zero, h4P1RootTrans, mul_pow, h1d σ.1 τ.1 (q 0) h1, h1d σ.2 τ.2 (q 1) h2]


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


private lemma h4c1_atlas_restrict_open {Lam : ℂ} {ι κ : Type} [Nonempty κ]
    (C : CalibratedAffineTuple ι) (ref : κ → ι) (U' : κ → Set P9Pt)
    (hC : IsCalibratedAffineObject Lam C)
    (hOU' : ∀ a, IsOpen (U' a))
    (hSubU' : ∀ a, U' a ⊆ C.U (ref a))
    (hCov0 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : κ, AtlasInChart C.O (C.Q 0 ab1 ab2 z) (ref a) ∧
        atlasCoord C.phi (C.Q 0 ab1 ab2 z) (ref a) ∈ U' a) :
    ∃ (C' : CalibratedAffineTuple κ)
      (h_to : CalibratedAffineHom ι κ) (h_from : CalibratedAffineHom κ ι)
      (W_cov : Set MPt),
      IsCalibratedAffineObject Lam C' ∧
      (h4IsDarbouxCalibratedAffine C → h4IsDarbouxCalibratedAffine C') ∧
      C'.U = U' ∧
      (∀ a b, C'.O a b = {y ∈ C.O (ref a) (ref b) | y ∈ U' a ∧ C.phi (ref a) (ref b) y ∈ U' b}) ∧
      (∀ a b, C'.phi a b = C.phi (ref a) (ref b)) ∧
      (∀ a, C'.alpha a = C.alpha (ref a)) ∧
      (∀ a b, C'.c a b = C.c (ref a) (ref b)) ∧
      (∀ a b, C'.a a b = C.a (ref a) (ref b)) ∧
      (∀ x ab1 ab2 z a, C'.tau x ab1 ab2 z a = C.tau x ab1 ab2 z (ref a)) ∧
      C'.e0 = C.e0 ∧ C'.beta0 = C.beta0 ∧
      W_cov ∈ 𝓝 (0 : MPt) ∧ IsOpen W_cov ∧
      (∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ∧
          AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
        (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
          AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
        (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
          AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
            atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a)) ∧
      (∀ (x : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : κ, AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
          atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a) →
        (∃ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ∧
          AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
        (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
          AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
            atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a) ∧
        (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
          AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z))) ∧
      h_to.base = id ∧ h_from.base = id ∧
      (∀ i, h_to.Vsrc i = {y ∈ C.U i | ∃ a : κ, y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a}) ∧
      (∀ i a y, h_to.unit i a y = C.c i (ref a) y ∧ h_to.shift i a y = C.a i (ref a) y) ∧
      (∀ (p : ι × P9Pt) (q : κ × P9Pt),
        AtlasMapsTo C.O C.phi C'.O C'.phi h_to.Vsrc h_to.f p q ↔
          ∃ a y, y ∈ U' a ∧ AtlasSame C.O C.phi p (ref a, y) ∧ AtlasSame C'.O C'.phi (a, y) q) ∧
      IsCalibratedAffineComparison C C' h_to ∧
      IsCalibratedAffineComparison C' C h_from ∧
      CalibratedAffineComparisonGermEq C C
        (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq C' C'
        (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C') := by
  have hAt : IsHoloAtlas 5 C.U C.O C.phi := hC.1.1
  have hCon : IsHoloContact C.U C.O C.phi C.alpha C.c := hC.1.2.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hC.1.2.2.1
  have hSky_ev := hC.1.2.2.2
  have hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a := hC.2.2.2.1
  have hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau := hC.2.2.2.2.1
  let a_def : κ := Classical.arbitrary κ
  let O' : κ → κ → Set P9Pt := fun a b =>
    {y ∈ C.O (ref a) (ref b) | y ∈ U' a ∧ C.phi (ref a) (ref b) y ∈ U' b}
  let Q' : MPt → Bool → Bool → ℂ × ℂ → κ × P9Pt := fun x ab1 ab2 z =>
    if h : ∃ a : κ, AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a then
      (h.choose, atlasCoord C.phi (C.Q x ab1 ab2 z) (ref h.choose))
    else (a_def, 0)
  let C' : CalibratedAffineTuple κ :=
    { U := U'
      O := O'
      phi := fun a b => C.phi (ref a) (ref b)
      alpha := fun a => C.alpha (ref a)
      c := fun a b => C.c (ref a) (ref b)
      Q := Q'
      a := fun a b => C.a (ref a) (ref b)
      tau := fun x ab1 ab2 z a => C.tau x ab1 ab2 z (ref a)
      e0 := C.e0
      beta0 := C.beta0 }
  -- Step 1: C' is a holomorphic atlas & contact structure & torsor
  have hAt' : IsHoloAtlas 5 C'.U C'.O C'.phi := by
    refine ⟨hOU', fun a b => ?_, fun a => ?_, fun a b => ?_, fun a b => ?_,
      fun a b y hy => hAt.2.2.2.2.2.1 (ref a) (ref b) y hy.1,
      fun a b c y hy hbc => ?_, fun a b x hx y hy ⟨s, hs, hsx, hsy⟩ => ?_⟩
    · refine ⟨?_, fun y hy => hy.2.1⟩
      have h1 : IsOpen (C.O (ref a) (ref b) ∩ U' a) := (hAt.2.1 _ _).1.inter (hOU' a)
      have h2 : ContinuousOn (C.phi (ref a) (ref b)) (C.O (ref a) (ref b) ∩ U' a) :=
        (hAt.2.2.2.1 _ _).continuousOn.mono Set.inter_subset_left
      have heq : C'.O a b = (C.O (ref a) (ref b) ∩ U' a) ∩ C.phi (ref a) (ref b) ⁻¹' U' b := by
        ext z; dsimp only [C', O']; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
      rw [heq]; exact h2.isOpen_inter_preimage h1 (hOU' b)
    · refine ⟨?_, fun y hy => (hAt.2.2.1 (ref a)).2 y (hSubU' a hy)⟩
      ext y; dsimp only [C', O']; simp only [Set.mem_ofPred_eq, (hAt.2.2.1 (ref a)).1]
      exact ⟨fun h => h.2.1, fun h => ⟨hSubU' a h, h, by rwa [(hAt.2.2.1 (ref a)).2 y (hSubU' a h)]⟩⟩
    · exact (hAt.2.2.2.1 (ref a) (ref b)).mono fun _ hy => hy.1
    · intro y hy
      exact ⟨hAt.2.2.2.2.1 _ _ hy.1, hy.2.2, by rw [hAt.2.2.2.2.2.1 _ _ y hy.1]; exact hy.2.1⟩
    · have hc := hAt.2.2.2.2.2.2.1 (ref a) (ref b) (ref c) y hy.1 hbc.1
      exact ⟨⟨hc.1, hy.2.1, by rw [← hc.2]; exact hbc.2.2⟩, hc.2⟩
    · have hcl := hAt.2.2.2.2.2.2.2 (ref a) (ref b) x (hSubU' a hx) y (hSubU' b hy)
        ⟨s, fun m => (hs m).1, hsx, hsy⟩
      exact ⟨⟨hcl.1, hx, by rw [hcl.2]; exact hy⟩, hcl.2⟩
  have hCon' : IsHoloContact C'.U C'.O C'.phi C'.alpha C'.c :=
    ⟨⟨fun a b => (hCon.1.1 (ref a) (ref b)).mono fun _ hy => hy.1,
      fun a y hy => hCon.1.2.1 (ref a) y (hSubU' a hy),
      fun a b c y hy hbc => hCon.1.2.2 (ref a) (ref b) (ref c) y hy.1 hbc.1⟩,
     fun a => (hCon.2.1 (ref a)).mono (hSubU' a),
     fun a y hy => hCon.2.2.1 (ref a) y (hSubU' a hy),
     fun a y hy => hCon.2.2.2.1 (ref a) y (hSubU' a hy),
     fun a b y hy => hCon.2.2.2.2 (ref a) (ref b) y hy.1⟩
  have hTor' : IsCalibratedAffineTorsor C'.U C'.O C'.phi C'.c C'.a :=
    ⟨fun a b => (hTor.1 (ref a) (ref b)).mono fun _ hy => hy.1,
     fun a y hy => hTor.2.1 (ref a) y (hSubU' a hy),
     fun a b c y hy hbc => hTor.2.2 (ref a) (ref b) (ref c) y hy.1 hbc.1⟩
  -- Step 2: Pointwise characterization of C'.Q whenever covered by U'
  have hQ'_pt : ∀ (x : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a) →
      (∃ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ∧
        AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
        AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
          atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a) ∧
      (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) := by
    intro x ab1 ab2 z hEx
    let a0 : κ := hEx.choose
    have ha0 : AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a0) ∧
        atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a0) ∈ U' a0 := hEx.choose_spec
    have hQeq : C'.Q x ab1 ab2 z = (a0, atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a0)) := by
      simp only [C', Q', dite_eq_left hEx]; rfl
    have hIff : ∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
        AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
          atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a := by
      intro a
      rw [hQeq]
      constructor
      · intro hIn
        have hc := hAt.2.2.2.2.2.2.1 (C.Q x ab1 ab2 z).1 (ref a0) (ref a) (C.Q x ab1 ab2 z).2 ha0.1 hIn.1
        exact ⟨hc.1, by dsimp only [atlasCoord]; rw [← hc.2]; exact hIn.2.2⟩
      · rintro ⟨hIn, hMem⟩
        have hov := h4c1_atlas_in_overlap hAt ha0.1 hIn
        exact ⟨hov.1, ha0.2, by rw [hov.2]; exact hMem⟩
    have hSame : ∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z) := by
      intro a hIn
      have hC_in := (hIff a).mp hIn
      have hCoord : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) := by
        rw [hQeq]; dsimp only [atlasCoord, C']
        exact (h4c1_atlas_in_overlap hAt ha0.1 hC_in.1).2
      rw [hCoord]
      exact ⟨hAt.2.2.2.2.1 _ _ hC_in.1, hAt.2.2.2.2.2.1 _ _ _ hC_in.1⟩
    have ha0_in : AtlasInChart C'.O (C'.Q x ab1 ab2 z) a0 := (hIff a0).mpr ha0
    exact ⟨⟨a0, ha0_in, hSame a0 ha0_in⟩, hIff, hSame⟩
  -- Step 3: Compactness of the 4 closed unit polydiscs gives open W_cov ∈ 𝓝 0 where U' covers C.Q x
  obtain ⟨W_open_hol, hW_open_sub, hW_open_is, h0_W_open⟩ := mem_nhds_iff.mp hW_hol_nhds
  obtain ⟨W_sky_o, hW_sky_sub, hW_sky_is, h0_W_sky⟩ := mem_nhds_iff.mp hSky_ev
  have hCov_nbhd : ∃ W_cov : Set MPt, W_cov ∈ 𝓝 (0 : MPt) ∧ IsOpen W_cov ∧
      W_cov ⊆ W_open_hol ∩ W_sky_o ∧
      ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ a : κ, AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
          atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a := by
    let D1 : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
    have hK_D1 : IsCompact D1 := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
    have hChart : ∀ (ab1 ab2 : Bool), ∃ δ > 0, Metric.ball (0 : MPt) δ ⊆ W_open_hol ∩ W_sky_o ∧
        ∀ x ∈ Metric.ball (0 : MPt) δ, ∀ w ∈ D1,
          ∃ a : κ, AtlasInChart C.O (C.Q x ab1 ab2 w) (ref a) ∧
            atlasCoord C.phi (C.Q x ab1 ab2 w) (ref a) ∈ U' a := by
      intro ab1 ab2
      have hloc : ∀ w ∈ D1, ∃ (a : κ) (δw εw : ℝ), 0 < δw ∧ 0 < εw ∧
          Metric.ball (0 : MPt) δw ⊆ W_open_hol ∩ W_sky_o ∧
          ∀ x ∈ Metric.ball (0 : MPt) δw, ∀ w' ∈ Metric.ball w εw,
            AtlasInChart C.O (C.Q x ab1 ab2 w') (ref a) ∧
            atlasCoord C.phi (C.Q x ab1 ab2 w') (ref a) ∈ U' a := by
        intro w _
        obtain ⟨a, haIn, haMem⟩ := hCov0 ab1 ab2 w
        have hIn_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (0, w)) ⟨hW_open_sub h0_W_open, trivial⟩ haIn
        have hDiff := h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) (y := (0, w)) ⟨hW_open_sub h0_W_open, trivial⟩ haIn
        have hMem_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (0, w),
            atlasCoord C.phi (C.Q p.1 ab1 ab2 p.2) (ref a) ∈ U' a :=
          hDiff.continuousAt.preimage_mem_nhds ((hOU' a).mem_nhds haMem)
        have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (0, w), p.1 ∈ W_open_hol ∩ W_sky_o :=
          continuous_fst.continuousAt.eventually ((hW_open_is.inter hW_sky_is).mem_nhds ⟨h0_W_open, h0_W_sky⟩)
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hW_ev.and (hIn_ev.and hMem_ev))
        refine ⟨a, r, r, hr_pos, hr_pos, fun x hx => ?_, fun x hx w' hw' => ?_⟩
        · have hdist : dist (x, w) (0, w) < r := by
            rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hx) hr_pos
          exact (hr_sub hdist).1
        · have hdist : dist (x, w') (0, w) < r := by
            rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hw')
          exact (hr_sub hdist).2
      choose af δf εf hδf hεf hWf hCovf using hloc
      obtain ⟨F, hF_cov⟩ := hK_D1.elim_nhds_subcover (fun w => if h : w ∈ D1 then Metric.ball w (εf w h) else ∅)
        (fun w hw => by rw [dite_eq_left hw]; exact Metric.ball_mem_nhds w (hεf w hw))
      have hF_ne : F.Nonempty := by
        have h00 : ((0 : ℂ), (0 : ℂ)) ∈ D1 := ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩
        have hmem := hF_cov.2 h00; simp only [Set.mem_iUnion] at hmem
        obtain ⟨w, hwF, _⟩ := hmem; exact ⟨w, hwF⟩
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
        have hwD : w ∈ D1 := (Finset.mem_filter.mp hw).2
        rw [dite_eq_left hwD]; exact hδf w hwD
      refine ⟨δ_min, hδ_pos, ?_, ?_⟩
      · obtain ⟨w0, hw0⟩ := hF'_ne
        have hw0D := (Finset.mem_filter.mp hw0).2
        have hle : δ_min ≤ δf w0 hw0D := by
          have := Finset.inf'_le (f := fun w => if h : w ∈ D1 then δf w h else 1) hw0
          rwa [dite_eq_left hw0D] at this
        exact (Metric.ball_subset_ball hle).trans (hWf w0 hw0D)
      · intro x hx w hw
        have hmem := hF_cov.2 hw; simp only [Set.mem_iUnion] at hmem
        obtain ⟨w0, hw0F, hbw⟩ := hmem
        by_cases hw0D : w0 ∈ D1
        · rw [dite_eq_left hw0D] at hbw
          have hw0F' : w0 ∈ F' := Finset.mem_filter.mpr ⟨hw0F, hw0D⟩
          have hle : δ_min ≤ δf w0 hw0D := by
            have := Finset.inf'_le (f := fun w => if h : w ∈ D1 then δf w h else 1) hw0F'
            rwa [dite_eq_left hw0D] at this
          exact ⟨af w0 hw0D, hCovf w0 hw0D x (Metric.ball_subset_ball hle hx) w hbw⟩
        · simp [hw0D] at hbw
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
    refine ⟨Metric.ball (0 : MPt) δ, Metric.ball_mem_nhds 0 hδ_pos, Metric.isOpen_ball,
      (Metric.ball_subset_ball (hδ_le false false)).trans (hδc_sub false false), ?_⟩
    intro x hx ab1 ab2 z
    obtain ⟨ab1', ab2', w, hw1, hw2, hSame_p1⟩ := h4c1_p1p1_unit_rep ab1 ab2 z
    have hwD : w ∈ D1 := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw1,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hw2⟩
    obtain ⟨a, haIn, haMem⟩ := hδc_cov ab1' ab2' x (Metric.ball_subset_ball (hδ_le ab1' ab2') hx) w hwD
    have hSky_x : IsSkyAt C.O C.phi C.alpha C.c C.Q x := hW_sky_sub ((hδc_sub false false (Metric.ball_subset_ball (hδ_le false false) hx)).2)
    have hSameQ : AtlasSame C.O C.phi (C.Q x ab1 ab2 z) (C.Q x ab1' ab2' w) :=
      hSky_x.1 ab1 ab2 z ab1' ab2' w hSame_p1
    have hc := hAt.2.2.2.2.2.2.1 (C.Q x ab1 ab2 z).1 (C.Q x ab1' ab2' w).1 (ref a)
      (C.Q x ab1 ab2 z).2 hSameQ.1 (by rwa [hSameQ.2])
    exact ⟨a, hc.1, by dsimp only [atlasCoord]; rw [← hc.2, hSameQ.2]; exact haMem⟩
  obtain ⟨W_cov, hW_cov_nhds, hW_cov_open, hW_cov_sub, hW_cov⟩ := hCov_nbhd
  -- Step 4: Coordinate agreement of C'.Q and C.Q on W_cov
  have hQ'_coord_eq : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) := by
    intro x hx ab1 ab2 z a hIn
    have hpt := hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)
    have hS := hpt.2.2 a hIn
    exact ⟨(hpt.2.1 a).mp hIn |>.1, by
      have hi := hAt.2.2.2.2.2.1 (ref a) (C.Q x ab1 ab2 z).1 _ hS.1
      rw [hS.2] at hi; exact hi.symm⟩
  have hQ'_hol : ∀ ab1 ab2, IsAtlasHolOn C'.O C'.phi (W_cov ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C'.Q y.1 ab1 ab2 y.2) := by
    intro ab1 ab2 ⟨x, z⟩ ⟨hx, _⟩
    obtain ⟨a, haIn, haMem⟩ := hW_cov x hx ab1 ab2 z
    have hIn_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ haIn
    have hDiff := h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ haIn
    have hMem_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z),
        atlasCoord C.phi (C.Q p.1 ab1 ab2 p.2) (ref a) ∈ U' a :=
      hDiff.continuousAt.preimage_mem_nhds ((hOU' a).mem_nhds haMem)
    have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_cov :=
      continuous_fst.continuousAt.eventually (hW_cov_open.mem_nhds hx)
    refine ⟨a, ?_, ?_⟩
    · filter_upwards [hW_ev, hIn_ev, hMem_ev] with p hpW hpIn hpMem
      exact ((hQ'_pt p.1 ab1 ab2 p.2 (hW_cov p.1 hpW ab1 ab2 p.2)).2.1 a).mpr ⟨hpIn, hpMem⟩
    · refine hDiff.congr_of_eventuallyEq ?_
      filter_upwards [hW_ev, hIn_ev, hMem_ev] with p hpW hpIn hpMem
      have hIn' := ((hQ'_pt p.1 ab1 ab2 p.2 (hW_cov p.1 hpW ab1 ab2 p.2)).2.1 a).mpr ⟨hpIn, hpMem⟩
      exact (hQ'_coord_eq p.1 hpW ab1 ab2 p.2 a hIn').2
  have hQ'_coord_ev : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) =ᶠ[𝓝 (x, z)]
        (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (ref a)) := by
    intro x hx ab1 ab2 z a hIn
    have hIn_ev := h4c1_atlas_inChart_open hAt' (hQ'_hol ab1 ab2) (y := (x, z)) ⟨hx, trivial⟩ hIn
    have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_cov :=
      continuous_fst.continuousAt.eventually (hW_cov_open.mem_nhds hx)
    filter_upwards [hW_ev, hIn_ev] with p hpW hpIn
    exact (hQ'_coord_eq p.1 hpW ab1 ab2 p.2 a hpIn).2
  have hSkyKod_eq : ∀ x ∈ W_cov, ∀ v (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      skyKod C'.phi C'.alpha C'.Q x v ab1 ab2 z a =
        skyKod C.phi C.alpha C.Q x v ab1 ab2 z (ref a) := by
    intro x hx v ab1 ab2 z a hIn
    have hEq_x : (fun x' => atlasCoord C'.phi (C'.Q x' ab1 ab2 z) a) =ᶠ[𝓝 x]
        (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a)) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hQ'_coord_ev x hx ab1 ab2 z a hIn)
    dsimp only [skyKod, C']
    rw [(hQ'_coord_eq x hx ab1 ab2 z a hIn).2, hEq_x.fderiv_eq]
  -- Step 5: IsSkyIncidence for C'
  have hSkyAt' : ∀ x ∈ W_cov, IsSkyAt C'.O C'.phi C'.alpha C'.c C'.Q x := by
    intro x hx
    have hSx : IsSkyAt C.O C.phi C.alpha C.c C.Q x := hW_sky_sub (hW_cov_sub hx).2
    have hSame'_iff : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ),
        AtlasSame C'.O C'.phi (C'.Q x ab1 ab2 z) (C'.Q x ab1' ab2' z') ↔
          AtlasSame C.O C.phi (C.Q x ab1 ab2 z) (C.Q x ab1' ab2' z') := by
      intro ab1 ab2 z ab1' ab2' z'
      have h1 := hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)
      have h2 := hQ'_pt x ab1' ab2' z' (hW_cov x hx ab1' ab2' z')
      let a1 := (C'.Q x ab1 ab2 z).1
      let a2 := (C'.Q x ab1' ab2' z').1
      have h1_in : AtlasInChart C'.O (C'.Q x ab1 ab2 z) a1 := by
        change (C'.Q x ab1 ab2 z).2 ∈ C'.O a1 a1
        rw [(hAt'.2.2.1 a1).1]
        dsimp only [a1, C', Q']; rw [dite_eq_left (hW_cov x hx ab1 ab2 z)]
        exact (hW_cov x hx ab1 ab2 z).choose_spec.2
      have h2_in : AtlasInChart C'.O (C'.Q x ab1' ab2' z') a2 := by
        change (C'.Q x ab1' ab2' z').2 ∈ C'.O a2 a2
        rw [(hAt'.2.2.1 a2).1]
        dsimp only [a2, C', Q']; rw [dite_eq_left (hW_cov x hx ab1' ab2' z')]
        exact (hW_cov x hx ab1' ab2' z').choose_spec.2
      have hS1 := h1.2.2 a1 h1_in
      have hS2 := h2.2.2 a2 h2_in
      have hC1 : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1 = (C'.Q x ab1 ab2 z).2 :=
        (hAt'.2.2.1 a1).2 _ (by rwa [← (hAt'.2.2.1 a1).1])
      have hC2 : atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2 = (C'.Q x ab1' ab2' z').2 :=
        (hAt'.2.2.1 a2).2 _ (by rwa [← (hAt'.2.2.1 a2).1])
      rw [hC1] at hS1; rw [hC2] at hS2
      have h1U : (C'.Q x ab1 ab2 z).2 ∈ U' a1 := by
        change (C'.Q x ab1 ab2 z).2 ∈ C'.U a1; rwa [← (hAt'.2.2.1 a1).1]
      have h2U : (C'.Q x ab1' ab2' z').2 ∈ U' a2 := by
        change (C'.Q x ab1' ab2' z').2 ∈ C'.U a2; rwa [← (hAt'.2.2.1 a2).1]
      constructor
      · intro hS'
        have hS12 : AtlasSame C.O C.phi (ref a1, (C'.Q x ab1 ab2 z).2) (ref a2, (C'.Q x ab1' ab2' z').2) :=
          ⟨hS'.1.1, hS'.2⟩
        exact h4c1_atlas_same_trans hAt (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hS1) hS12) hS2
      · intro hS
        have hres := h4c1_atlas_same_trans hAt (h4c1_atlas_same_trans hAt hS1 hS) (h4c1_atlas_same_symm hAt hS2)
        exact ⟨⟨hres.1, h1U, by rw [hres.2]; exact h2U⟩, hres.2⟩
    refine ⟨fun a b z a' b' z' hp => (hSame'_iff a b z a' b' z').mpr (hSx.1 a b z a' b' z' hp),
      ⟨fun a b z a' b' z' hs => hSx.2.1.1 a b z a' b' z' ((hSame'_iff a b z a' b' z').mp hs),
       fun a b z j hIn => ?_⟩,
      fun a b z j hIn w => ?_, ?_, ?_, ?_, fun a b z j hIn => ?_⟩
    · have hEq_z : (fun z' => atlasCoord C'.phi (C'.Q x a b z') j) =ᶠ[𝓝 z]
          (fun z' => atlasCoord C.phi (C.Q x a b z') (ref j)) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (hQ'_coord_ev x hx a b z j hIn)
      rw [hEq_z.fderiv_eq]; exact hSx.2.1.2 a b z (ref j) (hQ'_coord_eq x hx a b z j hIn).1
    · have hEq_z : (fun z' => atlasCoord C'.phi (C'.Q x a b z') j) =ᶠ[𝓝 z]
          (fun z' => atlasCoord C.phi (C.Q x a b z') (ref j)) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (hQ'_coord_ev x hx a b z j hIn)
      dsimp only [C']; rw [(hQ'_coord_eq x hx a b z j hIn).2, hEq_z.fderiv_eq]
      exact hSx.2.2.1 a b z (ref j) (hQ'_coord_eq x hx a b z j hIn).1 w
    · obtain ⟨s, hs, hsnz⟩ := hSx.2.2.2.1
      refine ⟨fun a b z j => s a b z (ref j), ⟨?_, ?_, ?_, ?_⟩, fun a b z j hIn =>
        hsnz a b z (ref j) (hQ'_coord_eq x hx a b z j hIn).1⟩
      · intro a b j
        exact (hs.1 a b (ref j)).mono fun z hz => (hQ'_coord_eq x hx a b z j hz).1
      · intro a b z i j hi hj
        dsimp only [C']; rw [(hQ'_coord_eq x hx a b z i hi).2]
        exact hs.2.1 a b z (ref i) (ref j) (hQ'_coord_eq x hx a b z i hi).1 (hQ'_coord_eq x hx a b z j hj).1
      · intro b z j hz h1 h2
        exact hs.2.2.1 b z (ref j) hz (hQ'_coord_eq x hx false b z j h1).1 (hQ'_coord_eq x hx true b _ j h2).1
      · intro a z j hz h1 h2
        exact hs.2.2.2 a z (ref j) hz (hQ'_coord_eq x hx a false z j h1).1 (hQ'_coord_eq x hx a true _ j h2).1
    · intro v hv
      apply hSx.2.2.2.2.1 v; intro a b z j hIn
      obtain ⟨a0, ha0In, _⟩ := (hQ'_pt x a b z (hW_cov x hx a b z)).1
      have hEq0 := hv a b z a0 ha0In
      rw [hSkyKod_eq x hx v a b z a0 ha0In] at hEq0
      have hIn0 := (hQ'_coord_eq x hx a b z a0 ha0In).1
      have h0j := (h4c1_atlas_in_overlap hAt hIn0 hIn).1
      have hCoordEq : (fun x' => atlasCoord C.phi (C.Q x' a b z) j) =ᶠ[𝓝 x]
          (fun x' => C.phi (ref a0) j (atlasCoord C.phi (C.Q x' a b z) (ref a0))) := by
        have hIn0_ev := h4c1_atlas_inChart_open hAt (hQ_hol a b) (y := (x, z)) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn0
        have hDiff0 := h4c1_atlasCoord_diffAt hAt (hQ_hol a b) (y := (x, z)) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn0
        have hIn0_x := (continuous_id.prodMk continuous_const).continuousAt.eventually hIn0_ev
        have hMem_x := ((continuous_id.prodMk continuous_const).continuousAt.eventually
          (hDiff0.continuousAt.preimage_mem_nhds ((hAt.2.1 (ref a0) j).1.mem_nhds h0j)))
        filter_upwards [hIn0_x, hMem_x] with x' hx1 hx2
        exact (hAt.2.2.2.2.2.2.1 (C.Q x' a b z).1 (ref a0) j (C.Q x' a b z).2 hx1 hx2).2.symm
      have hDiff0_x : DifferentiableAt ℂ (fun x' => atlasCoord C.phi (C.Q x' a b z) (ref a0)) x :=
        (h4c1_atlasCoord_diffAt hAt (hQ_hol a b) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn0).comp x
          (differentiableAt_id.prodMk (differentiableAt_const z))
      have hPhi_diff : DifferentiableAt ℂ (C.phi (ref a0) j) (atlasCoord C.phi (C.Q x a b z) (ref a0)) :=
        (hAt.2.2.2.1 (ref a0) j).differentiableAt ((hAt.2.1 (ref a0) j).1.mem_nhds h0j)
      have hCoordJ : atlasCoord C.phi (C.Q x a b z) j = C.phi (ref a0) j (atlasCoord C.phi (C.Q x a b z) (ref a0)) :=
        hCoordEq.self_of_nhds
      dsimp only [skyKod] at hEq0 ⊢
      have hfcomp : fderiv ℂ (fun x' => C.phi (ref a0) j (atlasCoord C.phi (C.Q x' a b z) (ref a0))) x =
          (fderiv ℂ (C.phi (ref a0) j) (atlasCoord C.phi (C.Q x a b z) (ref a0))).comp
            (fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' a b z) (ref a0)) x) :=
        fderiv_comp x hPhi_diff hDiff0_x
      rw [hCoordEq.fderiv_eq, hfcomp, ContinuousLinearMap.comp_apply,
        hCoordJ, hCon.2.2.2.2 (ref a0) j _ h0j, hEq0, mul_zero]
    · intro s hs
      -- Extend sky section s on C' to a sky section s_C on C using c transitions
      let sC : Bool → Bool → ℂ × ℂ → ι → ℂ := fun a b z j =>
        let a0 := (hW_cov x hx a b z).choose
        C.c (ref a0) j (atlasCoord C.phi (C.Q x a b z) (ref a0)) * s a b z a0
      have hsC_eq : ∀ a b z j (i : κ), AtlasInChart C.O (C.Q x a b z) j →
          AtlasInChart C'.O (C'.Q x a b z) i →
          sC a b z j = C.c (ref i) j (atlasCoord C.phi (C.Q x a b z) (ref i)) * s a b z i := by
        intro a b z j i hInj hIni
        let a0 := (hW_cov x hx a b z).choose
        have ha0 := (hW_cov x hx a b z).choose_spec
        have ha0_in : AtlasInChart C'.O (C'.Q x a b z) a0 :=
          ((hQ'_pt x a b z (hW_cov x hx a b z)).2.1 a0).mpr ha0
        have hs_tr := hs.2.1 a b z i a0 hIni ha0_in
        rw [(hQ'_coord_eq x hx a b z i hIni).2] at hs_tr
        have hi_in := (hQ'_coord_eq x hx a b z i hIni).1
        have hov_i0 := h4c1_atlas_in_overlap hAt hi_in ha0.1
        have h0j := (h4c1_atlas_in_overlap hAt ha0.1 hInj).1
        dsimp only [sC]
        rw [hs_tr, ← mul_assoc]
        have hcoc := hCon.1.2.2 (ref i) (ref a0) j (atlasCoord C.phi (C.Q x a b z) (ref i)) hov_i0.1
          (by rwa [hov_i0.2])
        rw [hov_i0.2] at hcoc; rw [hcoc]
      have hsC : IsSkyLineSection C.O C.phi C.c (C.Q x) 0 0 sC := by
        refine ⟨fun a b j => fun z hz => ?_, fun a b z i j hi hj => ?_,
          fun b z j hz h1 h2 => ?_, fun a z j hz h1 h2 => ?_⟩
        · obtain ⟨i, hiIn, hiMem⟩ := hW_cov x hx a b z
          have hiIn' : AtlasInChart C'.O (C'.Q x a b z) i := ((hQ'_pt x a b z (hW_cov x hx a b z)).2.1 i).mpr ⟨hiIn, hiMem⟩
          have hIn_i_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
            (h4c1_atlas_inChart_open hAt' (hQ'_hol a b) ⟨hx, trivial⟩ hiIn')
          have hIn_j_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
            (h4c1_atlas_inChart_open hAt (hQ_hol a b) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hz)
          have hDiff_i : DifferentiableAt ℂ (fun z' => atlasCoord C.phi (C.Q x a b z') (ref i)) z :=
            (h4c1_atlasCoord_diffAt hAt (hQ_hol a b) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hiIn).comp z
              ((differentiableAt_const x).prodMk differentiableAt_id)
          have hij : atlasCoord C.phi (C.Q x a b z) (ref i) ∈ C.O (ref i) j :=
            (h4c1_atlas_in_overlap hAt hiIn hz).1
          have hc_diff : DifferentiableAt ℂ (fun z' => C.c (ref i) j (atlasCoord C.phi (C.Q x a b z') (ref i))) z :=
            ((hCon.1.1 (ref i) j).differentiableAt ((hAt.2.1 (ref i) j).1.mem_nhds hij)).comp z hDiff_i
          have hs_diff : DifferentiableAt ℂ (fun z' => s a b z' i) z :=
            (hs.1 a b i).differentiableAt (Filter.mem_of_superset hIn_i_ev fun _ h => h)
          have hprod := hc_diff.mul hs_diff
          refine (hprod.congr_of_eventuallyEq ?_).differentiableWithinAt
          filter_upwards [hIn_i_ev, hIn_j_ev] with z' hz'i hz'j
          exact hsC_eq a b z' j i hz'j hz'i
        · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x a b z (hW_cov x hx a b z)).1
          rw [hsC_eq a b z j k hj hkIn, hsC_eq a b z i k hi hkIn, ← mul_assoc]
          have hov_ki := h4c1_atlas_in_overlap hAt (hQ'_coord_eq x hx a b z k hkIn).1 hi
          have hij := (h4c1_atlas_in_overlap hAt hi hj).1
          have hcoc := hCon.1.2.2 (ref k) i j _ hov_ki.1 (by rwa [hov_ki.2])
          rw [hov_ki.2] at hcoc; rw [hcoc]
        · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x false b z (hW_cov x hx false b z)).1
          have hS := hSx.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          have hkIn2 : AtlasInChart C'.O (C'.Q x true b (z.1⁻¹, z.2)) k := by
            have hS' := (hSame'_iff false b z true b (z.1⁻¹, z.2)).mpr hS
            have hS'i := h4c1_atlas_same_symm hAt' hS'
            exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
          rw [hsC_eq false b z j k h1 hkIn, hsC_eq true b (z.1⁻¹, z.2) j k h2 hkIn2]
          have hCoordEq : atlasCoord C.phi (C.Q x false b z) (ref k) =
              atlasCoord C.phi (C.Q x true b (z.1⁻¹, z.2)) (ref k) := by
            have hc := (hAt.2.2.2.2.2.2.1 _ _ (ref k) _ hS.1 (by rw [hS.2]; exact (hQ'_coord_eq x hx true b _ k hkIn2).1)).2
            rw [hS.2] at hc; exact hc.symm
          rw [hCoordEq, hs.2.2.1 b z k hz hkIn hkIn2]; simp
        · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x a false z (hW_cov x hx a false z)).1
          have hS := hSx.1 a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩
          have hkIn2 : AtlasInChart C'.O (C'.Q x a true (z.1, z.2⁻¹)) k := by
            have hS' := (hSame'_iff a false z a true (z.1, z.2⁻¹)).mpr hS
            have hS'i := h4c1_atlas_same_symm hAt' hS'
            exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
          rw [hsC_eq a false z j k h1 hkIn, hsC_eq a true (z.1, z.2⁻¹) j k h2 hkIn2]
          have hCoordEq : atlasCoord C.phi (C.Q x a false z) (ref k) =
              atlasCoord C.phi (C.Q x a true (z.1, z.2⁻¹)) (ref k) := by
            have hc := (hAt.2.2.2.2.2.2.1 _ _ (ref k) _ hS.1 (by rw [hS.2]; exact (hQ'_coord_eq x hx a true _ k hkIn2).1)).2
            rw [hS.2] at hc; exact hc.symm
          rw [hCoordEq, hs.2.2.2 a z k hz hkIn hkIn2]; simp
      obtain ⟨v, hv⟩ := hSx.2.2.2.2.2.1 sC hsC
      refine ⟨v, fun a b z i hIn => ?_⟩
      have hC_in := (hQ'_coord_eq x hx a b z i hIn).1
      have h1 := hv a b z (ref i) hC_in
      rw [hsC_eq a b z (ref i) i hC_in hIn] at h1
      have hci1 : C.c (ref i) (ref i) (atlasCoord C.phi (C.Q x a b z) (ref i)) = 1 :=
        hCon.1.2.1 (ref i) _ ((hAt.2.1 (ref i) _).2 (hAt.2.2.2.2.1 _ _ hC_in))
      rw [hci1, one_mul] at h1
      rw [h1, hSkyKod_eq x hx v a b z i hIn]
    · rw [(hQ'_coord_ev x hx a b z j hIn).fderiv_eq]
      exact hSx.2.2.2.2.2.2 a b z (ref j) (hQ'_coord_eq x hx a b z j hIn).1
  have hInc' : IsSkyIncidence C'.U C'.O C'.phi C'.alpha C'.c C'.Q :=
    ⟨hAt', hCon', ⟨W_cov, hW_cov_nhds, hQ'_hol⟩, Filter.mem_of_superset hW_cov_nhds hSkyAt'⟩
  -- Step 6: Remaining clauses of IsCalibratedAffineObject Lam C'
  have hLift' : IsCalibratedAffineSkyLift C'.O C'.phi C'.c C'.Q C'.a C'.tau := by
    filter_upwards [hLift, hW_cov_nhds] with x hLx hx
    refine ⟨fun a b z i hIn => hLx.1 a b z (ref i) (hQ'_coord_eq x hx a b z i hIn).1,
      fun b z i hz h1 h2 => hLx.2.1 b z (ref i) hz (hQ'_coord_eq x hx false b z i h1).1 (hQ'_coord_eq x hx true b _ i h2).1,
      fun a z i hz h1 h2 => hLx.2.2.1 a z (ref i) hz (hQ'_coord_eq x hx a false z i h1).1 (hQ'_coord_eq x hx a true _ i h2).1,
      fun a b z i j hi hj => ?_, fun a b z i hi v w hKer hne => ?_⟩
    · dsimp only [C']; rw [(hQ'_coord_eq x hx a b z i hi).2]
      exact hLx.2.2.2.1 a b z (ref i) (ref j) (hQ'_coord_eq x hx a b z i hi).1 (hQ'_coord_eq x hx a b z j hj).1
    · rw [(hQ'_coord_ev x hx a b z i hi).fderiv_eq] at hKer
      exact hLx.2.2.2.2 a b z (ref i) (hQ'_coord_eq x hx a b z i hi).1 v w hKer hne
  have hProj' : IsCalibratedAffineProjectiveExt C' := by
    obtain ⟨W_p, hWp_nhds, hWp⟩ := hC.2.2.2.2.2.2.2.2.2.1
    refine ⟨W_p ∩ W_cov, Filter.inter_mem hWp_nhds hW_cov_nhds, ?_⟩
    intro a zc ab1 ab2 gamma z e f D Sgr hTG
    dsimp only
    intro u0 hu0 hgu0
    let D' : Set ℂ := D ∩ gamma ⁻¹' W_cov
    have hOD' : IsOpen D' := hTG.2.2.2.1.continuousOn.isOpen_inter_preimage hTG.2.2.1 hW_cov_open
    have hu0' : u0 ∈ D' := ⟨hu0, hgu0.2⟩
    have hTG_C : IsTangentSkyGraph C.O C.phi C.alpha C.Q (ref a) zc ab1 ab2 gamma z e f D' Sgr := by
      refine ⟨hTG.1, hTG.2.1, hOD', hTG.2.2.2.1.mono Set.inter_subset_left,
        hTG.2.2.2.2.1.mono Set.inter_subset_left, hTG.2.2.2.2.2.1.mono Set.inter_subset_left, ?_⟩
      intro u hu
      have hgu := hTG.2.2.2.2.2.2 u hu.1
      have hCe := hQ'_coord_eq (gamma u) hu.2 ab1 ab2 (z u) a hgu.1
      have hEq_w : (fun w' => atlasCoord C'.phi (C'.Q (gamma u) ab1 ab2 w') a) =ᶠ[𝓝 (z u)]
          (fun w' => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 w') (ref a)) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (hQ'_coord_ev (gamma u) hu.2 ab1 ab2 (z u) a hgu.1)
      refine ⟨hCe.1, by rw [← hCe.2, hgu.2.1], hgu.2.2.1, hgu.2.2.2.1, ?_, ?_⟩
      · intro k; obtain ⟨t, ht⟩ := hgu.2.2.2.2.1 k
        exact ⟨t, by rw [← hEq_w.fderiv_eq]; exact ht⟩
      · intro t; obtain ⟨c, hc⟩ := hgu.2.2.2.2.2 t
        exact ⟨c, by rw [← hEq_w.fderiv_eq]; exact hc⟩
    have hRes := hWp (ref a) zc ab1 ab2 gamma z e f D' Sgr hTG_C u0 hu0' hgu0.1
    refine ⟨hRes.1, hRes.2.1, hRes.2.2.1, ?_⟩
    intro y1 y2 hy1 hy2 hy1_ne hWronsk
    exact hRes.2.2.2 y1 y2
      ⟨hOD', hy1.2.1.mono Set.inter_subset_left, fun u hu => hy1.2.2 u hu.1⟩
      ⟨hOD', hy2.2.1.mono Set.inter_subset_left, fun u hu => hy2.2.2 u hu.1⟩
      hy1_ne hWronsk
  have h0_W_cov : (0 : MPt) ∈ W_cov := mem_of_mem_nhds hW_cov_nhds
  have hC' : IsCalibratedAffineObject Lam C' := by
    refine ⟨hInc', ?_, ?_, hTor', hLift', hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1,
      hC.2.2.2.2.2.2.2.1, ?_, hProj', ?_⟩
    · intro b z2
      obtain ⟨pi, hpi, hR⟩ := hC.2.1 b z2
      refine ⟨pi, hpi, fun ab1 z1 a hIn => ?_⟩
      obtain ⟨lam, hlam⟩ := hR ab1 z1 (ref a) (hQ'_coord_eq 0 h0_W_cov ab1 b (z1, z2) a hIn).1
      exact ⟨lam, fun v => by rw [hSkyKod_eq 0 h0_W_cov v ab1 b (z1, z2) a hIn]; exact hlam v⟩
    · intro ab1 z1
      obtain ⟨lam, hlam, hR⟩ := hC.2.2.1 ab1 z1
      refine ⟨lam, hlam, fun b z2 a hIn => ?_⟩
      obtain ⟨pi, hpi⟩ := hR b z2 (ref a) (hQ'_coord_eq 0 h0_W_cov ab1 b (z1, z2) a hIn).1
      exact ⟨pi, fun v => by rw [hSkyKod_eq 0 h0_W_cov v ab1 b (z1, z2) a hIn]; exact hpi v⟩
    · intro ab1 ab2 z a hIn v w hKer u
      have hEq := hQ'_coord_ev 0 h0_W_cov ab1 ab2 z a hIn
      rw [hEq.fderiv_eq] at hKer
      dsimp only [affineVerticalPairing]
      rw [hSkyKod_eq 0 h0_W_cov u ab1 ab2 z a hIn]
      exact hC.2.2.2.2.2.2.2.2.1 ab1 ab2 z (ref a) (hQ'_coord_eq 0 h0_W_cov ab1 ab2 z a hIn).1 v w hKer u
    · intro g hRec'
      apply hC.2.2.2.2.2.2.2.2.2.2 g
      refine ⟨hRec'.1, ?_⟩
      filter_upwards [hRec'.2, eventually_eventually_nhds.mpr hLift, hW_cov_nhds] with x hRx hLx_ev hx
      have hLx := hLx_ev.self_of_nhds
      refine ⟨hRx.1, hRx.2.1, ?_⟩
      intro ab1 ab2 z i hIn v w hKer u
      obtain ⟨a, haIn', _⟩ := (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).1
      have haIn : AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) :=
        (hQ'_coord_eq x hx ab1 ab2 z a haIn').1
      let Fa : MPt × (ℂ × ℂ) → P9Pt := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (ref a)
      let Fi : MPt × (ℂ × ℂ) → P9Pt := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
      have hDiff_a : DifferentiableAt ℂ Fa (x, z) :=
        h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ haIn
      have hDiff_i : DifferentiableAt ℂ Fi (x, z) :=
        h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn
      have hov_ai := h4c1_atlas_in_overlap hAt haIn hIn
      have hov_ia := h4c1_atlas_in_overlap hAt hIn haIn
      have hIn_a_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ haIn
      have hIn_i_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn
      have hFa_eq : Fa =ᶠ[𝓝 (x, z)] (fun y => C.phi i (ref a) (Fi y)) := by
        have hMem := hDiff_i.continuousAt.preimage_mem_nhds ((hAt.2.1 i (ref a)).1.mem_nhds hov_ia.1)
        filter_upwards [hIn_i_ev, hMem] with y hyi hym
        exact (hAt.2.2.2.2.2.2.1 (C.Q y.1 ab1 ab2 y.2).1 i (ref a) (C.Q y.1 ab1 ab2 y.2).2 hyi hym).2.symm
      have hPhi_ia_diff : DifferentiableAt ℂ (C.phi i (ref a)) (Fi (x, z)) :=
        (hAt.2.2.2.1 i (ref a)).differentiableAt ((hAt.2.1 i (ref a)).1.mem_nhds hov_ia.1)
      have hKer_a : fderiv ℂ Fa (x, z) (v, w) = 0 := by
        have hfc : fderiv ℂ (fun y => C.phi i (ref a) (Fi y)) (x, z) =
            (fderiv ℂ (C.phi i (ref a)) (Fi (x, z))).comp (fderiv ℂ Fi (x, z)) :=
          fderiv_comp (x, z) hPhi_ia_diff hDiff_i
        rw [hFa_eq.fderiv_eq, hfc, ContinuousLinearMap.comp_apply, hKer, map_zero]
      have hKer_a' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) (x, z) (v, w) = 0 := by
        rw [(hQ'_coord_ev x hx ab1 ab2 z a haIn').fderiv_eq]; exact hKer_a
      have hRec_a := hRx.2.2 ab1 ab2 z a haIn' v w hKer_a' u
      -- Compare skyKod in charts (ref a) and i
      have hFi_x_eq : (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) i) =ᶠ[𝓝 x]
          (fun x' => C.phi (ref a) i (atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a))) := by
        have hMem := (hDiff_a.continuousAt.preimage_mem_nhds ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1))
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hIn_a_ev,
          (continuous_id.prodMk continuous_const).continuousAt.eventually hMem] with x' hx1 hx2
        exact (hAt.2.2.2.2.2.2.1 (C.Q x' ab1 ab2 z).1 (ref a) i (C.Q x' ab1 ab2 z).2 hx1 hx2).2.symm
      have hDiff_ax : DifferentiableAt ℂ (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a)) x := by
        change DifferentiableAt ℂ (Fa ∘ fun x' => (x', z)) x
        exact hDiff_a.comp x (differentiableAt_id.prodMk (differentiableAt_const z))
      have hPhi_ai_diff : DifferentiableAt ℂ (C.phi (ref a) i) (Fa (x, z)) :=
        (hAt.2.2.2.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)
      have hSky_rel : skyKod C.phi C.alpha C.Q x u ab1 ab2 z i =
          C.c (ref a) i (Fa (x, z)) * skyKod C.phi C.alpha C.Q x u ab1 ab2 z (ref a) := by
        dsimp only [skyKod]
        have hfc : fderiv ℂ (fun x' => C.phi (ref a) i (atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a))) x =
            (fderiv ℂ (C.phi (ref a) i) (Fa (x, z))).comp
              (fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a)) x) :=
          fderiv_comp x hPhi_ai_diff hDiff_ax
        rw [hFi_x_eq.fderiv_eq, hfc, ContinuousLinearMap.comp_apply,
          ← hov_ai.2, hCon.2.2.2.2 (ref a) i (Fa (x, z)) hov_ai.1]
      -- Compare fderiv of tau along (v, w) ∈ ker dFa
      have hc_ne : C.c (ref a) i (Fa (x, z)) ≠ 0 := by
        intro h0
        have h1 := hCon.1.2.2 (ref a) i (ref a) (Fa (x, z)) hov_ai.1 (by rw [hov_ai.2]; exact hov_ia.1)
        rw [h0, mul_zero, hCon.1.2.1 (ref a) (Fa (x, z)) ((hAt.2.1 (ref a) i).2 hov_ai.1)] at h1
        exact one_ne_zero h1.symm
      have hLift_ev : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) =ᶠ[𝓝 (x, z)]
          (fun y : MPt × (ℂ × ℂ) =>
            (C.c (ref a) i (Fa y))⁻¹ * C.tau y.1 ab1 ab2 y.2 (ref a) + C.a (ref a) i (Fa y)) := by
        have hLx_prod := (continuous_fst.continuousAt (x := (x, z))).eventually hLx_ev
        filter_upwards [hLx_prod, hIn_a_ev, hIn_i_ev] with y hyL hya hyi
        exact hyL.2.2.2.1 ab1 ab2 y.2 (ref a) i hya hyi
      have hc_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) (x, z) :=
        (((hCon.1.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).comp
          (x, z) hDiff_a).inv hc_ne
      have ha_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.a (ref a) i (Fa y)) (x, z) :=
        ((hTor.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).comp
          (x, z) hDiff_a
      have htau_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) :=
        hLx.1 ab1 ab2 z (ref a) haIn
      have hdc_zero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) (x, z) (v, w) = 0 := by
        have h1 : DifferentiableAt ℂ (fun y : P9Pt => (C.c (ref a) i y)⁻¹) (Fa (x, z)) :=
          ((hCon.1.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).inv hc_ne
        have h2 := fderiv_comp (x, z) h1 hDiff_a
        change fderiv ℂ ((fun y : P9Pt => (C.c (ref a) i y)⁻¹) ∘ Fa) (x, z) (v, w) = 0
        rw [h2, ContinuousLinearMap.comp_apply, hKer_a, map_zero]
      have hda_zero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.a (ref a) i (Fa y)) (x, z) (v, w) = 0 := by
        have h1 : DifferentiableAt ℂ (C.a (ref a) i) (Fa (x, z)) :=
          (hTor.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)
        have h2 := fderiv_comp (x, z) h1 hDiff_a
        change fderiv ℂ (C.a (ref a) i ∘ Fa) (x, z) (v, w) = 0
        rw [h2, ContinuousLinearMap.comp_apply, hKer_a, map_zero]
      have hTau_rel : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) =
          (C.c (ref a) i (Fa (x, z)))⁻¹ *
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) (v, w) := by
        have hfd := ((hc_diff.hasFDerivAt.mul htau_diff.hasFDerivAt).add ha_diff.hasFDerivAt).fderiv
        rw [hLift_ev.fderiv_eq]
        change (fderiv ℂ (((fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) *
            fun y => C.tau y.1 ab1 ab2 y.2 (ref a)) + fun y => C.a (ref a) i (Fa y)) (x, z)) (v, w) = _
        rw [hfd]
        simp only [add_apply, smul_apply, smul_eq_mul, hdc_zero, hda_zero]
        ring
      rw [hRec_a]
      dsimp only [affineVerticalPairing]
      rw [hTau_rel, hSky_rel, hSkyKod_eq x hx u ab1 ab2 z a haIn']
      have hMul : (C.c (ref a) i (Fa (x, z)))⁻¹ *
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) (v, w) *
          (C.c (ref a) i (Fa (x, z)) * skyKod C.phi C.alpha C.Q x u ab1 ab2 z (ref a)) =
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) (v, w) *
          skyKod C.phi C.alpha C.Q x u ab1 ab2 z (ref a) := by
        field_simp [hc_ne]
      exact hMul.symm
  -- Step 7: Build mutually inverse CalibratedAffineHoms h_to : C → C' and h_from : C' → C
  let Vsrc_to : ι → Set P9Pt := fun i =>
    {y ∈ C.U i | ∃ a : κ, y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a}
  let f_to : ι × P9Pt → κ × P9Pt := fun p =>
    if h : ∃ a : κ, p.2 ∈ C.O p.1 (ref a) ∧ C.phi p.1 (ref a) p.2 ∈ U' a then
      (h.choose, C.phi p.1 (ref h.choose) p.2)
    else (a_def, 0)
  let h_to : CalibratedAffineHom ι κ :=
    { base := id
      Vsrc := Vsrc_to
      Vtgt := U'
      f := f_to
      fInv := fun p => (ref p.1, p.2)
      unit := fun i a y => C.c i (ref a) y
      shift := fun i a y => C.a i (ref a) y }
  let h_from : CalibratedAffineHom κ ι :=
    { base := id
      Vsrc := U'
      Vtgt := Vsrc_to
      f := fun p => (ref p.1, p.2)
      fInv := f_to
      unit := fun a i y => C.c (ref a) i y
      shift := fun a i y => C.a (ref a) i y }
  have hOVsrc : ∀ i, IsOpen (Vsrc_to i) := by
    intro i
    have heq : Vsrc_to i = ⋃ a : κ, {y ∈ C.O i (ref a) | C.phi i (ref a) y ∈ U' a} := by
      ext y; simp only [Vsrc_to, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨_, a, ha1, ha2⟩ => ⟨a, ha1, ha2⟩, fun ⟨a, ha1, ha2⟩ => ⟨(hAt.2.1 i (ref a)).2 ha1, a, ha1, ha2⟩⟩
    rw [heq]
    exact isOpen_iUnion fun a =>
      (hAt.2.2.2.1 i (ref a)).continuousOn.isOpen_inter_preimage (hAt.2.1 i (ref a)).1 (hOU' a)
  have hNbhd_C : IsAtlasNbhd C.U C.O C.phi Vsrc_to {p | ∃ ab1 ab2 z, p = C.Q 0 ab1 ab2 z} := by
    refine ⟨fun i => ⟨hOVsrc i, fun _ hy => hy.1⟩, ?_⟩
    rintro p ⟨ab1, ab2, z, rfl⟩
    obtain ⟨a, haIn, haMem⟩ := hCov0 ab1 ab2 z
    refine ⟨(ref a, atlasCoord C.phi (C.Q 0 ab1 ab2 z) (ref a)), ⟨haIn, rfl⟩,
      hSubU' a haMem, a, by rw [(hAt.2.2.1 (ref a)).1]; exact hSubU' a haMem,
      by rw [(hAt.2.2.1 (ref a)).2 _ (hSubU' a haMem)]; exact haMem⟩
  have hNbhd_C' : IsAtlasNbhd C'.U C'.O C'.phi U' {q | ∃ ab1 ab2 z, q = C'.Q 0 ab1 ab2 z} := by
    refine ⟨fun a => ⟨hOU' a, Subset.rfl⟩, ?_⟩
    rintro q ⟨ab1, ab2, z, rfl⟩
    obtain ⟨a, haIn, _⟩ := (hQ'_pt 0 ab1 ab2 z (hW_cov 0 h0_W_cov ab1 ab2 z)).1
    exact ⟨(a, atlasCoord C'.phi (C'.Q 0 ab1 ab2 z) a), ⟨haIn, rfl⟩,
      (hAt'.2.1 a (C'.Q 0 ab1 ab2 z).1).2 (hAt'.2.2.2.2.1 _ _ haIn)⟩
  have hf_to_char : ∀ (i : ι) (y : P9Pt), y ∈ Vsrc_to i →
      (∀ a : κ, AtlasInChart C'.O (f_to (i, y)) a ↔
        y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a) ∧
      (∀ a : κ, AtlasInChart C'.O (f_to (i, y)) a →
        atlasCoord C'.phi (f_to (i, y)) a = C.phi i (ref a) y) ∧
      AtlasSame C.O C.phi (i, y) (ref (f_to (i, y)).1, (f_to (i, y)).2) ∧
      (f_to (i, y)).2 ∈ U' (f_to (i, y)).1 := by
    intro i y hy
    have hEx : ∃ a : κ, y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a := hy.2
    let a0 : κ := hEx.choose
    have ha0 := hEx.choose_spec
    have hfeq : f_to (i, y) = (a0, C.phi i (ref a0) y) := by simp only [f_to, dite_eq_left hEx]; rfl
    have hIff : ∀ a : κ, AtlasInChart C'.O (f_to (i, y)) a ↔
        y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a := by
      intro a; rw [hfeq]
      constructor
      · intro hIn
        have hc := hAt.2.2.2.2.2.2.1 i (ref a0) (ref a) y ha0.1 hIn.1
        exact ⟨hc.1, by rw [← hc.2]; exact hIn.2.2⟩
      · rintro ⟨h1, h2⟩
        have hov := h4c1_atlas_in_overlap hAt (p := (i, y)) ha0.1 h1
        dsimp only [atlasCoord] at hov
        exact ⟨hov.1, ha0.2, by rw [hov.2]; exact h2⟩
    refine ⟨hIff, fun a hIn => ?_, by rw [hfeq]; exact ⟨ha0.1, rfl⟩, by rw [hfeq]; exact ha0.2⟩
    have h1 := ((hIff a).mp hIn).1
    rw [hfeq]; dsimp only [atlasCoord, C']
    exact (h4c1_atlas_in_overlap hAt (p := (i, y)) ha0.1 h1).2
  have hMap_to : IsAtlasMapOn C.O C.phi C'.O C'.phi Vsrc_to f_to := by
    refine ⟨fun p q hp hq hS => ?_, fun p hp => ?_⟩
    · have hpC := hf_to_char p.1 p.2 hp
      have hqC := hf_to_char q.1 q.2 hq
      have hS1 := h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hpC.2.2.1)
        (h4c1_atlas_same_trans hAt hS hqC.2.2.1)
      exact ⟨⟨hS1.1, hpC.2.2.2, by rw [hS1.2]; exact hqC.2.2.2⟩, hS1.2⟩
    · obtain ⟨a, ha1, ha2⟩ := hp.2
      refine ⟨a, ?_, ?_⟩
      · have hO_ia : IsOpen {y ∈ C.O p.1 (ref a) | C.phi p.1 (ref a) y ∈ U' a} :=
          (hAt.2.2.2.1 p.1 (ref a)).continuousOn.isOpen_inter_preimage (hAt.2.1 p.1 (ref a)).1 (hOU' a)
        filter_upwards [hO_ia.mem_nhds ⟨ha1, ha2⟩] with y hy
        have hyV : y ∈ Vsrc_to p.1 := ⟨(hAt.2.1 p.1 (ref a)).2 hy.1, a, hy⟩
        exact ((hf_to_char p.1 y hyV).1 a).mpr hy
      · have hO_ia : IsOpen {y ∈ C.O p.1 (ref a) | C.phi p.1 (ref a) y ∈ U' a} :=
          (hAt.2.2.2.1 p.1 (ref a)).continuousOn.isOpen_inter_preimage (hAt.2.1 p.1 (ref a)).1 (hOU' a)
        have hDiff : DifferentiableAt ℂ (C.phi p.1 (ref a)) p.2 :=
          (hAt.2.2.2.1 p.1 (ref a)).differentiableAt ((hAt.2.1 p.1 (ref a)).1.mem_nhds ha1)
        refine hDiff.congr_of_eventuallyEq ?_
        filter_upwards [hO_ia.mem_nhds ⟨ha1, ha2⟩] with y hy
        have hyV : y ∈ Vsrc_to p.1 := ⟨(hAt.2.1 p.1 (ref a)).2 hy.1, a, hy⟩
        exact (hf_to_char p.1 y hyV).2.1 a (((hf_to_char p.1 y hyV).1 a).mpr hy)
  have hMap_from : IsAtlasMapOn C'.O C'.phi C.O C.phi U' (fun p => (ref p.1, p.2)) := by
    refine ⟨fun p q _ _ hS => ⟨hS.1.1, hS.2⟩, fun p hp => ⟨ref p.1, ?_, ?_⟩⟩
    · filter_upwards [(hOU' p.1).mem_nhds hp] with y hy
      change y ∈ C.O (ref p.1) (ref p.1); rw [(hAt.2.2.1 (ref p.1)).1]; exact hSubU' p.1 hy
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(hOU' p.1).mem_nhds hp] with y hy
      exact (hAt.2.2.1 (ref p.1)).2 y (hSubU' p.1 hy)
  have hMapsTo_to_iff : ∀ (p : ι × P9Pt) (q : κ × P9Pt),
      AtlasMapsTo C.O C.phi C'.O C'.phi Vsrc_to f_to p q ↔
        ∃ a y, y ∈ U' a ∧ AtlasSame C.O C.phi p (ref a, y) ∧ AtlasSame C'.O C'.phi (a, y) q := by
    intro p q; constructor
    · rintro ⟨p0, hSp, hp0V, hSq⟩
      have hC0 := hf_to_char p0.1 p0.2 hp0V
      exact ⟨(f_to p0).1, (f_to p0).2, hC0.2.2.2,
        h4c1_atlas_same_trans hAt hSp hC0.2.2.1, hSq⟩
    · rintro ⟨a, y, hyU, hSp, hSq⟩
      have hyV : y ∈ Vsrc_to (ref a) :=
        ⟨hSubU' a hyU, a, by rw [(hAt.2.2.1 (ref a)).1]; exact hSubU' a hyU,
          by rw [(hAt.2.2.1 (ref a)).2 _ (hSubU' a hyU)]; exact hyU⟩
      have hC0 := hf_to_char (ref a) y hyV
      have hSame_f : AtlasSame C'.O C'.phi (f_to (ref a, y)) (a, y) := by
        have hIn : AtlasInChart C'.O (f_to (ref a, y)) a :=
          (hC0.1 a).mpr ⟨by rw [(hAt.2.2.1 (ref a)).1]; exact hSubU' a hyU,
            by rw [(hAt.2.2.1 (ref a)).2 _ (hSubU' a hyU)]; exact hyU⟩
        exact ⟨hIn, by change atlasCoord C'.phi (f_to (ref a, y)) a = y; rw [hC0.2.1 a hIn, (hAt.2.2.1 (ref a)).2 _ (hSubU' a hyU)]⟩
      exact ⟨(ref a, y), hSp, hyV, h4c1_atlas_same_trans hAt' hSame_f hSq⟩
  have hMapsTo_from_iff : ∀ (q : κ × P9Pt) (p : ι × P9Pt),
      AtlasMapsTo C'.O C'.phi C.O C.phi U' (fun r => (ref r.1, r.2)) q p ↔
        ∃ a y, y ∈ U' a ∧ AtlasSame C.O C.phi p (ref a, y) ∧ AtlasSame C'.O C'.phi (a, y) q := by
    intro q p; constructor
    · rintro ⟨q0, hSq, hq0U, hSp⟩
      exact ⟨q0.1, q0.2, hq0U, h4c1_atlas_same_symm hAt hSp, h4c1_atlas_same_symm hAt' hSq⟩
    · rintro ⟨a, y, hyU, hSp, hSq⟩
      exact ⟨(a, y), h4c1_atlas_same_symm hAt' hSq, hyU, h4c1_atlas_same_symm hAt hSp⟩
  have hCmp_to : IsCalibratedAffineComparison C C' h_to := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd_C, hNbhd_C', hMap_to, hMap_from,
      fun p q h => (hMapsTo_from_iff q p).mpr ((hMapsTo_to_iff p q).mp h),
      fun p q h => (hMapsTo_to_iff p q).mpr ((hMapsTo_from_iff q p).mp h),
      fun i a => ⟨(hCon.1.1 i (ref a)).mono fun y hy => ((hf_to_char i y hy.1).1 a).mp hy.2 |>.1,
        (hTor.1 i (ref a)).mono fun y hy => ((hf_to_char i y hy.1).1 a).mp hy.2 |>.1⟩,
      fun i y a hy hIn => ?_, fun i i2 a a2 y y2 hy hy2 hS hIn1 hIn2 => ?_, ?_⟩
    · have hya := ((hf_to_char i y hy).1 a).mp hIn
      have hc_ne : C.c i (ref a) y ≠ 0 := by
        intro h0
        have h1 := hCon.1.2.2 i (ref a) i y hya.1 (hAt.2.2.2.2.1 _ _ hya.1)
        rw [h0, mul_zero, hCon.1.2.1 i y hy.1] at h1; exact one_ne_zero h1.symm
      refine ⟨hc_ne, fun w => ?_⟩
      have hO_ia : IsOpen {y' ∈ C.O i (ref a) | C.phi i (ref a) y' ∈ U' a} :=
        (hAt.2.2.2.1 i (ref a)).continuousOn.isOpen_inter_preimage (hAt.2.1 i (ref a)).1 (hOU' a)
      have hEq : (fun y' => atlasCoord C'.phi (f_to (i, y')) a) =ᶠ[𝓝 y] C.phi i (ref a) := by
        filter_upwards [hO_ia.mem_nhds hya] with y' hy'
        have hy'V : y' ∈ Vsrc_to i := ⟨(hAt.2.1 i (ref a)).2 hy'.1, a, hy'⟩
        exact (hf_to_char i y' hy'V).2.1 a (((hf_to_char i y' hy'V).1 a).mpr hy')
      dsimp only [h_to, C']
      rw [(hf_to_char i y hy).2.1 a hIn, hEq.fderiv_eq]
      exact hCon.2.2.2.2 i (ref a) y hya.1 w
    · have hya1 := ((hf_to_char i y hy).1 a).mp hIn1
      have hya2 := ((hf_to_char i2 y2 hy2).1 a2).mp hIn2
      have hCoord1 : atlasCoord C'.phi (f_to (i, y)) a = C.phi i (ref a) y :=
        (hf_to_char i y hy).2.1 a hIn1
      have hC12 : C.phi i i2 y = y2 := hS.2
      have hCoc_c1 := hCon.1.2.2 i i2 (ref a2) y hS.1 (by rw [hC12]; exact hya2.1)
      have hO_aa2 : C.phi i (ref a) y ∈ C.O (ref a) (ref a2) := by
        have h1 := hAt.2.2.2.2.1 i (ref a) hya1.1
        have h2 := hAt.2.2.2.2.2.1 i (ref a) y hya1.1
        have h3 : y ∈ C.O i (ref a2) := (hAt.2.2.2.2.2.2.1 i i2 (ref a2) y hS.1 (by rw [hC12]; exact hya2.1)).1
        exact (hAt.2.2.2.2.2.2.1 (ref a) i (ref a2) _ h1 (by rw [h2]; exact h3)).1
      have hCoc_c2 := hCon.1.2.2 i (ref a) (ref a2) y hya1.1 hO_aa2
      have hCoc_a1 := hTor.2.2 i i2 (ref a2) y hS.1 (by rw [hC12]; exact hya2.1)
      have hCoc_a2 := hTor.2.2 i (ref a) (ref a2) y hya1.1 hO_aa2
      dsimp only [h_to, C']; rw [hCoord1]; rw [hC12] at hCoc_c1 hCoc_a1
      exact ⟨by rw [hCoc_c1, ← hCoc_c2], by rw [add_comm] at hCoc_a1 hCoc_a2; rw [← hCoc_a1, hCoc_a2]⟩
    · filter_upwards [hW_cov_nhds, hLift] with x hx hLx
      refine ⟨fun a z1 => (a, z1), fun b z2 => (b, z2), fun ab1 ab2 z => ?_⟩
      obtain ⟨a0, ha0In, ha0S⟩ := (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).1
      have ha0U : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0 ∈ U' a0 :=
        (hAt'.2.1 a0 (C'.Q x ab1 ab2 z).1).2 (hAt'.2.2.2.2.1 _ _ ha0In)
      refine ⟨(hMapsTo_to_iff _ _).mpr ⟨a0, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0, ha0U,
        h4c1_atlas_same_symm hAt ha0S, h4c1_atlas_same_symm hAt' ⟨ha0In, rfl⟩⟩, ?_⟩
      intro i a hi; dsimp only; intro _ _ haIn
      exact hLx.2.2.2.1 ab1 ab2 z i (ref a) hi (hQ'_coord_eq x hx ab1 ab2 z a haIn).1
  have hCmp_from : IsCalibratedAffineComparison C' C h_from := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd_C', hNbhd_C, hMap_from, hMap_to,
      fun q p h => (hMapsTo_to_iff p q).mpr ((hMapsTo_from_iff q p).mp h),
      fun q p h => (hMapsTo_from_iff q p).mpr ((hMapsTo_to_iff p q).mp h),
      fun a i => ⟨(hCon.1.1 (ref a) i).mono fun _ hy => hy.2,
        (hTor.1 (ref a) i).mono fun _ hy => hy.2⟩,
      fun a y i hy hIn => ?_, fun a a2 i i2 y y2 hy hy2 hS hIn1 hIn2 => ?_, ?_⟩
    · have hc_ne : C.c (ref a) i y ≠ 0 := by
        intro h0
        have h1 := hCon.1.2.2 (ref a) i (ref a) y hIn (hAt.2.2.2.2.1 _ _ hIn)
        rw [h0, mul_zero, hCon.1.2.1 (ref a) y (hSubU' a hy)] at h1; exact one_ne_zero h1.symm
      refine ⟨hc_ne, fun w => ?_⟩
      dsimp only [h_from, atlasCoord, C']
      exact hCon.2.2.2.2 (ref a) i y hIn w
    · have hS_C : AtlasSame C.O C.phi (ref a, y) (ref a2, y2) := ⟨hS.1.1, hS.2⟩
      have hCoc_c1 := hCon.1.2.2 (ref a) (ref a2) i2 y hS_C.1 (by rw [hS_C.2]; exact hIn2)
      have hO_ii2 : C.phi (ref a) i y ∈ C.O i i2 := by
        have h1 := hAt.2.2.2.2.1 (ref a) i hIn1
        have h2 := hAt.2.2.2.2.2.1 (ref a) i y hIn1
        have h3 : y ∈ C.O (ref a) i2 := (hAt.2.2.2.2.2.2.1 (ref a) (ref a2) i2 y hS_C.1 (by rw [hS_C.2]; exact hIn2)).1
        exact (hAt.2.2.2.2.2.2.1 i (ref a) i2 _ h1 (by rw [h2]; exact h3)).1
      have hCoc_c2 := hCon.1.2.2 (ref a) i i2 y hIn1 hO_ii2
      have hCoc_a1 := hTor.2.2 (ref a) (ref a2) i2 y hS_C.1 (by rw [hS_C.2]; exact hIn2)
      have hCoc_a2 := hTor.2.2 (ref a) i i2 y hIn1 hO_ii2
      dsimp only [h_from, atlasCoord, C']; rw [hS_C.2] at hCoc_c1 hCoc_a1
      exact ⟨by rw [hCoc_c1, ← hCoc_c2], by rw [add_comm] at hCoc_a1 hCoc_a2; rw [← hCoc_a1, hCoc_a2]⟩
    · filter_upwards [hW_cov_nhds, hLift] with x hx hLx
      refine ⟨fun a z1 => (a, z1), fun b z2 => (b, z2), fun ab1 ab2 z => ?_⟩
      obtain ⟨a0, ha0In, ha0S⟩ := (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).1
      have ha0U : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0 ∈ U' a0 :=
        (hAt'.2.1 a0 (C'.Q x ab1 ab2 z).1).2 (hAt'.2.2.2.2.1 _ _ ha0In)
      refine ⟨(hMapsTo_from_iff _ _).mpr ⟨a0, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0, ha0U,
        h4c1_atlas_same_symm hAt ha0S, h4c1_atlas_same_symm hAt' ⟨ha0In, rfl⟩⟩, ?_⟩
      intro a i haIn; dsimp only; intro _ _ hiIn
      dsimp only [h_from, C']; rw [(hQ'_coord_eq x hx ab1 ab2 z a haIn).2]
      exact hLx.2.2.2.1 ab1 ab2 z (ref a) i (hQ'_coord_eq x hx ab1 ab2 z a haIn).1 hiIn
  -- Step 8: Germ equivalence of h_from ∘ h_to and h_to ∘ h_from with idCalibratedAffineHom
  have hGerm_C : CalibratedAffineComparisonGermEq C C
      (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C) := by
    refine ⟨Filter.EventuallyEq.rfl, Vsrc_to, hNbhd_C, fun p ⟨p0, hSp, hp0V⟩ => ?_,
      fun p q ⟨p0, hSp, hp0V⟩ => ?_, fun i i2 j y y2 hy1 hy2 _ hS hIn1 hIn2 => ?_⟩
    · have hC0 := hf_to_char p0.1 p0.2 hp0V
      have hInV : p0.2 ∈ (h4CompAffHom C' h_to h_from).Vsrc p0.1 :=
        ⟨hp0V, (f_to p0).1, by rw [AtlasInChart, (hAt'.2.2.1 _).1]; exact hC0.2.2.2,
          by dsimp only [atlasCoord]; rw [(hAt'.2.2.1 _).2 _ hC0.2.2.2]; exact hC0.2.2.2⟩
      exact ⟨⟨p0, hSp, hInV⟩, ⟨p0, hSp, hp0V.1⟩⟩
    · constructor
      · rintro ⟨r0, hSr, hr0V, hSq⟩
        have hEx : ∃ a : κ, AtlasInChart C'.O (f_to r0) a ∧
            atlasCoord C'.phi (f_to r0) a ∈ U' a := hr0V.2
        have hfeq : (h4CompAffHom C' h_to h_from).f r0 =
            (ref hEx.choose, atlasCoord C'.phi (f_to r0) hEx.choose) := by
          dsimp only [h4CompAffHom, h_to, h_from]; rw [dite_eq_left hEx]
        rw [hfeq] at hSq
        have hC0 := hf_to_char r0.1 r0.2 hr0V.1
        have hCoord := hC0.2.1 hEx.choose hEx.choose_spec.1
        have hIn_r := ((hC0.1 hEx.choose).mp hEx.choose_spec.1).1
        rw [hCoord] at hSq
        have hSame_r : AtlasSame C.O C.phi r0 (ref hEx.choose, C.phi r0.1 (ref hEx.choose) r0.2) :=
          ⟨hIn_r, rfl⟩
        exact ⟨p0, hSp, hp0V.1, h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hSp)
          (h4c1_atlas_same_trans hAt hSr (h4c1_atlas_same_trans hAt hSame_r hSq))⟩
      · rintro ⟨r0, hSr, _, hSq⟩
        have hC0 := hf_to_char p0.1 p0.2 hp0V
        have hEx : ∃ a : κ, AtlasInChart C'.O (f_to p0) a ∧
            atlasCoord C'.phi (f_to p0) a ∈ U' a :=
          ⟨(f_to p0).1, by rw [AtlasInChart, (hAt'.2.2.1 _).1]; exact hC0.2.2.2,
            by dsimp only [atlasCoord]; rw [(hAt'.2.2.1 _).2 _ hC0.2.2.2]; exact hC0.2.2.2⟩
        have hfeq : (h4CompAffHom C' h_to h_from).f p0 =
            (ref hEx.choose, atlasCoord C'.phi (f_to p0) hEx.choose) := by
          dsimp only [h4CompAffHom, h_to, h_from]; rw [dite_eq_left hEx]
        have hCoord := hC0.2.1 hEx.choose hEx.choose_spec.1
        have hIn_p := ((hC0.1 hEx.choose).mp hEx.choose_spec.1).1
        have hSame_fp : AtlasSame C.O C.phi ((h4CompAffHom C' h_to h_from).f p0) p0 := by
          rw [hfeq, hCoord]; exact h4c1_atlas_same_symm hAt ⟨hIn_p, rfl⟩
        exact ⟨p0, hSp, ⟨hp0V, hEx⟩, h4c1_atlas_same_trans hAt hSame_fp
          (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hSp) (h4c1_atlas_same_trans hAt hSr hSq))⟩
    · have hEx : ∃ a : κ, AtlasInChart C'.O (f_to (i, y)) a ∧
          atlasCoord C'.phi (f_to (i, y)) a ∈ U' a := hy1.2
      let a := hEx.choose
      have ha := hEx.choose_spec
      have hC0 := hf_to_char i y hy1.1
      have hCoord : atlasCoord C'.phi (f_to (i, y)) a = C.phi i (ref a) y := hC0.2.1 a ha.1
      have hya : y ∈ C.O i (ref a) := ((hC0.1 a).mp ha.1).1
      have hIn1' : C.phi i (ref a) y ∈ C.O (ref a) j := by
        have hfeq : (h4CompAffHom C' h_to h_from).f (i, y) = (ref a, C.phi i (ref a) y) := by
          dsimp only [h4CompAffHom, h_to, h_from]; rw [dite_eq_left hEx, hCoord]
        rw [hfeq] at hIn1; exact hIn1
      have hCoc_c1 := hCon.1.2.2 i i2 j y hS.1 (by rw [hS.2]; exact hIn2)
      have hCoc_c2 := hCon.1.2.2 i (ref a) j y hya hIn1'
      have hCoc_a1 := hTor.2.2 i i2 j y hS.1 (by rw [hS.2]; exact hIn2)
      have hCoc_a2 := hTor.2.2 i (ref a) j y hya hIn1'
      dsimp only [h4CompAffHom, idCalibratedAffineHom, h_to, h_from]
      simp only [dite_eq_left hEx]; rw [hCoord]; rw [hS.2] at hCoc_c1 hCoc_a1
      exact ⟨by rw [hCoc_c1, ← hCoc_c2], by rw [add_comm] at hCoc_a1 hCoc_a2; rw [← hCoc_a1, hCoc_a2]⟩
  have hGerm_C' : CalibratedAffineComparisonGermEq C' C'
      (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C') := by
    refine ⟨Filter.EventuallyEq.rfl, U', hNbhd_C', fun p ⟨p0, hSp, hp0U⟩ => ?_,
      fun p q ⟨p0, hSp, hp0U⟩ => ?_, fun a a2 b y y2 hy1 hy2 _ hS hIn1 hIn2 => ?_⟩
    · have hp0V : p0.2 ∈ Vsrc_to (ref p0.1) :=
        ⟨hSubU' p0.1 hp0U, p0.1, by rw [(hAt.2.2.1 (ref p0.1)).1]; exact hSubU' p0.1 hp0U,
          by rw [(hAt.2.2.1 (ref p0.1)).2 _ (hSubU' p0.1 hp0U)]; exact hp0U⟩
      have hEx : ∃ i : ι, AtlasInChart C.O (ref p0.1, p0.2) i ∧
          atlasCoord C.phi (ref p0.1, p0.2) i ∈ Vsrc_to i :=
        ⟨ref p0.1, by rw [AtlasInChart, (hAt.2.2.1 _).1]; exact hSubU' p0.1 hp0U,
          by dsimp only [atlasCoord]; rw [(hAt.2.2.1 _).2 _ (hSubU' p0.1 hp0U)]; exact hp0V⟩
      exact ⟨⟨p0, hSp, hp0U, hEx⟩, ⟨p0, hSp, hp0U⟩⟩
    · constructor
      · rintro ⟨r0, hSr, hr0V, hSq⟩
        have hEx := hr0V.2
        have hfeq : (h4CompAffHom C h_from h_to).f r0 =
            f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose) := by
          dsimp only [h4CompAffHom, h_from, h_to]; rw [dite_eq_left hEx]
        rw [hfeq] at hSq
        have hC0 := hf_to_char hEx.choose (atlasCoord C.phi (ref r0.1, r0.2) hEx.choose) hEx.choose_spec.2
        have hSame_C : AtlasSame C.O C.phi (ref r0.1, r0.2)
            (ref (f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)).1,
              (f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)).2) :=
          h4c1_atlas_same_trans hAt (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame C.O C.phi (ref r0.1, r0.2) (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)) hC0.2.2.1
        have hSame_r : AtlasSame C'.O C'.phi r0
            (f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)) :=
          ⟨⟨hSame_C.1, hr0V.1, by rw [hSame_C.2]; exact hC0.2.2.2⟩, hSame_C.2⟩
        exact ⟨p0, hSp, hp0U, h4c1_atlas_same_trans hAt' (h4c1_atlas_same_symm hAt' hSp)
          (h4c1_atlas_same_trans hAt' hSr (h4c1_atlas_same_trans hAt' hSame_r hSq))⟩
      · rintro ⟨r0, hSr, _, hSq⟩
        have hp0V : p0.2 ∈ Vsrc_to (ref p0.1) :=
          ⟨hSubU' p0.1 hp0U, p0.1, by rw [(hAt.2.2.1 (ref p0.1)).1]; exact hSubU' p0.1 hp0U,
            by rw [(hAt.2.2.1 (ref p0.1)).2 _ (hSubU' p0.1 hp0U)]; exact hp0U⟩
        have hEx : ∃ i : ι, AtlasInChart C.O (ref p0.1, p0.2) i ∧
            atlasCoord C.phi (ref p0.1, p0.2) i ∈ Vsrc_to i :=
          ⟨ref p0.1, by rw [AtlasInChart, (hAt.2.2.1 _).1]; exact hSubU' p0.1 hp0U,
            by dsimp only [atlasCoord]; rw [(hAt.2.2.1 _).2 _ (hSubU' p0.1 hp0U)]; exact hp0V⟩
        have hfeq : (h4CompAffHom C h_from h_to).f p0 =
            f_to (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose) := by
          dsimp only [h4CompAffHom, h_from, h_to]; rw [dite_eq_left hEx]
        have hC0 := hf_to_char hEx.choose (atlasCoord C.phi (ref p0.1, p0.2) hEx.choose) hEx.choose_spec.2
        have hSame_C : AtlasSame C.O C.phi (ref p0.1, p0.2)
            (ref (f_to (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose)).1,
              (f_to (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose)).2) :=
          h4c1_atlas_same_trans hAt (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame C.O C.phi (ref p0.1, p0.2) (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose)) hC0.2.2.1
        have hSame_fp : AtlasSame C'.O C'.phi ((h4CompAffHom C h_from h_to).f p0) p0 := by
          rw [hfeq]; exact h4c1_atlas_same_symm hAt' ⟨⟨hSame_C.1, hp0U, by rw [hSame_C.2]; exact hC0.2.2.2⟩, hSame_C.2⟩
        exact ⟨p0, hSp, ⟨hp0U, hEx⟩, h4c1_atlas_same_trans hAt' hSame_fp
          (h4c1_atlas_same_trans hAt' (h4c1_atlas_same_symm hAt' hSp) (h4c1_atlas_same_trans hAt' hSr hSq))⟩
    · have hEx : ∃ j : ι, AtlasInChart C.O (ref a, y) j ∧ atlasCoord C.phi (ref a, y) j ∈ Vsrc_to j := hy1.2
      let i := hEx.choose
      have hi := hEx.choose_spec
      have hC0 := hf_to_char i (atlasCoord C.phi (ref a, y) i) hi.2
      have hIn1' : atlasCoord C.phi (ref a, y) i ∈ C.O i (ref b) := by
        have hfeq : (h4CompAffHom C h_from h_to).f (a, y) = f_to (i, atlasCoord C.phi (ref a, y) i) := by
          dsimp only [h4CompAffHom, h_from, h_to]; rw [dite_eq_left hEx]
        rw [hfeq] at hIn1; exact ((hC0.1 b).mp hIn1).1
      have hCoc_c1 := hCon.1.2.2 (ref a) (ref a2) (ref b) y hS.1.1 (by rw [hS.2]; exact hIn2.1)
      have hCoc_c2 := hCon.1.2.2 (ref a) i (ref b) y hi.1 hIn1'
      have hCoc_a1 := hTor.2.2 (ref a) (ref a2) (ref b) y hS.1.1 (by rw [hS.2]; exact hIn2.1)
      have hCoc_a2 := hTor.2.2 (ref a) i (ref b) y hi.1 hIn1'
      dsimp only [h4CompAffHom, idCalibratedAffineHom, h_from, h_to, C']
      simp only [dite_eq_left hEx]; rw [hS.2] at hCoc_c1 hCoc_a1
      exact ⟨by rw [hCoc_c1, ← hCoc_c2]; rfl, by rw [add_comm] at hCoc_a1 hCoc_a2; rw [← hCoc_a1, hCoc_a2]; rfl⟩
  exact ⟨C', h_to, h_from, W_cov, hC', fun hD a y hy w => hD (ref a) y (hSubU' a hy) w,
    rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, rfl, rfl, hW_cov_nhds, hW_cov_open,
    fun x hx ab1 ab2 z =>
      ⟨(hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).1,
       (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).2.2,
       (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).2.1⟩,
    hQ'_pt, rfl, rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, hMapsTo_to_iff,
    hCmp_to, hCmp_from, hGerm_C, hGerm_C'⟩

/-! ### 3. Hausdorff Graph Separation, Compact Avoidance, and Comparison Composition -/

/-- Closed-graph separation in a holomorphic atlas: if `(j, w0)` and `(i, y0)` are NOT `AtlasSame`,
there exists `ε > 0` separating `Metric.ball w0 ε` and `Metric.ball y0 ε` from the graph of
`phi j i`. -/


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


private lemma h4c1_atlas_avoid_compact_nbhd {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {W_hol : Set MPt} (hOW : IsOpen W_hol) {x0 : MPt} (hx0 : x0 ∈ W_hol)
    (ab1 ab2 : Bool)
    (hQ_hol : IsAtlasHolOn O phi (W_hol ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 ab1 ab2 y.2))
    {K_z : Set (ℂ × ℂ)} (hK_z : IsCompact K_z) {i : ι} {B : Set P9Pt}
    (hKB : IsCompact B) (hBU : B ⊆ U i)
    (hAvoid : ∀ y ∈ B, ∀ z ∈ K_z, ¬ AtlasSame O phi (i, y) (Q x0 ab1 ab2 z)) :
    ∃ W : Set MPt, W ∈ 𝓝 x0 ∧ IsOpen W ∧ W ⊆ W_hol ∧
      ∀ x ∈ W, ∀ y ∈ B, ∀ z ∈ K_z, ¬ AtlasSame O phi (i, y) (Q x ab1 ab2 z) := by
  have hloc : ∀ p ∈ B ×ˢ K_z, ∃ δx > 0, ∃ εy > 0, ∃ δz > 0,
      Metric.ball x0 δx ⊆ W_hol ∧
      ∀ x ∈ Metric.ball x0 δx, ∀ y ∈ Metric.ball p.1 εy, ∀ z ∈ Metric.ball p.2 δz,
        ¬ AtlasSame O phi (i, y) (Q x ab1 ab2 z) := by
    intro p ⟨hpB, hpK⟩
    obtain ⟨j, hj_in, hj_diff⟩ := hQ_hol (x0, p.2) ⟨hx0, trivial⟩
    have hj_at : AtlasInChart O (Q x0 ab1 ab2 p.2) j := hj_in.self_of_nhds
    let w0 : P9Pt := atlasCoord phi (Q x0 ab1 ab2 p.2) j
    have hw0U : w0 ∈ U j := (hAt.2.1 j _).2 (hAt.2.2.2.2.1 _ _ hj_at)
    have hne : ¬ AtlasSame O phi (j, w0) (i, p.1) := by
      intro hS
      exact hAvoid p.1 hpB p.2 hpK (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hS)
        (h4c1_atlas_same_symm hAt ⟨hj_at, rfl⟩))
    obtain ⟨ε, hε_pos, hsep⟩ := h4c1_atlas_graph_sep hAt hw0U (hBU hpB) hne
    have hMem_w : ∀ᶠ q : MPt × (ℂ × ℂ) in 𝓝 (x0, p.2),
        atlasCoord phi (Q q.1 ab1 ab2 q.2) j ∈ Metric.ball w0 ε :=
      hj_diff.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds w0 hε_pos)
    have hMem_W : ∀ᶠ q : MPt × (ℂ × ℂ) in 𝓝 (x0, p.2), q.1 ∈ W_hol :=
      continuous_fst.continuousAt.eventually (hOW.mem_nhds hx0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hMem_W.and (hj_in.and hMem_w))
    refine ⟨δ, hδ_pos, ε, hε_pos, δ, hδ_pos, fun x hx => ?_, fun x hx y hy z hz hS => ?_⟩
    · have hdist : dist (x, p.2) (x0, p.2) < δ := by
        rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hx) hδ_pos
      exact (hδ hdist).1
    · have hdist : dist (x, z) (x0, p.2) < δ := by
        rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hz)
      obtain ⟨_, hj', hw'⟩ := hδ hdist
      exact hsep _ hw' y hy (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt ⟨hj', rfl⟩)
        (h4c1_atlas_same_symm hAt hS))
  choose δx hδx εy hεy δz hδz hWsub hloc_p using hloc
  obtain ⟨F, hF_cov⟩ := (hKB.prod hK_z).elim_nhds_subcover
    (fun p => if h : p ∈ B ×ˢ K_z then Metric.ball p.1 (εy p h) ×ˢ Metric.ball p.2 (δz p h) else ∅)
    (fun p hp => by
      rw [dite_eq_left hp]
      exact (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (hεy p hp), Metric.mem_ball_self (hδz p hp)⟩)
  let F' : Finset (P9Pt × (ℂ × ℂ)) := F.filter (fun p => p ∈ B ×ˢ K_z)
  by_cases hF'_ne : F'.Nonempty
  · let δ_min : ℝ := F'.inf' hF'_ne fun p => if h : p ∈ B ×ˢ K_z then δx p h else 1
    have hδ_pos : 0 < δ_min := by
      rw [Finset.lt_inf'_iff]; intro p hp
      have hpK := (Finset.mem_filter.mp hp).2
      rw [dite_eq_left hpK]; exact hδx p hpK
    obtain ⟨p0, hp0⟩ := hF'_ne
    have hp0K := (Finset.mem_filter.mp hp0).2
    have hle0 : δ_min ≤ δx p0 hp0K := by
      have := Finset.inf'_le (f := fun p => if h : p ∈ B ×ˢ K_z then δx p h else 1) hp0
      rwa [dite_eq_left hp0K] at this
    refine ⟨Metric.ball x0 δ_min, Metric.ball_mem_nhds x0 hδ_pos, Metric.isOpen_ball,
      (Metric.ball_subset_ball hle0).trans (hWsub p0 hp0K), fun x hx y hy z hz => ?_⟩
    have hmem := hF_cov.2 (⟨hy, hz⟩ : (y, z) ∈ B ×ˢ K_z)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p1, hp1F, hbp⟩ := hmem
    by_cases hp1K : p1 ∈ B ×ˢ K_z
    · rw [dite_eq_left hp1K] at hbp
      have hp1F' : p1 ∈ F' := Finset.mem_filter.mpr ⟨hp1F, hp1K⟩
      have hle : δ_min ≤ δx p1 hp1K := by
        have := Finset.inf'_le (f := fun p => if h : p ∈ B ×ˢ K_z then δx p h else 1) hp1F'
        rwa [dite_eq_left hp1K] at this
      exact hloc_p p1 hp1K x (Metric.ball_subset_ball hle hx) y hbp.1 z hbp.2
    · simp [hp1K] at hbp
  · refine ⟨W_hol, hOW.mem_nhds hx0, hOW, Subset.rfl, fun _ _ y hy z hz => ?_⟩
    have hmem := hF_cov.2 (⟨hy, hz⟩ : (y, z) ∈ B ×ˢ K_z)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p1, hp1F, hbp⟩ := hmem
    by_cases hp1K : p1 ∈ B ×ˢ K_z
    · exact absurd ⟨p1, Finset.mem_filter.mpr ⟨hp1F, hp1K⟩⟩ hF'_ne
    · simp [hp1K] at hbp

/-- Composition of two fixed-mark calibrated affine comparisons `h12 : C1 → C2` and `h23 : C2 → C3`
(with `base = id`) and their inverses `h21, h32`, producing mutually inverse `h4CompAffHom`
comparisons `C1 ↔ C3` over `id`. -/


private lemma h4c1_comp_comparison {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h21 : CalibratedAffineHom ι₂ ι₁}
    {h23 : CalibratedAffineHom ι₂ ι₃} {h32 : CalibratedAffineHom ι₃ ι₂}
    (hb12 : h12.base = id) (hb21 : h21.base = id)
    (hb23 : h23.base = id) (hb32 : h32.base = id)
    (hCmp12 : IsCalibratedAffineComparison C1 C2 h12)
    (hCmp21 : IsCalibratedAffineComparison C2 C1 h21)
    (hCmp23 : IsCalibratedAffineComparison C2 C3 h23)
    (hCmp32 : IsCalibratedAffineComparison C3 C2 h32)
    (hInv1 : CalibratedAffineComparisonGermEq C1 C1 (h4CompAffHom C2 h12 h21) (idCalibratedAffineHom C1))
    (hInv2a : CalibratedAffineComparisonGermEq C2 C2 (h4CompAffHom C1 h21 h12) (idCalibratedAffineHom C2))
    (hInv2b : CalibratedAffineComparisonGermEq C2 C2 (h4CompAffHom C3 h23 h32) (idCalibratedAffineHom C2))
    (hInv3 : CalibratedAffineComparisonGermEq C3 C3 (h4CompAffHom C2 h32 h23) (idCalibratedAffineHom C3)) :
    let h13 := h4CompAffHom C2 h12 h23
    let h31 := h4CompAffHom C2 h32 h21
    h13.base = id ∧ h31.base = id ∧
    IsCalibratedAffineComparison C1 C3 h13 ∧
    IsCalibratedAffineComparison C3 C1 h31 ∧
    CalibratedAffineComparisonGermEq C1 C1 (h4CompAffHom C3 h13 h31) (idCalibratedAffineHom C1) ∧
    CalibratedAffineComparisonGermEq C3 C3 (h4CompAffHom C1 h31 h13) (idCalibratedAffineHom C3) := by
  have hAt1 := hC1.1.1; have hAt2 := hC2.1.1; have hAt3 := hC3.1.1
  have hCon1 := hC1.1.2.1; have hCon2 := hC2.1.2.1; have hCon3 := hC3.1.2.1
  have hCompSingle : ∀ {α β γ : Type}
      {A : CalibratedAffineTuple α} {B : CalibratedAffineTuple β} {D : CalibratedAffineTuple γ}
      (_ : IsCalibratedAffineObject Lam A) (_ : IsCalibratedAffineObject Lam B) (_ : IsCalibratedAffineObject Lam D)
      {f : CalibratedAffineHom α β} {g : CalibratedAffineHom β γ},
      f.base = id → g.base = id →
      IsCalibratedAffineComparison A B f → IsCalibratedAffineComparison B D g →
      (∀ ab1 ab2 z, ∃ p q,
        AtlasMapsTo A.O A.phi B.O B.phi f.Vsrc f.f p q ∧
        AtlasMapsTo B.O B.phi D.O D.phi g.Vsrc g.f q (D.Q 0 ab1 ab2 z)) →
      IsCalibratedAffineComparison A D (h4CompAffHom B f g) ∧
      (∀ (p : α × P9Pt) (r : γ × P9Pt),
        AtlasMapsTo A.O A.phi D.O D.phi (h4CompAffHom B f g).Vsrc (h4CompAffHom B f g).f p r ↔
          ∃ q : β × P9Pt, AtlasMapsTo A.O A.phi B.O B.phi f.Vsrc f.f p q ∧
            AtlasMapsTo B.O B.phi D.O D.phi g.Vsrc g.f q r) := by
    intro α β γ A B D hA hB hD f g hbf hbg hf hg hSurj
    have hAtA := hA.1.1; have hAtB := hB.1.1; have hAtD := hD.1.1
    have hConB := hB.1.2.1; have hTorB := hB.2.2.2.1
    let fg := h4CompAffHom B f g
    have hbase : fg.base = id := by funext x; simp [fg, h4CompAffHom, hbf, hbg]
    have hMap_f := hf.2.2.2.2.2.1
    have hMap_fInv := hf.2.2.2.2.2.2.1
    have hMap_g := hg.2.2.2.2.2.1
    have hMap_gInv := hg.2.2.2.2.2.2.1
    have hVsrc_open : ∀ i, IsOpen (fg.Vsrc i) := by
      intro i; rw [Metric.isOpen_iff]; intro y ⟨hyf, j, hjIn, hjV⟩
      obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 (i, y) hyf
      have hIn_ev : ∀ᶠ y' in 𝓝 y, AtlasInChart B.O (f.f (i, y')) j := by
        have hj0_at := hj0_in.self_of_nhds
        have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
        filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
        exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).1
      have hDiff_j : DifferentiableAt ℂ (fun y' => atlasCoord B.phi (f.f (i, y')) j) y := by
        have hj0_at := hj0_in.self_of_nhds
        have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
        have hEq : (fun y' => atlasCoord B.phi (f.f (i, y')) j) =ᶠ[𝓝 y]
            (fun y' => B.phi j0 j (atlasCoord B.phi (f.f (i, y')) j0)) := by
          filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
          exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).2.symm
        exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp y hj0_diff).congr_of_eventuallyEq hEq
      have hMem_j := hDiff_j.continuousAt.preimage_mem_nhds ((hg.2.2.2.1.1 j).1.mem_nhds hjV)
      have hMem_f := (hf.2.2.2.1.1 i).1.mem_nhds hyf
      obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hMem_f (Filter.inter_mem hIn_ev hMem_j))
      exact ⟨r, hr, fun y' hy' => let ⟨h1, h2, h3⟩ := hsub (Metric.mem_ball.mp hy'); ⟨h1, j, h2, h3⟩⟩
    have hVtgt_open : ∀ k, IsOpen (fg.Vtgt k) := by
      intro k; rw [Metric.isOpen_iff]; intro w ⟨hwg, j, hjIn, hjV⟩
      obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_gInv.2 (k, w) hwg
      have hIn_ev : ∀ᶠ w' in 𝓝 w, AtlasInChart B.O (g.fInv (k, w')) j := by
        have hj0_at := hj0_in.self_of_nhds
        have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
        filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
        exact (hAtB.2.2.2.2.2.2.1 (g.fInv (k, w')).1 j0 j (g.fInv (k, w')).2 h1 h2).1
      have hDiff_j : DifferentiableAt ℂ (fun w' => atlasCoord B.phi (g.fInv (k, w')) j) w := by
        have hj0_at := hj0_in.self_of_nhds
        have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
        have hEq : (fun w' => atlasCoord B.phi (g.fInv (k, w')) j) =ᶠ[𝓝 w]
            (fun w' => B.phi j0 j (atlasCoord B.phi (g.fInv (k, w')) j0)) := by
          filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
          exact (hAtB.2.2.2.2.2.2.1 (g.fInv (k, w')).1 j0 j (g.fInv (k, w')).2 h1 h2).2.symm
        exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp w hj0_diff).congr_of_eventuallyEq hEq
      have hMem_j := hDiff_j.continuousAt.preimage_mem_nhds ((hf.2.2.2.2.1.1 j).1.mem_nhds hjV)
      have hMem_g := (hg.2.2.2.2.1.1 k).1.mem_nhds hwg
      obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hMem_g (Filter.inter_mem hIn_ev hMem_j))
      exact ⟨r, hr, fun w' hw' => let ⟨h1, h2, h3⟩ := hsub (Metric.mem_ball.mp hw'); ⟨h1, j, h2, h3⟩⟩
    -- Choice-independence of fg.f, fg.unit, fg.shift on fg.Vsrc
    have hfg_indep : ∀ (i : α) (y : P9Pt) (j : β),
        y ∈ f.Vsrc i → AtlasInChart B.O (f.f (i, y)) j →
        atlasCoord B.phi (f.f (i, y)) j ∈ g.Vsrc j →
        AtlasSame D.O D.phi (fg.f (i, y)) (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) ∧
        ∀ (k : γ), AtlasInChart D.O (fg.f (i, y)) k →
          AtlasInChart D.O (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k ∧
          atlasCoord D.phi (fg.f (i, y)) k = atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k ∧
          fg.unit i k y = g.unit j k (atlasCoord B.phi (f.f (i, y)) j) * f.unit i j y ∧
          fg.shift i k y =
            (g.unit j k (atlasCoord B.phi (f.f (i, y)) j))⁻¹ * f.shift i j y +
              g.shift j k (atlasCoord B.phi (f.f (i, y)) j) := by
      intro i y j hyf hjIn hjV
      have hEx : ∃ j' : β, AtlasInChart B.O (f.f (i, y)) j' ∧
          atlasCoord B.phi (f.f (i, y)) j' ∈ g.Vsrc j' := ⟨j, hjIn, hjV⟩
      let j0 := hEx.choose
      have hj0 := hEx.choose_spec
      have hSameB : AtlasSame B.O B.phi (j0, atlasCoord B.phi (f.f (i, y)) j0)
          (j, atlasCoord B.phi (f.f (i, y)) j) :=
        h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB ⟨hj0.1, rfl⟩) ⟨hjIn, rfl⟩
      have hSameD : AtlasSame D.O D.phi (fg.f (i, y)) (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) := by
        have hfeq : fg.f (i, y) = g.f (j0, atlasCoord B.phi (f.f (i, y)) j0) := by
          dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
        rw [hfeq]; exact hMap_g.1 _ _ hj0.2 hjV hSameB
      refine ⟨hSameD, fun k hkIn => ?_⟩
      have hkIn_j : AtlasInChart D.O (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k := by
        have hSsym := h4c1_atlas_same_symm hAtD hSameD
        exact (hAtD.2.2.2.2.2.2.1 _ _ k _ hSsym.1 (by rw [hSsym.2]; exact hkIn)).1
      have hCoord_k : atlasCoord D.phi (fg.f (i, y)) k =
          atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k := by
        have hc := (hAtD.2.2.2.2.2.2.1 _ _ k _ hSameD.1 (by rw [hSameD.2]; exact hkIn_j)).2
        rw [hSameD.2] at hc; exact hc.symm
      have hfeq : fg.f (i, y) = g.f (j0, atlasCoord B.phi (f.f (i, y)) j0) := by
        dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
      have hkIn0 : AtlasInChart D.O (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k := by
        rwa [← hfeq]
      have hCoc_f := hf.2.2.2.2.2.2.2.2.2.2.2.1 i i j0 j y y hyf hyf
        ⟨by rw [(hAtA.2.2.1 i).1]; exact (hf.2.2.2.1.1 i).2 hyf, (hAtA.2.2.1 i).2 _ ((hf.2.2.2.1.1 i).2 hyf)⟩
        hj0.1 hjIn
      have hCoc_g := hg.2.2.2.2.2.2.2.2.2.2.2.1 j0 j k k _ _ hj0.2 hjV hSameB hkIn0 hkIn_j
      have hU_i : A.c i i y = 1 := hA.1.2.1.1.2.1 i y ((hf.2.2.2.1.1 i).2 hyf)
      have hA_i : A.a i i y = 0 := hA.2.2.2.1.2.1 i y ((hf.2.2.2.1.1 i).2 hyf)
      have hU_k : D.c k k (atlasCoord D.phi (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k) = 1 :=
        hD.1.2.1.1.2.1 k _ ((hAtD.2.1 k _).2 (hAtD.2.2.2.2.1 _ _ hkIn0))
      have hA_k : D.a k k (atlasCoord D.phi (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k) = 0 :=
        hD.2.2.2.1.2.1 k _ ((hAtD.2.1 k _).2 (hAtD.2.2.2.2.1 _ _ hkIn0))
      dsimp only at hCoc_f hCoc_g
      rw [hU_i, mul_one, hA_i, mul_zero, zero_add] at hCoc_f
      rw [hU_k, one_mul, inv_one, one_mul, hA_k, add_zero] at hCoc_g
      have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, y)) j) ≠ 0 :=
        (hg.2.2.2.2.2.2.2.2.2.2.1 j _ k hjV hkIn_j).1
      have hBc_ne : B.c j0 j (atlasCoord B.phi (f.f (i, y)) j0) ≠ 0 := by
        intro h0
        have h1 := hConB.1.2.2 j0 j j0 _ hSameB.1 (hAtB.2.2.2.2.1 _ _ hSameB.1)
        rw [h0, mul_zero, hConB.1.2.1 j0 _ ((hg.2.2.2.1.1 j0).2 hj0.2)] at h1; exact one_ne_zero h1.symm
      have hfg_u : fg.unit i k y = g.unit j k (atlasCoord B.phi (f.f (i, y)) j) * f.unit i j y := by
        dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
        rw [← hCoc_g.1, hCoc_f.1]; ring
      have hfg_s : fg.shift i k y =
          (g.unit j k (atlasCoord B.phi (f.f (i, y)) j))⁻¹ * f.shift i j y +
            g.shift j k (atlasCoord B.phi (f.f (i, y)) j) := by
        dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
        rw [← hCoc_g.1, ← hCoc_g.2, hCoc_f.2]
        dsimp only [j0] at hBc_ne ⊢
        field_simp [hgu_ne, hBc_ne]; ring
      exact ⟨hkIn_j, hCoord_k, hfg_u, hfg_s⟩
    have hfgInv_indep : ∀ (k : γ) (w : P9Pt) (j : β),
        w ∈ g.Vtgt k → AtlasInChart B.O (g.fInv (k, w)) j →
        atlasCoord B.phi (g.fInv (k, w)) j ∈ f.Vtgt j →
        AtlasSame A.O A.phi (fg.fInv (k, w)) (f.fInv (j, atlasCoord B.phi (g.fInv (k, w)) j)) := by
      intro k w j hwg hjIn hjV
      have hEx : ∃ j' : β, AtlasInChart B.O (g.fInv (k, w)) j' ∧
          atlasCoord B.phi (g.fInv (k, w)) j' ∈ f.Vtgt j' := ⟨j, hjIn, hjV⟩
      have hSameB := h4c1_atlas_same_trans hAtB
        (h4c1_atlas_same_symm hAtB (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame B.O B.phi (g.fInv (k, w)) (hEx.choose, atlasCoord B.phi (g.fInv (k, w)) hEx.choose)))
        (⟨hjIn, rfl⟩ : AtlasSame B.O B.phi (g.fInv (k, w)) (j, atlasCoord B.phi (g.fInv (k, w)) j))
      have hfeq : fg.fInv (k, w) = f.fInv (hEx.choose, atlasCoord B.phi (g.fInv (k, w)) hEx.choose) := by
        dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
      rw [hfeq]; exact hMap_fInv.1 _ _ hEx.choose_spec.2 hjV hSameB
    have hMapsTo_fg : ∀ (p : α × P9Pt) (r : γ × P9Pt),
        AtlasMapsTo A.O A.phi D.O D.phi fg.Vsrc fg.f p r ↔
          ∃ q : β × P9Pt, AtlasMapsTo A.O A.phi B.O B.phi f.Vsrc f.f p q ∧
            AtlasMapsTo B.O B.phi D.O D.phi g.Vsrc g.f q r := by
      intro p r; constructor
      · rintro ⟨p0, hSp, ⟨hp0f, j, hjIn, hjV⟩, hSr⟩
        have hSameD := (hfg_indep p0.1 p0.2 j hp0f hjIn hjV).1
        refine ⟨(j, atlasCoord B.phi (f.f p0) j), ⟨p0, hSp, hp0f, ⟨hjIn, rfl⟩⟩,
          ⟨(j, atlasCoord B.phi (f.f p0) j),
           ⟨by rw [(hAtB.2.2.1 j).1]; exact (hg.2.2.2.1.1 j).2 hjV,
            (hAtB.2.2.1 j).2 _ ((hg.2.2.2.1.1 j).2 hjV)⟩,
           hjV, h4c1_atlas_same_trans hAtD (h4c1_atlas_same_symm hAtD hSameD) hSr⟩⟩
      · rintro ⟨q, ⟨p0, hSp, hp0f, hSq1⟩, ⟨q0, hSq2, hq0g, hSr⟩⟩
        have hSfq : AtlasSame B.O B.phi (f.f p0) q0 := h4c1_atlas_same_trans hAtB hSq1 hSq2
        have hV : p0.2 ∈ fg.Vsrc p0.1 := ⟨hp0f, q0.1, hSfq.1, by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0g⟩
        have hSameD := (hfg_indep p0.1 p0.2 q0.1 hp0f hSfq.1 (by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0g)).1
        refine ⟨p0, hSp, hV, h4c1_atlas_same_trans hAtD hSameD ?_⟩
        dsimp only [atlasCoord]; rw [hSfq.2]; exact hSr
    have hMapsTo_fgInv : ∀ (r : γ × P9Pt) (p : α × P9Pt),
        AtlasMapsTo D.O D.phi A.O A.phi fg.Vtgt fg.fInv r p ↔
          ∃ q : β × P9Pt, AtlasMapsTo D.O D.phi B.O B.phi g.Vtgt g.fInv r q ∧
            AtlasMapsTo B.O B.phi A.O A.phi f.Vtgt f.fInv q p := by
      intro r p; constructor
      · rintro ⟨r0, hSr, ⟨hr0g, j, hjIn, hjV⟩, hSp⟩
        have hSameA := hfgInv_indep r0.1 r0.2 j hr0g hjIn hjV
        refine ⟨(j, atlasCoord B.phi (g.fInv r0) j), ⟨r0, hSr, hr0g, ⟨hjIn, rfl⟩⟩,
          ⟨(j, atlasCoord B.phi (g.fInv r0) j),
           ⟨by rw [(hAtB.2.2.1 j).1]; exact (hf.2.2.2.2.1.1 j).2 hjV,
            (hAtB.2.2.1 j).2 _ ((hf.2.2.2.2.1.1 j).2 hjV)⟩,
           hjV, h4c1_atlas_same_trans hAtA (h4c1_atlas_same_symm hAtA hSameA) hSp⟩⟩
      · rintro ⟨q, ⟨r0, hSr, hr0g, hSq1⟩, ⟨q0, hSq2, hq0f, hSp⟩⟩
        have hSgq : AtlasSame B.O B.phi (g.fInv r0) q0 := h4c1_atlas_same_trans hAtB hSq1 hSq2
        have hV : r0.2 ∈ fg.Vtgt r0.1 := ⟨hr0g, q0.1, hSgq.1, by dsimp only [atlasCoord]; rw [hSgq.2]; exact hq0f⟩
        have hSameA := hfgInv_indep r0.1 r0.2 q0.1 hr0g hSgq.1 (by dsimp only [atlasCoord]; rw [hSgq.2]; exact hq0f)
        refine ⟨r0, hSr, hV, h4c1_atlas_same_trans hAtA hSameA ?_⟩
        dsimp only [atlasCoord]; rw [hSgq.2]; exact hSp
    -- Sky coverage at 0 for Vsrc & Vtgt
    have hSky_f0 := hf.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    have hSky_g0 := hg.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    have hNbhd_src : IsAtlasNbhd A.U A.O A.phi fg.Vsrc {p | ∃ ab1 ab2 z, p = A.Q 0 ab1 ab2 z} := by
      refine ⟨fun i => ⟨hVsrc_open i, fun y hy => (hf.2.2.2.1.1 i).2 hy.1⟩, ?_⟩
      rintro p ⟨ab1, ab2, z, rfl⟩
      obtain ⟨r1, r2, hr⟩ := hSky_f0
      obtain ⟨s1, s2, hs⟩ := hSky_g0
      have h1 := (hr ab1 ab2 z).1
      rw [hbf] at h1
      have h2 := (hs (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)).1
      obtain ⟨p0, hSp, hp0V, _⟩ := (hMapsTo_fg _ _).mpr ⟨_, h1, h2⟩
      exact ⟨p0, hSp, hp0V⟩
    have hNbhd_tgt : IsAtlasNbhd D.U D.O D.phi fg.Vtgt {r | ∃ ab1 ab2 z, r = D.Q 0 ab1 ab2 z} := by
      refine ⟨fun k => ⟨hVtgt_open k, fun w hw => (hg.2.2.2.2.1.1 k).2 hw.1⟩, ?_⟩
      rintro r ⟨ab1, ab2, z, rfl⟩
      obtain ⟨p, q, hpq, hqr⟩ := hSurj ab1 ab2 z
      have h1 := hg.2.2.2.2.2.2.2.1 q (D.Q 0 ab1 ab2 z) hqr
      have h2 := hf.2.2.2.2.2.2.2.1 p q hpq
      obtain ⟨r0, hSr, hr0V, _⟩ := (hMapsTo_fgInv _ _).mpr ⟨q, h1, h2⟩
      exact ⟨r0, hSr, hr0V⟩
    have hMap_fg : IsAtlasMapOn A.O A.phi D.O D.phi fg.Vsrc fg.f := by
      refine ⟨fun p1 p2 ⟨hp1f, j1, hj1In, hj1V⟩ ⟨hp2f, j2, hj2In, hj2V⟩ hS => ?_,
        fun p ⟨hpf, j, hjIn, hjV⟩ => ?_⟩
      · have hD1 := (hfg_indep p1.1 p1.2 j1 hp1f hj1In hj1V).1
        have hD2 := (hfg_indep p2.1 p2.2 j2 hp2f hj2In hj2V).1
        have hSf := hMap_f.1 p1 p2 hp1f hp2f hS
        have hSB := h4c1_atlas_same_trans hAtB
          (h4c1_atlas_same_symm hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (f.f p1) (j1, atlasCoord B.phi (f.f p1) j1)))
          (h4c1_atlas_same_trans hAtB hSf (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (f.f p2) (j2, atlasCoord B.phi (f.f p2) j2)))
        exact h4c1_atlas_same_trans hAtD hD1
          (h4c1_atlas_same_trans hAtD (hMap_g.1 _ _ hj1V hj2V hSB) (h4c1_atlas_same_symm hAtD hD2))
      · obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 p hpf
        have hj0_at := hj0_in.self_of_nhds
        have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
        have hIn_j_ev : ∀ᶠ y' in 𝓝 p.2, AtlasInChart B.O (f.f (p.1, y')) j := by
          filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
          exact (hAtB.2.2.2.2.2.2.1 (f.f (p.1, y')).1 j0 j (f.f (p.1, y')).2 h1 h2).1
        have hDiff_j : DifferentiableAt ℂ (fun y' => atlasCoord B.phi (f.f (p.1, y')) j) p.2 := by
          have hEq : (fun y' => atlasCoord B.phi (f.f (p.1, y')) j) =ᶠ[𝓝 p.2]
              (fun y' => B.phi j0 j (atlasCoord B.phi (f.f (p.1, y')) j0)) := by
            filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
            exact (hAtB.2.2.2.2.2.2.1 (f.f (p.1, y')).1 j0 j (f.f (p.1, y')).2 h1 h2).2.symm
          exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp p.2 hj0_diff).congr_of_eventuallyEq hEq
        obtain ⟨k, hk_in, hk_diff⟩ := hMap_g.2 (j, atlasCoord B.phi (f.f p) j) hjV
        have hMem_jV := hDiff_j.continuousAt.preimage_mem_nhds ((hg.2.2.2.1.1 j).1.mem_nhds hjV)
        have hMem_f := (hf.2.2.2.1.1 p.1).1.mem_nhds hpf
        have hk_comp_in := hDiff_j.continuousAt.eventually hk_in
        refine ⟨k, ?_, ?_⟩
        · filter_upwards [hMem_f, hIn_j_ev, hMem_jV, hk_comp_in] with y' hyf hyj hyV hyk
          have hSameD := (hfg_indep p.1 y' j hyf hyj hyV).1
          exact (hAtD.2.2.2.2.2.2.1 _ _ k _ hSameD.1 (by rw [hSameD.2]; exact hyk)).1
        · refine (hk_diff.comp p.2 hDiff_j).congr_of_eventuallyEq ?_
          filter_upwards [hMem_f, hIn_j_ev, hMem_jV, hk_comp_in] with y' hyf hyj hyV hyk
          have hSameD := (hfg_indep p.1 y' j hyf hyj hyV).1
          have hyk' : AtlasInChart D.O (fg.f (p.1, y')) k :=
            (hAtD.2.2.2.2.2.2.1 _ _ k _ hSameD.1 (by rw [hSameD.2]; exact hyk)).1
          exact (hfg_indep p.1 y' j hyf hyj hyV).2 k hyk' |>.2.1
    have hMap_fgInv : IsAtlasMapOn D.O D.phi A.O A.phi fg.Vtgt fg.fInv := by
      refine ⟨fun r1 r2 ⟨hr1g, j1, hj1In, hj1V⟩ ⟨hr2g, j2, hj2In, hj2V⟩ hS => ?_,
        fun r ⟨hrg, j, hjIn, hjV⟩ => ?_⟩
      · have hA1 := hfgInv_indep r1.1 r1.2 j1 hr1g hj1In hj1V
        have hA2 := hfgInv_indep r2.1 r2.2 j2 hr2g hj2In hj2V
        have hSg := hMap_gInv.1 r1 r2 hr1g hr2g hS
        have hSB := h4c1_atlas_same_trans hAtB
          (h4c1_atlas_same_symm hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (g.fInv r1) (j1, atlasCoord B.phi (g.fInv r1) j1)))
          (h4c1_atlas_same_trans hAtB hSg (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (g.fInv r2) (j2, atlasCoord B.phi (g.fInv r2) j2)))
        exact h4c1_atlas_same_trans hAtA hA1
          (h4c1_atlas_same_trans hAtA (hMap_fInv.1 _ _ hj1V hj2V hSB) (h4c1_atlas_same_symm hAtA hA2))
      · obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_gInv.2 r hrg
        have hj0_at := hj0_in.self_of_nhds
        have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
        have hIn_j_ev : ∀ᶠ w' in 𝓝 r.2, AtlasInChart B.O (g.fInv (r.1, w')) j := by
          filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
          exact (hAtB.2.2.2.2.2.2.1 (g.fInv (r.1, w')).1 j0 j (g.fInv (r.1, w')).2 h1 h2).1
        have hDiff_j : DifferentiableAt ℂ (fun w' => atlasCoord B.phi (g.fInv (r.1, w')) j) r.2 := by
          have hEq : (fun w' => atlasCoord B.phi (g.fInv (r.1, w')) j) =ᶠ[𝓝 r.2]
              (fun w' => B.phi j0 j (atlasCoord B.phi (g.fInv (r.1, w')) j0)) := by
            filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
            exact (hAtB.2.2.2.2.2.2.1 (g.fInv (r.1, w')).1 j0 j (g.fInv (r.1, w')).2 h1 h2).2.symm
          exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp r.2 hj0_diff).congr_of_eventuallyEq hEq
        obtain ⟨i, hi_in, hi_diff⟩ := hMap_fInv.2 (j, atlasCoord B.phi (g.fInv r) j) hjV
        have hMem_jV := hDiff_j.continuousAt.preimage_mem_nhds ((hf.2.2.2.2.1.1 j).1.mem_nhds hjV)
        have hMem_g := (hg.2.2.2.2.1.1 r.1).1.mem_nhds hrg
        have hi_comp_in := hDiff_j.continuousAt.eventually hi_in
        refine ⟨i, ?_, ?_⟩
        · filter_upwards [hMem_g, hIn_j_ev, hMem_jV, hi_comp_in] with w' hwg hwj hwV hwi
          have hSameA := hfgInv_indep r.1 w' j hwg hwj hwV
          exact (hAtA.2.2.2.2.2.2.1 _ _ i _ hSameA.1 (by rw [hSameA.2]; exact hwi)).1
        · refine (hi_diff.comp r.2 hDiff_j).congr_of_eventuallyEq ?_
          filter_upwards [hMem_g, hIn_j_ev, hMem_jV, hi_comp_in] with w' hwg hwj hwV hwi
          have hSameA := hfgInv_indep r.1 w' j hwg hwj hwV
          have hc := (hAtA.2.2.2.2.2.2.1 _ _ i _ hSameA.1 (by rw [hSameA.2]; exact hwi)).2
          rw [hSameA.2] at hc; exact hc.symm
    -- Local differentiability & contact pullback of fg.unit and fg.shift
    have hUS_diff : ∀ i k,
        DifferentiableOn ℂ (fg.unit i k) {y | y ∈ fg.Vsrc i ∧ AtlasInChart D.O (fg.f (i, y)) k} ∧
        DifferentiableOn ℂ (fg.shift i k) {y | y ∈ fg.Vsrc i ∧ AtlasInChart D.O (fg.f (i, y)) k} := by
      intro i k
      have hPt : ∀ y, y ∈ fg.Vsrc i → AtlasInChart D.O (fg.f (i, y)) k →
          DifferentiableAt ℂ (fg.unit i k) y ∧ DifferentiableAt ℂ (fg.shift i k) y := by
        intro y ⟨hyf, j, hjIn, hjV⟩ hkIn
        obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 (i, y) hyf
        have hj0_at := hj0_in.self_of_nhds
        have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
        have hIn_j_ev : ∀ᶠ y' in 𝓝 y, AtlasInChart B.O (f.f (i, y')) j := by
          filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
          exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).1
        have hDiff_j : DifferentiableAt ℂ (fun y' => atlasCoord B.phi (f.f (i, y')) j) y := by
          have hEq : (fun y' => atlasCoord B.phi (f.f (i, y')) j) =ᶠ[𝓝 y]
              (fun y' => B.phi j0 j (atlasCoord B.phi (f.f (i, y')) j0)) := by
            filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
            exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).2.symm
          exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp y hj0_diff).congr_of_eventuallyEq hEq
        have hkIn_j := ((hfg_indep i y j hyf hjIn hjV).2 k hkIn).1
        obtain ⟨k0, hk0_in, hk0_diff⟩ := hMap_g.2 (j, atlasCoord B.phi (f.f (i, y)) j) hjV
        have hk0_at := hk0_in.self_of_nhds
        have hovk := (h4c1_atlas_in_overlap hAtD hk0_at hkIn_j).1
        have hk_ev_g : ∀ᶠ z' in 𝓝 (atlasCoord B.phi (f.f (i, y)) j),
            z' ∈ g.Vsrc j ∧ AtlasInChart D.O (g.f (j, z')) k := by
          filter_upwards [(hg.2.2.2.1.1 j).1.mem_nhds hjV, hk0_in,
            hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' hzV h1 h2
          exact ⟨hzV, (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).1⟩
        have hMem_f := (hf.2.2.2.1.1 i).1.mem_nhds hyf
        have hEv_f : ∀ᶠ y' in 𝓝 y, y' ∈ f.Vsrc i ∧ AtlasInChart B.O (f.f (i, y')) j :=
          Filter.inter_mem hMem_f hIn_j_ev
        have hDiff_fu : DifferentiableAt ℂ (f.unit i j) y :=
          (hf.2.2.2.2.2.2.2.2.2.1 i j).1.differentiableAt hEv_f
        have hDiff_fs : DifferentiableAt ℂ (f.shift i j) y :=
          (hf.2.2.2.2.2.2.2.2.2.1 i j).2.differentiableAt hEv_f
        have hDiff_gu : DifferentiableAt ℂ (g.unit j k) (atlasCoord B.phi (f.f (i, y)) j) :=
          (hg.2.2.2.2.2.2.2.2.2.1 j k).1.differentiableAt hk_ev_g
        have hDiff_gs : DifferentiableAt ℂ (g.shift j k) (atlasCoord B.phi (f.f (i, y)) j) :=
          (hg.2.2.2.2.2.2.2.2.2.1 j k).2.differentiableAt hk_ev_g
        have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, y)) j) ≠ 0 :=
          (hg.2.2.2.2.2.2.2.2.2.2.1 j _ k hjV hkIn_j).1
        have hEv_all : ∀ᶠ y' in 𝓝 y,
            fg.unit i k y' = g.unit j k (atlasCoord B.phi (f.f (i, y')) j) * f.unit i j y' ∧
            fg.shift i k y' = (g.unit j k (atlasCoord B.phi (f.f (i, y')) j))⁻¹ * f.shift i j y' +
              g.shift j k (atlasCoord B.phi (f.f (i, y')) j) := by
          filter_upwards [hMem_f, hIn_j_ev, hDiff_j.continuousAt.eventually hk_ev_g] with y' hyf' hyj' ⟨hyV', hyk'⟩
          have hSameD := (hfg_indep i y' j hyf' hyj' hyV').1
          have hyk_fg : AtlasInChart D.O (fg.f (i, y')) k :=
            (hAtD.2.2.2.2.2.2.1 _ _ k _ hSameD.1 (by rw [hSameD.2]; exact hyk')).1
          have hind := (hfg_indep i y' j hyf' hyj' hyV').2 k hyk_fg
          exact ⟨hind.2.2.1, hind.2.2.2⟩
        have hDiff_gu_j : DifferentiableAt ℂ (fun y' => g.unit j k (atlasCoord B.phi (f.f (i, y')) j)) y :=
          hDiff_gu.comp y hDiff_j
        have hDiff_gs_j : DifferentiableAt ℂ (fun y' => g.shift j k (atlasCoord B.phi (f.f (i, y')) j)) y :=
          hDiff_gs.comp y hDiff_j
        exact ⟨(hDiff_gu_j.mul hDiff_fu).congr_of_eventuallyEq (hEv_all.mono fun _ h => h.1),
          (((hDiff_gu_j.inv hgu_ne).mul hDiff_fs).add hDiff_gs_j).congr_of_eventuallyEq
            (hEv_all.mono fun _ h => h.2)⟩
      exact ⟨fun y hy => (hPt y hy.1 hy.2).1.differentiableWithinAt,
        fun y hy => (hPt y hy.1 hy.2).2.differentiableWithinAt⟩
    have hCmp_fg : IsCalibratedAffineComparison A D fg := by
      refine ⟨by rw [hbase]; exact analyticAt_id, by rw [hbase]; rfl, by rw [hbase]; exact hasFDerivAt_id 0,
        hNbhd_src, hNbhd_tgt, hMap_fg, hMap_fgInv,
        fun p r h => let ⟨q, hpq, hqr⟩ := (hMapsTo_fg p r).mp h;
          (hMapsTo_fgInv r p).mpr ⟨q, hg.2.2.2.2.2.2.2.1 q r hqr, hf.2.2.2.2.2.2.2.1 p q hpq⟩,
        fun p r h => let ⟨q, hrq, hqp⟩ := (hMapsTo_fgInv r p).mp h;
          (hMapsTo_fg p r).mpr ⟨q, hf.2.2.2.2.2.2.2.2.1 p q hqp, hg.2.2.2.2.2.2.2.2.1 q r hrq⟩,
        hUS_diff, ?_, ?_, ?_⟩
      · intro i y k ⟨hyf, j, hjIn, hjV⟩ hkIn
        have hind := (hfg_indep i y j hyf hjIn hjV).2 k hkIn
        have hfu := hf.2.2.2.2.2.2.2.2.2.2.1 i y j hyf hjIn
        have hgu := hg.2.2.2.2.2.2.2.2.2.2.1 j (atlasCoord B.phi (f.f (i, y)) j) k hjV hind.1
        refine ⟨by rw [hind.2.2.1]; exact mul_ne_zero hgu.1 hfu.1, fun w => ?_⟩
        obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 (i, y) hyf
        have hj0_at := hj0_in.self_of_nhds
        have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
        have hIn_j_ev : ∀ᶠ y' in 𝓝 y, AtlasInChart B.O (f.f (i, y')) j := by
          filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
          exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).1
        have hDiff_j : DifferentiableAt ℂ (fun y' => atlasCoord B.phi (f.f (i, y')) j) y := by
          have hEq : (fun y' => atlasCoord B.phi (f.f (i, y')) j) =ᶠ[𝓝 y]
              (fun y' => B.phi j0 j (atlasCoord B.phi (f.f (i, y')) j0)) := by
            filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
            exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).2.symm
          exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp y hj0_diff).congr_of_eventuallyEq hEq
        obtain ⟨k0, hk0_in, hk0_diff⟩ := hMap_g.2 (j, atlasCoord B.phi (f.f (i, y)) j) hjV
        have hk0_at := hk0_in.self_of_nhds
        have hovk := (h4c1_atlas_in_overlap hAtD hk0_at hind.1).1
        have hDiff_k : DifferentiableAt ℂ (fun z' => atlasCoord D.phi (g.f (j, z')) k)
            (atlasCoord B.phi (f.f (i, y)) j) := by
          have hEq : (fun z' => atlasCoord D.phi (g.f (j, z')) k) =ᶠ[𝓝 (atlasCoord B.phi (f.f (i, y)) j)]
              (fun z' => D.phi k0 k (atlasCoord D.phi (g.f (j, z')) k0)) := by
            filter_upwards [hk0_in, hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' h1 h2
            exact (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).2.symm
          exact (((hAtD.2.2.2.1 k0 k).differentiableAt ((hAtD.2.1 k0 k).1.mem_nhds hovk)).comp (atlasCoord B.phi (f.f (i, y)) j) hk0_diff).congr_of_eventuallyEq hEq
        have hk_ev_g : ∀ᶠ z' in 𝓝 (atlasCoord B.phi (f.f (i, y)) j),
            z' ∈ g.Vsrc j ∧ AtlasInChart D.O (g.f (j, z')) k := by
          filter_upwards [(hg.2.2.2.1.1 j).1.mem_nhds hjV, hk0_in,
            hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' hzV h1 h2
          exact ⟨hzV, (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).1⟩
        have hEq_coord : (fun y' => atlasCoord D.phi (fg.f (i, y')) k) =ᶠ[𝓝 y]
            (fun y' => atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y')) j)) k) := by
          filter_upwards [(hf.2.2.2.1.1 i).1.mem_nhds hyf, hIn_j_ev, hDiff_j.continuousAt.eventually hk_ev_g]
            with y' hyf' hyj' ⟨hyV', hyk'⟩
          have hSameD := (hfg_indep i y' j hyf' hyj' hyV').1
          have hyk_fg : AtlasInChart D.O (fg.f (i, y')) k :=
            (hAtD.2.2.2.2.2.2.1 _ _ k _ hSameD.1 (by rw [hSameD.2]; exact hyk')).1
          exact ((hfg_indep i y' j hyf' hyj' hyV').2 k hyk_fg).2.1
        have hfcomp : fderiv ℂ (fun y' => atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y')) j)) k) y =
            (fderiv ℂ (fun z' => atlasCoord D.phi (g.f (j, z')) k) (atlasCoord B.phi (f.f (i, y)) j)).comp
              (fderiv ℂ (fun y' => atlasCoord B.phi (f.f (i, y')) j) y) := by
          change fderiv ℂ ((fun z' => atlasCoord D.phi (g.f (j, z')) k) ∘ fun y' => atlasCoord B.phi (f.f (i, y')) j) y = _
          exact fderiv_comp y hDiff_k hDiff_j
        rw [hind.2.1, hind.2.2.1, hEq_coord.fderiv_eq, hfcomp,
          ContinuousLinearMap.comp_apply, hgu.2, hfu.2, mul_assoc]
      · intro i i2 k k2 y y2 ⟨hyf1, j1, hj1In, hj1V⟩ ⟨hyf2, j2, hj2In, hj2V⟩ hS hk1In hk2In
        have hind1 := (hfg_indep i y j1 hyf1 hj1In hj1V).2 k hk1In
        have hind2 := (hfg_indep i2 y2 j2 hyf2 hj2In hj2V).2 k2 hk2In
        have hSf := hMap_f.1 (i, y) (i2, y2) hyf1 hyf2 hS
        have hSB : AtlasSame B.O B.phi (j1, atlasCoord B.phi (f.f (i, y)) j1)
            (j2, atlasCoord B.phi (f.f (i2, y2)) j2) :=
          h4c1_atlas_same_trans hAtB
            (h4c1_atlas_same_symm hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (f.f (i, y)) (j1, atlasCoord B.phi (f.f (i, y)) j1)))
            (h4c1_atlas_same_trans hAtB hSf (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (f.f (i2, y2)) (j2, atlasCoord B.phi (f.f (i2, y2)) j2)))
        have hCoc_f := hf.2.2.2.2.2.2.2.2.2.2.2.1 i i2 j1 j2 y y2 hyf1 hyf2 hS hj1In hj2In
        have hCoc_g := hg.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 k k2 _ _ hj1V hj2V hSB hind1.1 hind2.1
        have hgu2_ne : g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) ≠ 0 :=
          (hg.2.2.2.2.2.2.2.2.2.2.1 j2 _ k2 hj2V hind2.1).1
        have hDc_ne : D.c k k2 (atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k) ≠ 0 := by
          intro h0
          have hSD := hMap_g.1 _ _ hj1V hj2V hSB
          have hkk2 : atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k ∈ D.O k k2 :=
            (h4c1_atlas_same_trans hAtD
              (h4c1_atlas_same_symm hAtD (⟨hind1.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) (k, atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k)))
              (h4c1_atlas_same_trans hAtD hSD (⟨hind2.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j2, atlasCoord B.phi (f.f (i2, y2)) j2)) (k2, atlasCoord D.phi (g.f (j2, atlasCoord B.phi (f.f (i2, y2)) j2)) k2)))).1
          have h1 := hD.1.2.1.1.2.2 k k2 k _ hkk2 (hAtD.2.2.2.2.1 _ _ hkk2)
          rw [h0, mul_zero, hD.1.2.1.1.2.1 k _ ((hAtD.2.1 k k2).2 hkk2)] at h1; exact one_ne_zero h1.symm
        have hBc_ne : B.c j1 j2 (atlasCoord B.phi (f.f (i, y)) j1) ≠ 0 := by
          intro h0
          have h1 := hConB.1.2.2 j1 j2 j1 _ hSB.1 (hAtB.2.2.2.2.1 _ _ hSB.1)
          rw [h0, mul_zero, hConB.1.2.1 j1 _ ((hg.2.2.2.1.1 j1).2 hj1V)] at h1; exact one_ne_zero h1.symm
        dsimp only
        rw [hind1.2.1, hind1.2.2.1, hind1.2.2.2, hind2.2.2.1, hind2.2.2.2]
        constructor
        · calc g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) * f.unit i2 j2 y2 * A.c i i2 y
              = g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) * (f.unit i2 j2 y2 * A.c i i2 y) := by ring
            _ = g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) *
                  (B.c j1 j2 (atlasCoord B.phi (f.f (i, y)) j1) * f.unit i j1 y) := by rw [hCoc_f.1]
            _ = (g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) *
                  B.c j1 j2 (atlasCoord B.phi (f.f (i, y)) j1)) * f.unit i j1 y := by ring
            _ = D.c k k2 (atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k) *
                  g.unit j1 k (atlasCoord B.phi (f.f (i, y)) j1) * f.unit i j1 y := by rw [hCoc_g.1]
            _ = _ := by ring
        · have hfu2_ne : f.unit i2 j2 y2 ≠ 0 := (hf.2.2.2.2.2.2.2.2.2.2.1 i2 y2 j2 hyf2 hj2In).1
          have hstep1 : (g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) * f.unit i2 j2 y2)⁻¹ * A.a i i2 y +
              ((g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2))⁻¹ * f.shift i2 j2 y2 +
                g.shift j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2)) =
              (g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2))⁻¹ *
                ((f.unit i2 j2 y2)⁻¹ * A.a i i2 y + f.shift i2 j2 y2) +
              g.shift j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) := by
            field_simp [hgu2_ne, hfu2_ne]; ring
          rw [hstep1, hCoc_f.2]
          have hstep2 : (g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2))⁻¹ *
                ((B.c j1 j2 (atlasCoord B.phi (f.f (i, y)) j1))⁻¹ * f.shift i j1 y +
                  B.a j1 j2 (atlasCoord B.phi (f.f (i, y)) j1)) +
                g.shift j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) =
              (g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) *
                B.c j1 j2 (atlasCoord B.phi (f.f (i, y)) j1))⁻¹ * f.shift i j1 y +
              ((g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2))⁻¹ *
                B.a j1 j2 (atlasCoord B.phi (f.f (i, y)) j1) +
                g.shift j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2)) := by
            field_simp [hgu2_ne, hBc_ne]; ring
          rw [hstep2, hCoc_g.1, hCoc_g.2]
          have hgu1_ne : g.unit j1 k (atlasCoord B.phi (f.f (i, y)) j1) ≠ 0 :=
            (hg.2.2.2.2.2.2.2.2.2.2.1 j1 _ k hj1V hind1.1).1
          field_simp [hDc_ne, hgu1_ne]; ring
      · filter_upwards [hf.2.2.2.2.2.2.2.2.2.2.2.2, hg.2.2.2.2.2.2.2.2.2.2.2.2] with x hfx hgx
        obtain ⟨r1, r2, hr⟩ := hfx
        obtain ⟨s1, s2, hs⟩ := hgx
        refine ⟨fun a z1 => s1 (r1 a z1).1 (r1 a z1).2, fun b z2 => s2 (r2 b z2).1 (r2 b z2).2,
          fun ab1 ab2 z => ?_⟩
        have h1 := hr ab1 ab2 z
        rw [hbf] at h1
        have h2 := hs (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
        rw [hbg] at h2
        refine ⟨by rw [hbase]; exact (hMapsTo_fg _ _).mpr ⟨_, h1.1, h2.1⟩, ?_⟩
        intro i k hi; dsimp only; intro ⟨hyf, j, hjIn, hjV⟩ hkIn hkInQ
        rw [hbase] at hkInQ ⊢
        have hind := (hfg_indep i (atlasCoord A.phi (A.Q x ab1 ab2 z) i) j hyf hjIn hjV).2 k hkIn
        have hSB_Q : AtlasSame B.O B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i))
            (B.Q x (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) := by
          obtain ⟨p0, hSp, hp0V, hSq⟩ := h1.1
          exact h4c1_atlas_same_trans hAtB (hMap_f.1 _ _ hyf hp0V
            (h4c1_atlas_same_trans hAtA (h4c1_atlas_same_symm hAtA ⟨hi, rfl⟩) hSp)) hSq
        have hjInQ : AtlasInChart B.O (B.Q x (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) j := by
          have hSsym := h4c1_atlas_same_symm hAtB hSB_Q
          exact (hAtB.2.2.2.2.2.2.1 _ _ j _ hSsym.1 (by rw [hSsym.2]; exact hjIn)).1
        have hCoord_j : atlasCoord B.phi (B.Q x (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) j =
            atlasCoord B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i)) j := by
          have hc := (hAtB.2.2.2.2.2.2.1 _ _ j _ hSB_Q.1 (by rw [hSB_Q.2]; exact hjInQ)).2
          rw [hSB_Q.2] at hc; exact hc
        have htau1 := h1.2 i j hi hyf hjIn hjInQ
        have htau2 := h2.2 j k hjInQ (by rw [hCoord_j]; exact hjV) (by rw [hCoord_j]; exact hind.1) hkInQ
        dsimp only [id] at htau1 htau2 ⊢
        rw [hCoord_j] at htau2
        rw [htau2, htau1, hind.2.2.1, hind.2.2.2]
        have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i)) j) ≠ 0 :=
          (hg.2.2.2.2.2.2.2.2.2.2.1 j _ k hjV hind.1).1
        have hfu_ne : f.unit i j (atlasCoord A.phi (A.Q x ab1 ab2 z) i) ≠ 0 :=
          (hf.2.2.2.2.2.2.2.2.2.2.1 i _ j hyf hjIn).1
        field_simp [hgu_ne, hfu_ne]; ring
    exact ⟨hCmp_fg, hMapsTo_fg⟩
  -- Helper: surjectivity at 0 from an inverse comparison up to germ-eq
  have hSurj_of_inv : ∀ {α β : Type} {A : CalibratedAffineTuple α} {B : CalibratedAffineTuple β}
      (_ : IsCalibratedAffineObject Lam A) (_ : IsCalibratedAffineObject Lam B)
      {f : CalibratedAffineHom α β} {g : CalibratedAffineHom β α},
      f.base = id → g.base = id →
      IsCalibratedAffineComparison A B f → IsCalibratedAffineComparison B A g →
      CalibratedAffineComparisonGermEq B B (h4CompAffHom A g f) (idCalibratedAffineHom B) →
      ∀ ab1 ab2 z, ∃ p, (∃ a' b' z', p = A.Q 0 a' b' z') ∧
        AtlasMapsTo A.O A.phi B.O B.phi f.Vsrc f.f p (B.Q 0 ab1 ab2 z) := by
    intro α β A B hA hB f g hbf hbg hf hg hInv ab1 ab2 z
    obtain ⟨W, hWNb, hW_sub, hW_maps, _⟩ := hInv.2
    have hInW : AtlasIn B.O B.phi W (B.Q 0 ab1 ab2 z) := hWNb.2 _ ⟨ab1, ab2, z, rfl⟩
    have hId : AtlasMapsTo B.O B.phi B.O B.phi (idCalibratedAffineHom B).Vsrc (idCalibratedAffineHom B).f
        (B.Q 0 ab1 ab2 z) (B.Q 0 ab1 ab2 z) := by
      obtain ⟨q0, hSq, hq0W⟩ := hInW
      exact ⟨q0, hSq, (hWNb.1 q0.1).2 hq0W, h4c1_atlas_same_symm hB.1.1 hSq⟩
    have hGF := (hW_maps (B.Q 0 ab1 ab2 z) (B.Q 0 ab1 ab2 z) hInW).mpr hId
    obtain ⟨r1, r2, hr⟩ := hg.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    have hGq := (hr ab1 ab2 z).1
    rw [hbg] at hGq
    -- From hGF: ∃ q0, AtlasSame (B.Q 0 ...) q0 ∧ q0 ∈ (g;f).Vsrc ∧ AtlasSame ((g;f).f q0) (B.Q 0 ...)
    obtain ⟨q0, hSq0, ⟨hq0g, j, hjIn, hjV⟩, hSf⟩ := hGF
    have hEx : ∃ j' : α, AtlasInChart A.O (g.f q0) j' ∧ atlasCoord A.phi (g.f q0) j' ∈ f.Vsrc j' :=
      ⟨j, hjIn, hjV⟩
    have hfeq : (h4CompAffHom A g f).f q0 = f.f (hEx.choose, atlasCoord A.phi (g.f q0) hEx.choose) := by
      dsimp only [h4CompAffHom]; rw [dite_eq_left hEx]
    rw [hfeq] at hSf
    obtain ⟨q1, hSq1, hq1g, hSgp⟩ := hGq
    have hS_gf : AtlasSame A.O A.phi (g.f q0) (A.Q 0 (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) :=
      h4c1_atlas_same_trans hA.1.1 (hg.2.2.2.2.2.1.1 q0 q1 hq0g hq1g
        (h4c1_atlas_same_trans hB.1.1 (h4c1_atlas_same_symm hB.1.1 hSq0) hSq1)) hSgp
    exact ⟨A.Q 0 (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2), ⟨_, _, _, rfl⟩,
      ⟨(hEx.choose, atlasCoord A.phi (g.f q0) hEx.choose),
       h4c1_atlas_same_trans hA.1.1 (h4c1_atlas_same_symm hA.1.1 hS_gf) ⟨hEx.choose_spec.1, rfl⟩,
       hEx.choose_spec.2, hSf⟩⟩
  have hSurj13 : ∀ ab1 ab2 z, ∃ p q,
      AtlasMapsTo C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f p q ∧
      AtlasMapsTo C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f q (C3.Q 0 ab1 ab2 z) := by
    intro ab1 ab2 z
    obtain ⟨q, ⟨a', b', z', rfl⟩, hqr⟩ := hSurj_of_inv hC2 hC3 hb23 hb32 hCmp23 hCmp32 hInv3 ab1 ab2 z
    obtain ⟨p, _, hpq⟩ := hSurj_of_inv hC1 hC2 hb12 hb21 hCmp12 hCmp21 hInv2a a' b' z'
    exact ⟨p, C2.Q 0 a' b' z', hpq, hqr⟩
  have hSurj31 : ∀ ab1 ab2 z, ∃ p q,
      AtlasMapsTo C3.O C3.phi C2.O C2.phi h32.Vsrc h32.f p q ∧
      AtlasMapsTo C2.O C2.phi C1.O C1.phi h21.Vsrc h21.f q (C1.Q 0 ab1 ab2 z) := by
    intro ab1 ab2 z
    obtain ⟨q, ⟨a', b', z', rfl⟩, hqr⟩ := hSurj_of_inv hC2 hC1 hb21 hb12 hCmp21 hCmp12 hInv1 ab1 ab2 z
    obtain ⟨p, _, hpq⟩ := hSurj_of_inv hC3 hC2 hb32 hb23 hCmp32 hCmp23 hInv2b a' b' z'
    exact ⟨p, C2.Q 0 a' b' z', hpq, hqr⟩
  obtain ⟨hCmp13, hMaps13⟩ := hCompSingle hC1 hC2 hC3 hb12 hb23 hCmp12 hCmp23 hSurj13
  obtain ⟨hCmp31, hMaps31⟩ := hCompSingle hC3 hC2 hC1 hb32 hb21 hCmp32 hCmp21 hSurj31
  have hb13 : (h4CompAffHom C2 h12 h23).base = id := by funext x; simp [h4CompAffHom, hb12, hb23]
  have hb31 : (h4CompAffHom C2 h32 h21).base = id := by funext x; simp [h4CompAffHom, hb32, hb21]
  -- Germ equivalence of h31 ∘ h13 = id_C1 and h13 ∘ h31 = id_C3
  have hGermInv : ∀ {α β γ : Type}
      {A : CalibratedAffineTuple α} {B : CalibratedAffineTuple β} {D : CalibratedAffineTuple γ}
      (_ : IsCalibratedAffineObject Lam A) (_ : IsCalibratedAffineObject Lam B) (_ : IsCalibratedAffineObject Lam D)
      {f : CalibratedAffineHom α β} {f' : CalibratedAffineHom β α}
      {g : CalibratedAffineHom β γ} {g' : CalibratedAffineHom γ β},
      f.base = id → f'.base = id → g.base = id → g'.base = id →
      IsCalibratedAffineComparison A B f → IsCalibratedAffineComparison B A f' →
      IsCalibratedAffineComparison B D g → IsCalibratedAffineComparison D B g' →
      IsCalibratedAffineComparison A D (h4CompAffHom B f g) →
      IsCalibratedAffineComparison D A (h4CompAffHom B g' f') →
      (∀ p r, AtlasMapsTo A.O A.phi D.O D.phi (h4CompAffHom B f g).Vsrc (h4CompAffHom B f g).f p r ↔
        ∃ q, AtlasMapsTo A.O A.phi B.O B.phi f.Vsrc f.f p q ∧ AtlasMapsTo B.O B.phi D.O D.phi g.Vsrc g.f q r) →
      (∀ r p, AtlasMapsTo D.O D.phi A.O A.phi (h4CompAffHom B g' f').Vsrc (h4CompAffHom B g' f').f r p ↔
        ∃ q, AtlasMapsTo D.O D.phi B.O B.phi g'.Vsrc g'.f r q ∧ AtlasMapsTo B.O B.phi A.O A.phi f'.Vsrc f'.f q p) →
      CalibratedAffineComparisonGermEq A A (h4CompAffHom B f f') (idCalibratedAffineHom A) →
      CalibratedAffineComparisonGermEq B B (h4CompAffHom D g g') (idCalibratedAffineHom B) →
      CalibratedAffineComparisonGermEq A A
        (h4CompAffHom D (h4CompAffHom B f g) (h4CompAffHom B g' f')) (idCalibratedAffineHom A) := by
    intro α β γ A B D hA hB hD f f' g g' hbf hbf' hbg hbg' hf hf' hg hg' hfg hg'f' hMfg hMg'f' hInvA hInvB
    have hAtA := hA.1.1; have hAtB := hB.1.1; have hAtD := hD.1.1
    let fg := h4CompAffHom B f g
    let g'f' := h4CompAffHom B g' f'
    let comp := h4CompAffHom D fg g'f'
    obtain ⟨WA, hWA_nb, hWA_sub, hWA_maps, hWA_us⟩ := hInvA.2
    obtain ⟨WB, hWB_nb, hWB_sub, hWB_maps, hWB_us⟩ := hInvB.2
    let W : α → Set P9Pt := fun i =>
      {y ∈ comp.Vsrc i | AtlasIn A.O A.phi WA (i, y) ∧ AtlasIn B.O B.phi WB (f.f (i, y))}
    have hComp_open : ∀ i, IsOpen (comp.Vsrc i) := by
      intro i; rw [Metric.isOpen_iff]; intro z ⟨hzfg, k, hkIn, hkV⟩
      obtain ⟨k0, hk0_in, hk0_diff⟩ := hfg.2.2.2.2.2.1.2 (i, z) hzfg
      have hk0_at := hk0_in.self_of_nhds
      have hovk := (h4c1_atlas_in_overlap hAtD hk0_at hkIn).1
      have hIn_k_ev : ∀ᶠ z' in 𝓝 z, AtlasInChart D.O (fg.f (i, z')) k := by
        filter_upwards [hk0_in, hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' h1 h2
        exact (hAtD.2.2.2.2.2.2.1 (fg.f (i, z')).1 k0 k (fg.f (i, z')).2 h1 h2).1
      have hDiff_k : DifferentiableAt ℂ (fun z' => atlasCoord D.phi (fg.f (i, z')) k) z := by
        have hEq : (fun z' => atlasCoord D.phi (fg.f (i, z')) k) =ᶠ[𝓝 z]
            (fun z' => D.phi k0 k (atlasCoord D.phi (fg.f (i, z')) k0)) := by
          filter_upwards [hk0_in, hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' h1 h2
          exact (hAtD.2.2.2.2.2.2.1 (fg.f (i, z')).1 k0 k (fg.f (i, z')).2 h1 h2).2.symm
        exact (((hAtD.2.2.2.1 k0 k).differentiableAt ((hAtD.2.1 k0 k).1.mem_nhds hovk)).comp z hk0_diff).congr_of_eventuallyEq hEq
      obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
        (Filter.inter_mem ((hfg.2.2.2.1.1 i).1.mem_nhds hzfg) (Filter.inter_mem hIn_k_ev (hDiff_k.continuousAt.preimage_mem_nhds ((hg'f'.2.2.2.1.1 k).1.mem_nhds hkV))))
      exact ⟨r, hr, fun z' hz' => let ⟨h1, h2, h3⟩ := hsub (Metric.mem_ball.mp hz'); ⟨h1, k, h2, h3⟩⟩
    have hW_open : ∀ i, IsOpen (W i) := by
      intro i; rw [Metric.isOpen_iff]; intro y ⟨hyComp, ⟨pA, hSpA, hpA⟩, ⟨qB, hSqB, hqB⟩⟩
      have hyf : y ∈ f.Vsrc i := hyComp.1.1
      have hIn_WA : ∀ᶠ y' in 𝓝 y, AtlasIn A.O A.phi WA (i, y') := by
        have hO : IsOpen {y' ∈ A.O i pA.1 | A.phi i pA.1 y' ∈ WA pA.1} :=
          (hAtA.2.2.2.1 i pA.1).continuousOn.isOpen_inter_preimage (hAtA.2.1 i pA.1).1 (hWA_nb.1 pA.1).1
        filter_upwards [hO.mem_nhds ⟨hSpA.1, by rw [hSpA.2]; exact hpA⟩] with y' hy'
        exact ⟨(pA.1, A.phi i pA.1 y'), ⟨hy'.1, rfl⟩, hy'.2⟩
      have hIn_WB : ∀ᶠ y' in 𝓝 y, AtlasIn B.O B.phi WB (f.f (i, y')) := by
        obtain ⟨j0, hj0_in, hj0_diff⟩ := hf.2.2.2.2.2.1.2 (i, y) hyf
        have hj0_at := hj0_in.self_of_nhds
        have hSj0q : AtlasSame B.O B.phi (j0, atlasCoord B.phi (f.f (i, y)) j0) qB :=
          h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB ⟨hj0_at, rfl⟩) hSqB
        have hO : IsOpen {w ∈ B.O j0 qB.1 | B.phi j0 qB.1 w ∈ WB qB.1} :=
          (hAtB.2.2.2.1 j0 qB.1).continuousOn.isOpen_inter_preimage (hAtB.2.1 j0 qB.1).1 (hWB_nb.1 qB.1).1
        filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds
          (hO.mem_nhds ⟨hSj0q.1, by rw [hSj0q.2]; exact hqB⟩)] with y' hyj0 hyw
        have h1 : AtlasSame B.O B.phi (f.f (i, y')) (qB.1, B.phi j0 qB.1 (atlasCoord B.phi (f.f (i, y')) j0)) :=
          h4c1_atlas_same_trans hAtB
            (⟨hyj0, rfl⟩ : AtlasSame B.O B.phi (f.f (i, y')) (j0, atlasCoord B.phi (f.f (i, y')) j0))
            (⟨hyw.1, rfl⟩ : AtlasSame B.O B.phi (j0, atlasCoord B.phi (f.f (i, y')) j0) (qB.1, B.phi j0 qB.1 (atlasCoord B.phi (f.f (i, y')) j0)))
        exact ⟨_, h1, hyw.2⟩
      obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
        (Filter.inter_mem ((hComp_open i).mem_nhds hyComp) (Filter.inter_mem hIn_WA hIn_WB))
      exact ⟨r, hr, fun y' hy' => hsub (Metric.mem_ball.mp hy')⟩
    have hW_nb : IsAtlasNbhd A.U A.O A.phi W {p | ∃ ab1 ab2 z, p = A.Q 0 ab1 ab2 z} := by
      refine ⟨fun i => ⟨hW_open i, fun y hy => (hfg.2.2.2.1.1 i).2 hy.1.1⟩, ?_⟩
      rintro p ⟨ab1, ab2, z, rfl⟩
      obtain ⟨r1, r2, hr⟩ := hf.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
      obtain ⟨s1, s2, hs⟩ := hg.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
      obtain ⟨t1, t2, ht⟩ := hg'.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
      obtain ⟨u1, u2, hu⟩ := hf'.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
      have hf0 := (hr ab1 ab2 z).1; rw [hbf] at hf0
      let a1 := (r1 ab1 z.1).1; let b1 := (r2 ab2 z.2).1; let z1 := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
      let q := B.Q 0 a1 b1 z1
      have hg0 := (hs a1 b1 z1).1; rw [hbg] at hg0
      let a2 := (s1 a1 z1.1).1; let b2 := (s2 b1 z1.2).1; let z2 := ((s1 a1 z1.1).2, (s2 b1 z1.2).2)
      let r := D.Q 0 a2 b2 z2
      have hg'0 := (ht a2 b2 z2).1; rw [hbg'] at hg'0
      let a3 := (t1 a2 z2.1).1; let b3 := (t2 b2 z2.2).1; let z3 := ((t1 a2 z2.1).2, (t2 b2 z2.2).2)
      let q' := B.Q 0 a3 b3 z3
      have hf'0 := (hu a3 b3 z3).1; rw [hbf'] at hf'0
      obtain ⟨p1, hSp1, hp1fg, hSr1⟩ := (hMfg _ _).mpr ⟨q, hf0, hg0⟩
      obtain ⟨r1', hSr1', hr1'V, _⟩ := (hMg'f' _ _).mpr ⟨q', hg'0, hf'0⟩
      have hSr_both := h4c1_atlas_same_trans hAtD hSr1 hSr1'
      have hp1_comp : p1.2 ∈ comp.Vsrc p1.1 :=
        ⟨hp1fg, r1'.1, hSr_both.1, by dsimp only [atlasCoord]; rw [hSr_both.2]; exact hr1'V⟩
      have hp1_WA : AtlasIn A.O A.phi WA p1 := by
        obtain ⟨p0, hSp0, hp0WA⟩ := hWA_nb.2 _ ⟨ab1, ab2, z, rfl⟩
        exact ⟨p0, h4c1_atlas_same_trans hAtA (h4c1_atlas_same_symm hAtA hSp1) hSp0, hp0WA⟩
      have hp1_WB : AtlasIn B.O B.phi WB (f.f p1) := by
        obtain ⟨p2, hSp2, hp2f, hSq2⟩ := hf0
        have hSfq : AtlasSame B.O B.phi (f.f p1) q :=
          h4c1_atlas_same_trans hAtB (hf.2.2.2.2.2.1.1 p1 p2 hp1fg.1 hp2f
            (h4c1_atlas_same_trans hAtA (h4c1_atlas_same_symm hAtA hSp1) hSp2)) hSq2
        obtain ⟨q0, hSq0, hq0WB⟩ := hWB_nb.2 q ⟨_, _, _, rfl⟩
        exact ⟨q0, h4c1_atlas_same_trans hAtB hSfq hSq0, hq0WB⟩
      exact ⟨p1, hSp1, hp1_comp, hp1_WA, hp1_WB⟩
    -- Helper: MapsTo for comp ↔ ∃ r, MapsTo fg ∧ MapsTo g'f'
    have hMaps_comp : ∀ (p p' : α × P9Pt),
        AtlasMapsTo A.O A.phi A.O A.phi comp.Vsrc comp.f p p' ↔
          ∃ r : γ × P9Pt, AtlasMapsTo A.O A.phi D.O D.phi fg.Vsrc fg.f p r ∧
            AtlasMapsTo D.O D.phi A.O A.phi g'f'.Vsrc g'f'.f r p' := by
      intro p p'; constructor
      · rintro ⟨p0, hSp, ⟨hp0fg, k, hkIn, hkV⟩, hSp'⟩
        have hEx : ∃ k' : γ, AtlasInChart D.O (fg.f p0) k' ∧ atlasCoord D.phi (fg.f p0) k' ∈ g'f'.Vsrc k' :=
          ⟨k, hkIn, hkV⟩
        have hfeq : comp.f p0 = g'f'.f (hEx.choose, atlasCoord D.phi (fg.f p0) hEx.choose) := by
          dsimp only [comp, h4CompAffHom]; rw [dite_eq_left hEx]
        rw [hfeq] at hSp'
        exact ⟨(hEx.choose, atlasCoord D.phi (fg.f p0) hEx.choose),
          ⟨p0, hSp, hp0fg, ⟨hEx.choose_spec.1, rfl⟩⟩,
          ⟨(hEx.choose, atlasCoord D.phi (fg.f p0) hEx.choose),
           ⟨by rw [(hAtD.2.2.1 _).1]; exact (hg'f'.2.2.2.1.1 _).2 hEx.choose_spec.2,
            (hAtD.2.2.1 _).2 _ ((hg'f'.2.2.2.1.1 _).2 hEx.choose_spec.2)⟩,
           hEx.choose_spec.2, hSp'⟩⟩
      · rintro ⟨r, ⟨p0, hSp, hp0fg, hSr1⟩, ⟨r0, hSr2, hr0V, hSp'⟩⟩
        have hSfr := h4c1_atlas_same_trans hAtD hSr1 hSr2
        have hp0c : p0.2 ∈ comp.Vsrc p0.1 :=
          ⟨hp0fg, r0.1, hSfr.1, by dsimp only [atlasCoord]; rw [hSfr.2]; exact hr0V⟩
        have hEx : ∃ k' : γ, AtlasInChart D.O (fg.f p0) k' ∧ atlasCoord D.phi (fg.f p0) k' ∈ g'f'.Vsrc k' :=
          hp0c.2
        have hfeq : comp.f p0 = g'f'.f (hEx.choose, atlasCoord D.phi (fg.f p0) hEx.choose) := by
          dsimp only [comp, h4CompAffHom]; rw [dite_eq_left hEx]
        have hSD := h4c1_atlas_same_trans hAtD
          (h4c1_atlas_same_symm hAtD (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame D.O D.phi (fg.f p0) (hEx.choose, atlasCoord D.phi (fg.f p0) hEx.choose))) hSfr
        exact ⟨p0, hSp, hp0c, by
          rw [hfeq]
          exact h4c1_atlas_same_trans hAtA
            (hg'f'.2.2.2.2.2.1.1 _ r0 hEx.choose_spec.2 hr0V hSD) hSp'⟩
    have hMaps_ff' : ∀ (p p' : α × P9Pt),
        AtlasMapsTo A.O A.phi A.O A.phi (h4CompAffHom B f f').Vsrc (h4CompAffHom B f f').f p p' ↔
          ∃ q : β × P9Pt, AtlasMapsTo A.O A.phi B.O B.phi f.Vsrc f.f p q ∧
            AtlasMapsTo B.O B.phi A.O A.phi f'.Vsrc f'.f q p' := by
      intro p p'; constructor
      · rintro ⟨p0, hSp, ⟨hp0f, j, hjIn, hjV⟩, hSp'⟩
        have hEx : ∃ j' : β, AtlasInChart B.O (f.f p0) j' ∧ atlasCoord B.phi (f.f p0) j' ∈ f'.Vsrc j' := ⟨j, hjIn, hjV⟩
        have hfeq : (h4CompAffHom B f f').f p0 = f'.f (hEx.choose, atlasCoord B.phi (f.f p0) hEx.choose) := by
          dsimp only [h4CompAffHom]; rw [dite_eq_left hEx]
        rw [hfeq] at hSp'
        exact ⟨(hEx.choose, atlasCoord B.phi (f.f p0) hEx.choose),
          ⟨p0, hSp, hp0f, ⟨hEx.choose_spec.1, rfl⟩⟩,
          ⟨(hEx.choose, atlasCoord B.phi (f.f p0) hEx.choose),
           ⟨by rw [(hAtB.2.2.1 _).1]; exact (hf'.2.2.2.1.1 _).2 hEx.choose_spec.2,
            (hAtB.2.2.1 _).2 _ ((hf'.2.2.2.1.1 _).2 hEx.choose_spec.2)⟩,
           hEx.choose_spec.2, hSp'⟩⟩
      · rintro ⟨q, ⟨p0, hSp, hp0f, hSq1⟩, ⟨q0, hSq2, hq0V, hSp'⟩⟩
        have hSfq := h4c1_atlas_same_trans hAtB hSq1 hSq2
        have hp0c : p0.2 ∈ (h4CompAffHom B f f').Vsrc p0.1 :=
          ⟨hp0f, q0.1, hSfq.1, by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0V⟩
        have hEx : ∃ j' : β, AtlasInChart B.O (f.f p0) j' ∧ atlasCoord B.phi (f.f p0) j' ∈ f'.Vsrc j' := hp0c.2
        have hfeq : (h4CompAffHom B f f').f p0 = f'.f (hEx.choose, atlasCoord B.phi (f.f p0) hEx.choose) := by
          dsimp only [h4CompAffHom]; rw [dite_eq_left hEx]
        have hSB := h4c1_atlas_same_trans hAtB
          (h4c1_atlas_same_symm hAtB (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame B.O B.phi (f.f p0) (hEx.choose, atlasCoord B.phi (f.f p0) hEx.choose))) hSfq
        exact ⟨p0, hSp, hp0c, by
          rw [hfeq]
          exact h4c1_atlas_same_trans hAtA
            (hf'.2.2.2.2.2.1.1 _ q0 hEx.choose_spec.2 hq0V hSB) hSp'⟩
    have hMaps_gg' : ∀ (q q' : β × P9Pt),
        AtlasMapsTo B.O B.phi B.O B.phi (h4CompAffHom D g g').Vsrc (h4CompAffHom D g g').f q q' ↔
          ∃ r : γ × P9Pt, AtlasMapsTo B.O B.phi D.O D.phi g.Vsrc g.f q r ∧
            AtlasMapsTo D.O D.phi B.O B.phi g'.Vsrc g'.f r q' := by
      intro q q'; constructor
      · rintro ⟨q0, hSq, ⟨hq0g, k, hkIn, hkV⟩, hSq'⟩
        have hEx : ∃ k' : γ, AtlasInChart D.O (g.f q0) k' ∧ atlasCoord D.phi (g.f q0) k' ∈ g'.Vsrc k' := ⟨k, hkIn, hkV⟩
        have hfeq : (h4CompAffHom D g g').f q0 = g'.f (hEx.choose, atlasCoord D.phi (g.f q0) hEx.choose) := by
          dsimp only [h4CompAffHom]; rw [dite_eq_left hEx]
        rw [hfeq] at hSq'
        exact ⟨(hEx.choose, atlasCoord D.phi (g.f q0) hEx.choose),
          ⟨q0, hSq, hq0g, ⟨hEx.choose_spec.1, rfl⟩⟩,
          ⟨(hEx.choose, atlasCoord D.phi (g.f q0) hEx.choose),
           ⟨by rw [(hAtD.2.2.1 _).1]; exact (hg'.2.2.2.1.1 _).2 hEx.choose_spec.2,
            (hAtD.2.2.1 _).2 _ ((hg'.2.2.2.1.1 _).2 hEx.choose_spec.2)⟩,
           hEx.choose_spec.2, hSq'⟩⟩
      · rintro ⟨r, ⟨q0, hSq, hq0g, hSr1⟩, ⟨r0, hSr2, hr0V, hSq'⟩⟩
        have hSgr := h4c1_atlas_same_trans hAtD hSr1 hSr2
        have hq0c : q0.2 ∈ (h4CompAffHom D g g').Vsrc q0.1 :=
          ⟨hq0g, r0.1, hSgr.1, by dsimp only [atlasCoord]; rw [hSgr.2]; exact hr0V⟩
        have hEx : ∃ k' : γ, AtlasInChart D.O (g.f q0) k' ∧ atlasCoord D.phi (g.f q0) k' ∈ g'.Vsrc k' := hq0c.2
        have hfeq : (h4CompAffHom D g g').f q0 = g'.f (hEx.choose, atlasCoord D.phi (g.f q0) hEx.choose) := by
          dsimp only [h4CompAffHom]; rw [dite_eq_left hEx]
        have hSD := h4c1_atlas_same_trans hAtD
          (h4c1_atlas_same_symm hAtD (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame D.O D.phi (g.f q0) (hEx.choose, atlasCoord D.phi (g.f q0) hEx.choose))) hSgr
        exact ⟨q0, hSq, hq0c, by
          rw [hfeq]
          exact h4c1_atlas_same_trans hAtB
            (hg'.2.2.2.2.2.1.1 _ r0 hEx.choose_spec.2 hr0V hSD) hSq'⟩
    refine ⟨Filter.EventuallyEq.of_eq (by funext x; dsimp only [comp, fg, g'f', h4CompAffHom, idCalibratedAffineHom]; rw [hbf, hbg, hbg', hbf']; rfl),
      W, hW_nb, fun p ⟨p0, hSp, hp0W⟩ => ⟨⟨p0, hSp, hp0W.1⟩, ⟨p0, hSp, (hW_nb.1 p0.1).2 hp0W⟩⟩,
      fun p p' ⟨p0, hSp, hp0W⟩ => ?_, fun i i2 i3 y y2 hy1 hy2 hInW hS hIn1 hIn2 => ?_⟩
    · have hp_WA : AtlasIn A.O A.phi WA p := by
        obtain ⟨pA, hSpA, hpA⟩ := hp0W.2.1
        exact ⟨pA, h4c1_atlas_same_trans hAtA hSp hSpA, hpA⟩
      have hId_iff : ∀ {δ : Type} {X : CalibratedAffineTuple δ} (_ : IsHoloAtlas 5 X.U X.O X.phi)
          (a b : δ × P9Pt), a.2 ∈ X.U a.1 →
          (AtlasMapsTo X.O X.phi X.O X.phi (idCalibratedAffineHom X).Vsrc (idCalibratedAffineHom X).f a b ↔
            AtlasSame X.O X.phi a b) := by
        intro δ X hAtX a b haU; constructor
        · rintro ⟨a0, hSa, _, hSb⟩; exact h4c1_atlas_same_trans hAtX hSa hSb
        · intro hSab; exact ⟨a, ⟨by rw [(hAtX.2.2.1 a.1).1]; exact haU, (hAtX.2.2.1 a.1).2 _ haU⟩, haU, hSab⟩
      constructor
      · intro hC
        obtain ⟨r, h1, h2⟩ := (hMaps_comp p p').mp hC
        obtain ⟨q1, hfp1, hg1⟩ := (hMfg p r).mp h1
        obtain ⟨q2, hg'2, hf'2⟩ := (hMg'f' r p').mp h2
        have hq1_WB : AtlasIn B.O B.phi WB q1 := by
          obtain ⟨p1, hSp1, hp1f, hSq1⟩ := hfp1
          have hSf := hf.2.2.2.2.2.1.1 p0 p1 hp0W.1.1.1 hp1f
            (h4c1_atlas_same_trans hAtA (h4c1_atlas_same_symm hAtA hSp) hSp1)
          obtain ⟨qB, hSqB, hqB⟩ := hp0W.2.2
          exact ⟨qB, h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB hSq1)
            (h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB hSf) hSqB), hqB⟩
        have hq1_id := (hWB_maps q1 q2 hq1_WB).mp ((hMaps_gg' q1 q2).mpr ⟨r, hg1, hg'2⟩)
        obtain ⟨q0, hSq0, _, hSq02⟩ := hq1_id
        have hSq12 := h4c1_atlas_same_trans hAtB hSq0 hSq02
        have hf'1 : AtlasMapsTo B.O B.phi A.O A.phi f'.Vsrc f'.f q1 p' := by
          obtain ⟨r0, hSr0, hr0V, hSp'⟩ := hf'2
          exact ⟨r0, h4c1_atlas_same_trans hAtB hSq12 hSr0, hr0V, hSp'⟩
        exact (hWA_maps p p' hp_WA).mp ((hMaps_ff' p p').mpr ⟨q1, hfp1, hf'1⟩)
      · intro hId
        have hff' := (hWA_maps p p' hp_WA).mpr hId
        obtain ⟨q, hfp, hf'p⟩ := (hMaps_ff' p p').mp hff'
        have hq_WB : AtlasIn B.O B.phi WB q := by
          obtain ⟨p1, hSp1, hp1f, hSq1⟩ := hfp
          have hSf := hf.2.2.2.2.2.1.1 p0 p1 hp0W.1.1.1 hp1f
            (h4c1_atlas_same_trans hAtA (h4c1_atlas_same_symm hAtA hSp) hSp1)
          obtain ⟨qB, hSqB, hqB⟩ := hp0W.2.2
          exact ⟨qB, h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB hSq1)
            (h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB hSf) hSqB), hqB⟩
        have hq_id : AtlasMapsTo B.O B.phi B.O B.phi (idCalibratedAffineHom B).Vsrc (idCalibratedAffineHom B).f q q := by
          obtain ⟨q0, hSq0, hq0WB⟩ := hq_WB
          exact ⟨q0, hSq0, (hWB_nb.1 q0.1).2 hq0WB, h4c1_atlas_same_symm hAtB hSq0⟩
        obtain ⟨r, hgq, hg'q⟩ := (hMaps_gg' q q).mp ((hWB_maps q q hq_WB).mpr hq_id)
        exact (hMaps_comp p p').mpr ⟨r, (hMfg p r).mpr ⟨q, hfp, hgq⟩, (hMg'f' r p').mpr ⟨q, hg'q, hf'p⟩⟩
    · -- Unit and shift equations for comp = g'f' ∘ fg vs id_A on W
      -- Extract the intermediate chart choices along fg and g'f'
      have hEx_fg : ∃ j : β, AtlasInChart B.O (f.f (i, y)) j ∧ atlasCoord B.phi (f.f (i, y)) j ∈ g.Vsrc j := hy1.1.2
      let j1 := hEx_fg.choose
      have hj1 := hEx_fg.choose_spec
      let yB1 := atlasCoord B.phi (f.f (i, y)) j1
      have hEx_comp : ∃ k : γ, AtlasInChart D.O (fg.f (i, y)) k ∧ atlasCoord D.phi (fg.f (i, y)) k ∈ g'f'.Vsrc k := hy1.2
      let k1 := hEx_comp.choose
      have hk1 := hEx_comp.choose_spec
      let yD1 := atlasCoord D.phi (fg.f (i, y)) k1
      have hfg_eq : fg.f (i, y) = g.f (j1, yB1) := by dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx_fg]
      have hk1_g : AtlasInChart D.O (g.f (j1, yB1)) k1 := by rw [← hfg_eq]; exact hk1.1
      have hyD1_eq : yD1 = atlasCoord D.phi (g.f (j1, yB1)) k1 := by dsimp only [yD1]; rw [hfg_eq]
      have hEx_g'f' : ∃ j : β, AtlasInChart B.O (g'.f (k1, yD1)) j ∧ atlasCoord B.phi (g'.f (k1, yD1)) j ∈ f'.Vsrc j := hk1.2.2
      let j2 := hEx_g'f'.choose
      have hj2 := hEx_g'f'.choose_spec
      let yB2 := atlasCoord B.phi (g'.f (k1, yD1)) j2
      have hg'f'_eq : g'f'.f (k1, yD1) = f'.f (j2, yB2) := by dsimp only [g'f', h4CompAffHom]; rw [dite_eq_left hEx_g'f']
      have hcomp_eq : comp.f (i, y) = f'.f (j2, yB2) := by
        dsimp only [comp, h4CompAffHom]; rw [dite_eq_left hEx_comp, hg'f'_eq]
      have hi3_f' : AtlasInChart A.O (f'.f (j2, yB2)) i3 := by rwa [← hcomp_eq]
      -- Show (j1, yB1) is in WB and maps under g;g' to (j2, yB2), so AtlasSame (j1, yB1) (j2, yB2)!
      have hyB1_WB : AtlasIn B.O B.phi WB (j1, yB1) := by
        obtain ⟨p0, hSp0, hp0W⟩ := hInW
        have hSf := hf.2.2.2.2.2.1.1 (i, y) p0 hy1.1.1 hp0W.1.1.1 hSp0
        obtain ⟨qB, hSqB, hqB⟩ := hp0W.2.2
        exact ⟨qB, h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB (⟨hj1.1, rfl⟩ : AtlasSame B.O B.phi (f.f (i, y)) (j1, yB1)))
          (h4c1_atlas_same_trans hAtB hSf hSqB), hqB⟩
      have hSB12 : AtlasSame B.O B.phi (j1, yB1) (j2, yB2) := by
        have hm1 : AtlasMapsTo B.O B.phi B.O B.phi (h4CompAffHom D g g').Vsrc (h4CompAffHom D g g').f
            (j1, yB1) (j2, yB2) :=
          (hMaps_gg' _ _).mpr ⟨(k1, yD1),
            ⟨(j1, yB1), ⟨by rw [(hAtB.2.2.1 j1).1]; exact (hg.2.2.2.1.1 j1).2 hj1.2,
              (hAtB.2.2.1 j1).2 _ ((hg.2.2.2.1.1 j1).2 hj1.2)⟩, hj1.2, ⟨hk1_g, hyD1_eq.symm⟩⟩,
            ⟨(k1, yD1), ⟨by rw [(hAtD.2.2.1 k1).1]; exact (hg'.2.2.2.1.1 k1).2 hk1.2.1,
              (hAtD.2.2.1 k1).2 _ ((hg'.2.2.2.1.1 k1).2 hk1.2.1)⟩, hk1.2.1, ⟨hj2.1, rfl⟩⟩⟩
        obtain ⟨q0, hSq0, _, hSq02⟩ := (hWB_maps _ _ hyB1_WB).mp hm1
        exact h4c1_atlas_same_trans hAtB hSq0 hSq02
      -- Apply hWB_us to (j1, yB1) ~ (j2, yB2) for g;g' vs id_B!
      have hyB1_gg' : yB1 ∈ (h4CompAffHom D g g').Vsrc j1 := ⟨hj1.2, k1, hk1_g, by rw [← hyD1_eq]; exact hk1.2.1⟩
      have hgg'_eq : AtlasSame B.O B.phi ((h4CompAffHom D g g').f (j1, yB1)) (g'.f (k1, yD1)) := by
        have hEx' : ∃ k : γ, AtlasInChart D.O (g.f (j1, yB1)) k ∧ atlasCoord D.phi (g.f (j1, yB1)) k ∈ g'.Vsrc k :=
          hyB1_gg'.2
        have hfeq : (h4CompAffHom D g g').f (j1, yB1) = g'.f (hEx'.choose, atlasCoord D.phi (g.f (j1, yB1)) hEx'.choose) := by
          dsimp only [h4CompAffHom]; rw [dite_eq_left hEx']
        rw [hfeq]
        have hSD := h4c1_atlas_same_trans hAtD (h4c1_atlas_same_symm hAtD (⟨hEx'.choose_spec.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j1, yB1)) (hEx'.choose, atlasCoord D.phi (g.f (j1, yB1)) hEx'.choose))) (⟨hk1_g, hyD1_eq.symm⟩ : AtlasSame D.O D.phi (g.f (j1, yB1)) (k1, yD1))
        exact hg'.2.2.2.2.2.1.1 _ _ hEx'.choose_spec.2 hk1.2.1 hSD
      have hj2_in_gg' : AtlasInChart B.O ((h4CompAffHom D g g').f (j1, yB1)) j2 :=
        (hAtB.2.2.2.2.2.2.1 _ _ j2 _ hgg'_eq.1 (by rw [hgg'_eq.2]; exact hj2.1)).1
      have hUS_B := hWB_us j1 j2 j2 yB1 yB2 hyB1_gg' ((hf'.2.2.2.1.1 j2).2 hj2.2) hyB1_WB hSB12 hj2_in_gg'
        (by dsimp only [AtlasInChart, idCalibratedAffineHom, id]; rw [(hAtB.2.2.1 j2).1]; exact (hf'.2.2.2.1.1 j2).2 hj2.2)
      -- Express (h4CompAffHom D g g').unit j1 j2 yB1 and shift in terms of k1!
      have hUS_gg'_k1 : (h4CompAffHom D g g').unit j1 j2 yB1 = g'.unit k1 j2 yD1 * g.unit j1 k1 yB1 ∧
          (h4CompAffHom D g g').shift j1 j2 yB1 = (g'.unit k1 j2 yD1)⁻¹ * g.shift j1 k1 yB1 + g'.shift k1 j2 yD1 := by
        -- Independence of intermediate chart in h4CompAffHom D g g'
        have hEx' : ∃ k : γ, AtlasInChart D.O (g.f (j1, yB1)) k ∧ atlasCoord D.phi (g.f (j1, yB1)) k ∈ g'.Vsrc k :=
          hyB1_gg'.2
        let k0 := hEx'.choose
        have hk0 := hEx'.choose_spec
        have hSD : AtlasSame D.O D.phi (k0, atlasCoord D.phi (g.f (j1, yB1)) k0) (k1, yD1) :=
          h4c1_atlas_same_trans hAtD (h4c1_atlas_same_symm hAtD (⟨hk0.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j1, yB1)) (k0, atlasCoord D.phi (g.f (j1, yB1)) k0))) (⟨hk1_g, hyD1_eq.symm⟩ : AtlasSame D.O D.phi (g.f (j1, yB1)) (k1, yD1))
        have hk0_j2 : AtlasInChart B.O (g'.f (k0, atlasCoord D.phi (g.f (j1, yB1)) k0)) j2 := by
          have hfeq : (h4CompAffHom D g g').f (j1, yB1) = g'.f (k0, atlasCoord D.phi (g.f (j1, yB1)) k0) := by
            dsimp only [h4CompAffHom]; rw [dite_eq_left hEx']
          rwa [← hfeq]
        have hCg := hg.2.2.2.2.2.2.2.2.2.2.2.1 j1 j1 k0 k1 yB1 yB1 hj1.2 hj1.2
          ⟨by rw [(hAtB.2.2.1 j1).1]; exact (hg.2.2.2.1.1 j1).2 hj1.2, (hAtB.2.2.1 j1).2 _ ((hg.2.2.2.1.1 j1).2 hj1.2)⟩
          hk0.1 hk1_g
        have hCg' := hg'.2.2.2.2.2.2.2.2.2.2.2.1 k0 k1 j2 j2 _ _ hk0.2 hk1.2.1 hSD hk0_j2 hj2.1
        have hB1 : B.c j1 j1 yB1 = 1 := hB.1.2.1.1.2.1 j1 yB1 ((hg.2.2.2.1.1 j1).2 hj1.2)
        have hBa1 : B.a j1 j1 yB1 = 0 := hB.2.2.2.1.2.1 j1 yB1 ((hg.2.2.2.1.1 j1).2 hj1.2)
        have hB2 : B.c j2 j2 (atlasCoord B.phi (g'.f (k0, atlasCoord D.phi (g.f (j1, yB1)) k0)) j2) = 1 :=
          hB.1.2.1.1.2.1 j2 _ ((hAtB.2.1 j2 _).2 (hAtB.2.2.2.2.1 _ _ hk0_j2))
        have hBa2 : B.a j2 j2 (atlasCoord B.phi (g'.f (k0, atlasCoord D.phi (g.f (j1, yB1)) k0)) j2) = 0 :=
          hB.2.2.2.1.2.1 j2 _ ((hAtB.2.1 j2 _).2 (hAtB.2.2.2.2.1 _ _ hk0_j2))
        dsimp only at hCg hCg'
        rw [hB1, mul_one, hBa1, mul_zero, zero_add] at hCg
        rw [hB2, one_mul, inv_one, one_mul, hBa2, add_zero] at hCg'
        have hg'u_ne : g'.unit k1 j2 yD1 ≠ 0 := (hg'.2.2.2.2.2.2.2.2.2.2.1 k1 yD1 j2 hk1.2.1 hj2.1).1
        have hDc_ne : D.c k0 k1 (atlasCoord D.phi (g.f (j1, yB1)) k0) ≠ 0 := by
          intro h0
          have h1 := hD.1.2.1.1.2.2 k0 k1 k0 _ hSD.1 (hAtD.2.2.2.2.1 _ _ hSD.1)
          rw [h0, mul_zero, hD.1.2.1.1.2.1 k0 _ ((hg'.2.2.2.1.1 k0).2 hk0.2)] at h1; exact one_ne_zero h1.symm
        dsimp only [h4CompAffHom]; simp only [dite_eq_left hEx']
        exact ⟨by rw [← hCg'.1, hCg.1]; ring, by rw [← hCg'.1, ← hCg'.2, hCg.2]; dsimp only [k0, k1, yD1] at hDc_ne hg'u_ne ⊢; field_simp [hg'u_ne, hDc_ne]; ring⟩
      -- Simplify hUS_B: idCalibratedAffineHom B has unit = B.c j2 j2 yB2 = 1 and shift = B.a j2 j2 yB2 = 0!
      have hB_c2 : B.c j2 j2 yB2 = 1 := hB.1.2.1.1.2.1 j2 yB2 ((hf'.2.2.2.1.1 j2).2 hj2.2)
      have hB_a2 : B.a j2 j2 yB2 = 0 := hB.2.2.2.1.2.1 j2 yB2 ((hf'.2.2.2.1.1 j2).2 hj2.2)
      dsimp only [idCalibratedAffineHom] at hUS_B
      rw [hB_c2, one_mul, inv_one, one_mul, hB_a2, add_zero, hUS_gg'_k1.1, hUS_gg'_k1.2] at hUS_B
      -- Now apply hWA_us to (i, y) ~ (i2, y2) for f;f' vs id_A!
      have hy1_ff' : y ∈ (h4CompAffHom B f f').Vsrc i :=
        ⟨hy1.1.1, j2, (hAtB.2.2.2.2.2.2.1 _ _ j2 _ hj1.1 hSB12.1).1, by
          have hc := (hAtB.2.2.2.2.2.2.1 _ _ j2 _ hj1.1 hSB12.1).2
          dsimp only [atlasCoord]; rw [← hc]
          change B.phi j1 j2 yB1 ∈ f'.Vsrc j2
          rw [hSB12.2]; exact hj2.2⟩
      have hIn_WA : AtlasIn A.O A.phi WA (i, y) := by
        obtain ⟨p0, hSp0, hp0W⟩ := hInW
        obtain ⟨pA, hSpA, hpA⟩ := hp0W.2.1
        exact ⟨pA, h4c1_atlas_same_trans hAtA hSp0 hSpA, hpA⟩
      have hj2_f : AtlasInChart B.O (f.f (i, y)) j2 := (hAtB.2.2.2.2.2.2.1 _ _ j2 _ hj1.1 hSB12.1).1
      have hyB2_f : atlasCoord B.phi (f.f (i, y)) j2 = yB2 := by
        have hc := (hAtB.2.2.2.2.2.2.1 _ _ j2 _ hj1.1 hSB12.1).2
        dsimp only [atlasCoord]; rw [← hc]; exact hSB12.2
      have hff'_eq : AtlasSame A.O A.phi ((h4CompAffHom B f f').f (i, y)) (f'.f (j2, yB2)) := by
        have hEx' : ∃ j : β, AtlasInChart B.O (f.f (i, y)) j ∧ atlasCoord B.phi (f.f (i, y)) j ∈ f'.Vsrc j := hy1_ff'.2
        have hfeq : (h4CompAffHom B f f').f (i, y) = f'.f (hEx'.choose, atlasCoord B.phi (f.f (i, y)) hEx'.choose) := by
          dsimp only [h4CompAffHom]; rw [dite_eq_left hEx']
        rw [hfeq]
        have hSB := h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB (⟨hEx'.choose_spec.1, rfl⟩ : AtlasSame B.O B.phi (f.f (i, y)) (hEx'.choose, atlasCoord B.phi (f.f (i, y)) hEx'.choose))) (⟨hj2_f, hyB2_f⟩ : AtlasSame B.O B.phi (f.f (i, y)) (j2, yB2))
        exact hf'.2.2.2.2.2.1.1 _ _ hEx'.choose_spec.2 hj2.2 hSB
      have hi3_ff' : AtlasInChart A.O ((h4CompAffHom B f f').f (i, y)) i3 :=
        (hAtA.2.2.2.2.2.2.1 _ _ i3 _ hff'_eq.1 (by rw [hff'_eq.2]; exact hi3_f')).1
      have hUS_A := hWA_us i i2 i3 y y2 hy1_ff' hy2 hIn_WA hS hi3_ff' hIn2
      have hUS_ff'_j2 : (h4CompAffHom B f f').unit i i3 y = f'.unit j2 i3 yB2 * f.unit i j2 y ∧
          (h4CompAffHom B f f').shift i i3 y = (f'.unit j2 i3 yB2)⁻¹ * f.shift i j2 y + f'.shift j2 i3 yB2 := by
        have hEx' := hy1_ff'.2
        let j0 := hEx'.choose
        have hj0 := hEx'.choose_spec
        have hSB : AtlasSame B.O B.phi (j0, atlasCoord B.phi (f.f (i, y)) j0) (j2, yB2) :=
          h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB (⟨hj0.1, rfl⟩ : AtlasSame B.O B.phi (f.f (i, y)) (j0, atlasCoord B.phi (f.f (i, y)) j0))) (⟨hj2_f, hyB2_f⟩ : AtlasSame B.O B.phi (f.f (i, y)) (j2, yB2))
        have hj0_i3 : AtlasInChart A.O (f'.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) i3 := by
          have hfeq : (h4CompAffHom B f f').f (i, y) = f'.f (j0, atlasCoord B.phi (f.f (i, y)) j0) := by
            dsimp only [h4CompAffHom]; rw [dite_eq_left hEx']
          rwa [← hfeq]
        have hCf := hf.2.2.2.2.2.2.2.2.2.2.2.1 i i j0 j2 y y hy1.1.1 hy1.1.1
          ⟨by rw [(hAtA.2.2.1 i).1]; exact (hf.2.2.2.1.1 i).2 hy1.1.1, (hAtA.2.2.1 i).2 _ ((hf.2.2.2.1.1 i).2 hy1.1.1)⟩
          hj0.1 hj2_f
        have hCf' := hf'.2.2.2.2.2.2.2.2.2.2.2.1 j0 j2 i3 i3 _ _ hj0.2 hj2.2 hSB hj0_i3 hi3_f'
        have hA1 : A.c i i y = 1 := hA.1.2.1.1.2.1 i y ((hf.2.2.2.1.1 i).2 hy1.1.1)
        have hAa1 : A.a i i y = 0 := hA.2.2.2.1.2.1 i y ((hf.2.2.2.1.1 i).2 hy1.1.1)
        have hA2 : A.c i3 i3 (atlasCoord A.phi (f'.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) i3) = 1 :=
          hA.1.2.1.1.2.1 i3 _ ((hAtA.2.1 i3 _).2 (hAtA.2.2.2.2.1 _ _ hj0_i3))
        have hAa2 : A.a i3 i3 (atlasCoord A.phi (f'.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) i3) = 0 :=
          hA.2.2.2.1.2.1 i3 _ ((hAtA.2.1 i3 _).2 (hAtA.2.2.2.2.1 _ _ hj0_i3))
        dsimp only at hCf hCf'
        rw [hA1, mul_one, hAa1, mul_zero, zero_add] at hCf
        rw [hA2, one_mul, inv_one, one_mul, hAa2, add_zero] at hCf'
        have hf'u_ne : f'.unit j2 i3 yB2 ≠ 0 := (hf'.2.2.2.2.2.2.2.2.2.2.1 j2 yB2 i3 hj2.2 hi3_f').1
        have hBc_ne : B.c j0 j2 (atlasCoord B.phi (f.f (i, y)) j0) ≠ 0 := by
          intro h0
          have h1 := hB.1.2.1.1.2.2 j0 j2 j0 _ hSB.1 (hAtB.2.2.2.2.1 _ _ hSB.1)
          rw [h0, mul_zero, hB.1.2.1.1.2.1 j0 _ ((hf'.2.2.2.1.1 j0).2 hj0.2)] at h1; exact one_ne_zero h1.symm
        dsimp only [h4CompAffHom]; simp only [dite_eq_left hEx']
        exact ⟨by rw [← hCf'.1, hCf.1]; ring, by rw [← hCf'.1, ← hCf'.2, hCf.2]; dsimp only [j0, j2, yB2] at hf'u_ne hBc_ne ⊢; field_simp [hf'u_ne, hBc_ne]; ring⟩
      -- Also relate f.unit/shift at (j1, j2)
      have hCf_12 := hf.2.2.2.2.2.2.2.2.2.2.2.1 i i j1 j2 y y hy1.1.1 hy1.1.1
        ⟨by rw [(hAtA.2.2.1 i).1]; exact (hf.2.2.2.1.1 i).2 hy1.1.1, (hAtA.2.2.1 i).2 _ ((hf.2.2.2.1.1 i).2 hy1.1.1)⟩
        hj1.1 hj2_f
      have hA1 : A.c i i y = 1 := hA.1.2.1.1.2.1 i y ((hf.2.2.2.1.1 i).2 hy1.1.1)
      have hAa1 : A.a i i y = 0 := hA.2.2.2.1.2.1 i y ((hf.2.2.2.1.1 i).2 hy1.1.1)
      dsimp only at hCf_12
      rw [hA1, mul_one, hAa1, mul_zero, zero_add] at hCf_12
      -- Combine!
      have hf'u_ne : f'.unit j2 i3 yB2 ≠ 0 := (hf'.2.2.2.2.2.2.2.2.2.2.1 j2 yB2 i3 hj2.2 hi3_f').1
      have hg'u_ne : g'.unit k1 j2 yD1 ≠ 0 := (hg'.2.2.2.2.2.2.2.2.2.2.1 k1 yD1 j2 hk1.2.1 hj2.1).1
      have hgu_ne : g.unit j1 k1 yB1 ≠ 0 := (hg.2.2.2.2.2.2.2.2.2.2.1 j1 yB1 k1 hj1.2 hk1_g).1
      have hBc_ne : B.c j1 j2 yB1 ≠ 0 := by
        intro h0
        have h1 := hB.1.2.1.1.2.2 j1 j2 j1 yB1 hSB12.1 (hAtB.2.2.2.2.1 _ _ hSB12.1)
        rw [h0, mul_zero, hB.1.2.1.1.2.1 j1 yB1 ((hg.2.2.2.1.1 j1).2 hj1.2)] at h1; exact one_ne_zero h1.symm
      have hcomp_us : comp.unit i i3 y = f'.unit j2 i3 yB2 * g'.unit k1 j2 yD1 * (g.unit j1 k1 yB1 * f.unit i j1 y) ∧
          comp.shift i i3 y = (f'.unit j2 i3 yB2 * g'.unit k1 j2 yD1)⁻¹ *
            ((g.unit j1 k1 yB1)⁻¹ * f.shift i j1 y + g.shift j1 k1 yB1) +
            ((f'.unit j2 i3 yB2)⁻¹ * g'.shift k1 j2 yD1 + f'.shift j2 i3 yB2) := by
        have h1 : comp.unit i i3 y = g'f'.unit k1 i3 yD1 * fg.unit i k1 y := by
          dsimp only [comp, h4CompAffHom]; rw [dite_eq_left hEx_comp]
        have h2 : comp.shift i i3 y = (g'f'.unit k1 i3 yD1)⁻¹ * fg.shift i k1 y + g'f'.shift k1 i3 yD1 := by
          dsimp only [comp, h4CompAffHom]; rw [dite_eq_left hEx_comp]
        have h3 : fg.unit i k1 y = g.unit j1 k1 yB1 * f.unit i j1 y := by
          dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx_fg]
        have h4 : fg.shift i k1 y = (g.unit j1 k1 yB1)⁻¹ * f.shift i j1 y + g.shift j1 k1 yB1 := by
          dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx_fg]
        have h5 : g'f'.unit k1 i3 yD1 = f'.unit j2 i3 yB2 * g'.unit k1 j2 yD1 := by
          dsimp only [g'f', h4CompAffHom]; rw [dite_eq_left hEx_g'f']
        have h6 : g'f'.shift k1 i3 yD1 = (f'.unit j2 i3 yB2)⁻¹ * g'.shift k1 j2 yD1 + f'.shift j2 i3 yB2 := by
          dsimp only [g'f', h4CompAffHom]; rw [dite_eq_left hEx_g'f']
        exact ⟨by rw [h1, h3, h5], by rw [h2, h4, h5, h6]⟩
      rw [hUS_ff'_j2.1, hUS_ff'_j2.2] at hUS_A
      rw [hcomp_us.1, hcomp_us.2]
      dsimp only [yB1] at hUS_B hBc_ne hgu_ne ⊢
      constructor
      · rw [hUS_A.1, hCf_12.1, hUS_B.1]; ring
      · rw [hUS_A.2, hCf_12.2, hUS_B.1, hUS_B.2]
        field_simp [hf'u_ne, hg'u_ne, hgu_ne, hBc_ne]; ring
  exact ⟨hb13, hb31, hCmp13, hCmp31,
    hGermInv hC1 hC2 hC3 hb12 hb21 hb23 hb32 hCmp12 hCmp21 hCmp23 hCmp32 hCmp13 hCmp31 hMaps13 hMaps31 hInv1 hInv2b,
    hGermInv hC3 hC2 hC1 hb32 hb23 hb21 hb12 hCmp32 hCmp23 hCmp21 hCmp12 hCmp31 hCmp13 hMaps31 hMaps13 hInv3 hInv2a⟩


theorem S_h_4c1a_cal_restrict_and_comp_v1_v1 : T_h_4c1a_cal_restrict_and_comp_v1 :=
  ⟨fun _ _ _ _ C ref U' hC hOU' hSubU' hCov0 => h4c1_atlas_restrict_open C ref U' hC hOU' hSubU' hCov0,
   fun _ _ _ _ _ _ _ _ _ _ _ _ hAt hOW hx0 hQ_hol hKz hKB hBU hAv =>
     h4c1_atlas_avoid_compact_nbhd hAt hOW hx0 _ _ hQ_hol hKz hKB hBU hAv,
   fun _ _ _ _ _ _ _ _ _ _ _ hC1 hC2 hC3 hb12 hb21 hb23 hb32 h12 h21 h23 h32 hi1 hi2a hi2b hi3 =>
     h4c1_comp_comparison hC1 hC2 hC3 hb12 hb21 hb23 hb32 h12 h21 h23 h32 hi1 hi2a hi2b hi3⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
