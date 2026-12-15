module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_moving_sky_clock_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h4c2c_exact_cal_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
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


private lemma h4c2c_exact_cal_p1p1Coord_self (σ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord σ σ q = q := by
  simp [p1p1Coord, p1FactorCoord]


private lemma h4c2c_exact_cal_p1p1Coord_inv (σ τ : P1P1Chart) (q : ℂ × ℂ)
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


private lemma h4c2c_exact_cal_p1p1Coord_comp (σ τ γ : P1P1Chart) (q : ℂ × ℂ)
    (_h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (_h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    p1p1Coord τ γ (p1p1Coord σ τ q) = p1p1Coord σ γ q := by
  ext <;> dsimp only [p1p1Coord, p1FactorCoord]
  · cases hσ : σ.1 <;> cases hτ : τ.1 <;> cases hγ : γ.1 <;> simp [inv_inv]
  · cases hσ : σ.2 <;> cases hτ : τ.2 <;> cases hγ : γ.2 <;> simp [inv_inv]


private lemma h4c2c_exact_cal_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩


private lemma h4c2c_exact_cal_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {u u' : Bool} {x x' : ℂ}, P1Same u x u' x' → P1Same u' x' u x := by
    intro u u' x x' h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, inv_ne_zero hx, (inv_inv x).symm⟩
  exact ⟨hs h.1, hs h.2⟩


private lemma h4c2c_exact_cal_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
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


private lemma h4c2c_exact_cal_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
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


private lemma h4c2c_exact_cal_p1Phase_ne_zero (b : Bool) : h4P1Phase b ≠ 0 := by
  cases b <;> simp [h4P1Phase, Complex.I_ne_zero]


private lemma h4c2c_exact_cal_rootTrans_self (σ : P1P1Chart) (q : ℂ × ℂ) :
    h4P1RootTrans σ σ q = 1 := by
  simp [h4P1RootTrans]


private lemma h4c2c_exact_cal_rootTrans_ne_zero (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    h4P1RootTrans σ τ q ≠ 0 := by
  unfold h4P1RootTrans
  refine mul_ne_zero ?_ ?_
  · split_ifs with h
    · exact one_ne_zero
    · exact mul_ne_zero (div_ne_zero (h4c2c_exact_cal_p1Phase_ne_zero _) (h4c2c_exact_cal_p1Phase_ne_zero _)) (inv_ne_zero (h1 h))
  · split_ifs with h
    · exact one_ne_zero
    · exact mul_ne_zero (div_ne_zero (h4c2c_exact_cal_p1Phase_ne_zero _) (h4c2c_exact_cal_p1Phase_ne_zero _)) (inv_ne_zero (h2 h))


private lemma h4c2c_exact_cal_rootTrans_cocycle (σ τ γ : P1P1Chart) (q : ℂ × ℂ)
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


private lemma h4c2c_exact_cal_rootTrans_sq_det (σ τ : P1P1Chart) (q : H3ModQ)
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


private lemma h4c2c_exact_cal_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩


private lemma h4c2c_exact_cal_atlas_inChart_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') a := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c2c_exact_cal_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).1


private lemma h4c2c_exact_cal_atlasCoord_diffAt {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi (f y') a) y := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c2c_exact_cal_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  have hcomp : DifferentiableAt ℂ (fun y' => phi j a (atlasCoord phi (f y') j)) y :=
    ((hAt.2.2.2.1 j a).differentiableAt ((hAt.2.1 j a).1.mem_nhds hj_ja)).comp y hj_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).2.symm


private lemma h4c2c_exact_cal_atlas_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩


private lemma h4c2c_exact_cal_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

/-- Open-subchart restriction of a calibrated affine object `C` along `ref : κ → ι` and open
subsets `U' a ⊆ C.U (ref a)` covering `C.Q 0` (and optionally also `C.Q x2`). -/


private theorem h4c2c_calibrated_restrict_exact {Lam : ℂ} {ι κ : Type} [Nonempty κ]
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
        (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C') ∧
      h_to.Vtgt = U' ∧ h_from.Vsrc = U' ∧
      h_to.fInv = (fun p => (ref p.1, p.2)) ∧ h_from.f = (fun p => (ref p.1, p.2)) ∧
      h_from.Vtgt = h_to.Vsrc ∧ h_from.fInv = h_to.f ∧
      (∀ a i y, h_from.unit a i y = C.c (ref a) i y ∧ h_from.shift a i y = C.a (ref a) i y) := by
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
        have hov := h4c2c_exact_cal_atlas_in_overlap hAt ha0.1 hIn
        exact ⟨hov.1, ha0.2, by rw [hov.2]; exact hMem⟩
    have hSame : ∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z) := by
      intro a hIn
      have hC_in := (hIff a).mp hIn
      have hCoord : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) := by
        rw [hQeq]; dsimp only [atlasCoord, C']
        exact (h4c2c_exact_cal_atlas_in_overlap hAt ha0.1 hC_in.1).2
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
        have hIn_ev := h4c2c_exact_cal_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (0, w)) ⟨hW_open_sub h0_W_open, trivial⟩ haIn
        have hDiff := h4c2c_exact_cal_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) (y := (0, w)) ⟨hW_open_sub h0_W_open, trivial⟩ haIn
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
    obtain ⟨ab1', ab2', w, hw1, hw2, hSame_p1⟩ := h4c2c_exact_cal_p1p1_unit_rep ab1 ab2 z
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
    have hIn_ev := h4c2c_exact_cal_atlas_inChart_open hAt (hQ_hol ab1 ab2) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ haIn
    have hDiff := h4c2c_exact_cal_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ haIn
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
    have hIn_ev := h4c2c_exact_cal_atlas_inChart_open hAt' (hQ'_hol ab1 ab2) (y := (x, z)) ⟨hx, trivial⟩ hIn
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
        exact h4c2c_exact_cal_atlas_same_trans hAt (h4c2c_exact_cal_atlas_same_trans hAt (h4c2c_exact_cal_atlas_same_symm hAt hS1) hS12) hS2
      · intro hS
        have hres := h4c2c_exact_cal_atlas_same_trans hAt (h4c2c_exact_cal_atlas_same_trans hAt hS1 hS) (h4c2c_exact_cal_atlas_same_symm hAt hS2)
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
      have h0j := (h4c2c_exact_cal_atlas_in_overlap hAt hIn0 hIn).1
      have hCoordEq : (fun x' => atlasCoord C.phi (C.Q x' a b z) j) =ᶠ[𝓝 x]
          (fun x' => C.phi (ref a0) j (atlasCoord C.phi (C.Q x' a b z) (ref a0))) := by
        have hIn0_ev := h4c2c_exact_cal_atlas_inChart_open hAt (hQ_hol a b) (y := (x, z)) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn0
        have hDiff0 := h4c2c_exact_cal_atlasCoord_diffAt hAt (hQ_hol a b) (y := (x, z)) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn0
        have hIn0_x := (continuous_id.prodMk continuous_const).continuousAt.eventually hIn0_ev
        have hMem_x := ((continuous_id.prodMk continuous_const).continuousAt.eventually
          (hDiff0.continuousAt.preimage_mem_nhds ((hAt.2.1 (ref a0) j).1.mem_nhds h0j)))
        filter_upwards [hIn0_x, hMem_x] with x' hx1 hx2
        exact (hAt.2.2.2.2.2.2.1 (C.Q x' a b z).1 (ref a0) j (C.Q x' a b z).2 hx1 hx2).2.symm
      have hDiff0_x : DifferentiableAt ℂ (fun x' => atlasCoord C.phi (C.Q x' a b z) (ref a0)) x :=
        (h4c2c_exact_cal_atlasCoord_diffAt hAt (hQ_hol a b) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn0).comp x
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
        have hov_i0 := h4c2c_exact_cal_atlas_in_overlap hAt hi_in ha0.1
        have h0j := (h4c2c_exact_cal_atlas_in_overlap hAt ha0.1 hInj).1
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
            (h4c2c_exact_cal_atlas_inChart_open hAt' (hQ'_hol a b) ⟨hx, trivial⟩ hiIn')
          have hIn_j_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
            (h4c2c_exact_cal_atlas_inChart_open hAt (hQ_hol a b) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hz)
          have hDiff_i : DifferentiableAt ℂ (fun z' => atlasCoord C.phi (C.Q x a b z') (ref i)) z :=
            (h4c2c_exact_cal_atlasCoord_diffAt hAt (hQ_hol a b) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hiIn).comp z
              ((differentiableAt_const x).prodMk differentiableAt_id)
          have hij : atlasCoord C.phi (C.Q x a b z) (ref i) ∈ C.O (ref i) j :=
            (h4c2c_exact_cal_atlas_in_overlap hAt hiIn hz).1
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
          have hov_ki := h4c2c_exact_cal_atlas_in_overlap hAt (hQ'_coord_eq x hx a b z k hkIn).1 hi
          have hij := (h4c2c_exact_cal_atlas_in_overlap hAt hi hj).1
          have hcoc := hCon.1.2.2 (ref k) i j _ hov_ki.1 (by rwa [hov_ki.2])
          rw [hov_ki.2] at hcoc; rw [hcoc]
        · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x false b z (hW_cov x hx false b z)).1
          have hS := hSx.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          have hkIn2 : AtlasInChart C'.O (C'.Q x true b (z.1⁻¹, z.2)) k := by
            have hS' := (hSame'_iff false b z true b (z.1⁻¹, z.2)).mpr hS
            have hS'i := h4c2c_exact_cal_atlas_same_symm hAt' hS'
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
            have hS'i := h4c2c_exact_cal_atlas_same_symm hAt' hS'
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
        h4c2c_exact_cal_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ haIn
      have hDiff_i : DifferentiableAt ℂ Fi (x, z) :=
        h4c2c_exact_cal_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn
      have hov_ai := h4c2c_exact_cal_atlas_in_overlap hAt haIn hIn
      have hov_ia := h4c2c_exact_cal_atlas_in_overlap hAt hIn haIn
      have hIn_a_ev := h4c2c_exact_cal_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ haIn
      have hIn_i_ev := h4c2c_exact_cal_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨hW_open_sub (hW_cov_sub hx).1, trivial⟩ hIn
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
        have hov := h4c2c_exact_cal_atlas_in_overlap hAt (p := (i, y)) ha0.1 h1
        dsimp only [atlasCoord] at hov
        exact ⟨hov.1, ha0.2, by rw [hov.2]; exact h2⟩
    refine ⟨hIff, fun a hIn => ?_, by rw [hfeq]; exact ⟨ha0.1, rfl⟩, by rw [hfeq]; exact ha0.2⟩
    have h1 := ((hIff a).mp hIn).1
    rw [hfeq]; dsimp only [atlasCoord, C']
    exact (h4c2c_exact_cal_atlas_in_overlap hAt (p := (i, y)) ha0.1 h1).2
  have hMap_to : IsAtlasMapOn C.O C.phi C'.O C'.phi Vsrc_to f_to := by
    refine ⟨fun p q hp hq hS => ?_, fun p hp => ?_⟩
    · have hpC := hf_to_char p.1 p.2 hp
      have hqC := hf_to_char q.1 q.2 hq
      have hS1 := h4c2c_exact_cal_atlas_same_trans hAt (h4c2c_exact_cal_atlas_same_symm hAt hpC.2.2.1)
        (h4c2c_exact_cal_atlas_same_trans hAt hS hqC.2.2.1)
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
        h4c2c_exact_cal_atlas_same_trans hAt hSp hC0.2.2.1, hSq⟩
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
      exact ⟨(ref a, y), hSp, hyV, h4c2c_exact_cal_atlas_same_trans hAt' hSame_f hSq⟩
  have hMapsTo_from_iff : ∀ (q : κ × P9Pt) (p : ι × P9Pt),
      AtlasMapsTo C'.O C'.phi C.O C.phi U' (fun r => (ref r.1, r.2)) q p ↔
        ∃ a y, y ∈ U' a ∧ AtlasSame C.O C.phi p (ref a, y) ∧ AtlasSame C'.O C'.phi (a, y) q := by
    intro q p; constructor
    · rintro ⟨q0, hSq, hq0U, hSp⟩
      exact ⟨q0.1, q0.2, hq0U, h4c2c_exact_cal_atlas_same_symm hAt hSp, h4c2c_exact_cal_atlas_same_symm hAt' hSq⟩
    · rintro ⟨a, y, hyU, hSp, hSq⟩
      exact ⟨(a, y), h4c2c_exact_cal_atlas_same_symm hAt' hSq, hyU, h4c2c_exact_cal_atlas_same_symm hAt hSp⟩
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
        h4c2c_exact_cal_atlas_same_symm hAt ha0S, h4c2c_exact_cal_atlas_same_symm hAt' ⟨ha0In, rfl⟩⟩, ?_⟩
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
        h4c2c_exact_cal_atlas_same_symm hAt ha0S, h4c2c_exact_cal_atlas_same_symm hAt' ⟨ha0In, rfl⟩⟩, ?_⟩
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
        exact ⟨p0, hSp, hp0V.1, h4c2c_exact_cal_atlas_same_trans hAt (h4c2c_exact_cal_atlas_same_symm hAt hSp)
          (h4c2c_exact_cal_atlas_same_trans hAt hSr (h4c2c_exact_cal_atlas_same_trans hAt hSame_r hSq))⟩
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
          rw [hfeq, hCoord]; exact h4c2c_exact_cal_atlas_same_symm hAt ⟨hIn_p, rfl⟩
        exact ⟨p0, hSp, ⟨hp0V, hEx⟩, h4c2c_exact_cal_atlas_same_trans hAt hSame_fp
          (h4c2c_exact_cal_atlas_same_trans hAt (h4c2c_exact_cal_atlas_same_symm hAt hSp) (h4c2c_exact_cal_atlas_same_trans hAt hSr hSq))⟩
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
          h4c2c_exact_cal_atlas_same_trans hAt (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame C.O C.phi (ref r0.1, r0.2) (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)) hC0.2.2.1
        have hSame_r : AtlasSame C'.O C'.phi r0
            (f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)) :=
          ⟨⟨hSame_C.1, hr0V.1, by rw [hSame_C.2]; exact hC0.2.2.2⟩, hSame_C.2⟩
        exact ⟨p0, hSp, hp0U, h4c2c_exact_cal_atlas_same_trans hAt' (h4c2c_exact_cal_atlas_same_symm hAt' hSp)
          (h4c2c_exact_cal_atlas_same_trans hAt' hSr (h4c2c_exact_cal_atlas_same_trans hAt' hSame_r hSq))⟩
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
          h4c2c_exact_cal_atlas_same_trans hAt (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame C.O C.phi (ref p0.1, p0.2) (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose)) hC0.2.2.1
        have hSame_fp : AtlasSame C'.O C'.phi ((h4CompAffHom C h_from h_to).f p0) p0 := by
          rw [hfeq]; exact h4c2c_exact_cal_atlas_same_symm hAt' ⟨⟨hSame_C.1, hp0U, by rw [hSame_C.2]; exact hC0.2.2.2⟩, hSame_C.2⟩
        exact ⟨p0, hSp, ⟨hp0U, hEx⟩, h4c2c_exact_cal_atlas_same_trans hAt' hSame_fp
          (h4c2c_exact_cal_atlas_same_trans hAt' (h4c2c_exact_cal_atlas_same_symm hAt' hSp) (h4c2c_exact_cal_atlas_same_trans hAt' hSr hSq))⟩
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
    hCmp_to, hCmp_from, hGerm_C, hGerm_C', rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

private lemma h4c2c_exact_op_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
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

private lemma h4c2c_exact_op_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma h4c2c_exact_op_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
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

private lemma h4c2c_exact_op_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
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

private lemma h4c2c_exact_op_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private lemma h4c2c_exact_op_atlas_inChart_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') a := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c2c_exact_op_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).1

private lemma h4c2c_exact_op_atlasCoord_diffAt {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi (f y') a) y := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c2c_exact_op_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  have hcomp : DifferentiableAt ℂ (fun y' => phi j a (atlasCoord phi (f y') j)) y :=
    ((hAt.2.2.2.1 j a).differentiableAt ((hAt.2.1 j a).1.mem_nhds hj_ja)).comp y hj_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).2.symm

private lemma h4c2c_exact_op_atlas_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩

private lemma h4c2c_exact_op_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

private lemma h4c2c_exact_op_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4c2c_exact_op_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2c_exact_op_phaseToContact_symplect (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (f1PhaseToContact q) ≠ 0) :
    f1PhaseToContact (f1ContactSymplect phi c q) = phi (f1PhaseToContact q) := by
  have ht : (c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact h4c2c_exact_op_phaseToContact_contactToPhase _ ht

private lemma h4c2c_exact_op_symplect_conic (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} {lam : ℂ} (hlam : lam ≠ 0) :
    f1ContactSymplect phi c (q.1, lam • q.2) =
      ((f1ContactSymplect phi c q).1, lam • (f1ContactSymplect phi c q).2) := by
  dsimp only [f1ContactSymplect]
  rw [h4c2c_exact_op_phaseToContact_conic hlam]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [f1ContactToPhase] <;> ring

private lemma h4c2c_exact_op_phaseToContact_continuousOn :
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

private lemma h4c2c_exact_op_symplect_continuousOn {U : Set F1PhasePt} {V : Set P9Pt}
    {phi : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hU : U ⊆ f1ConicSector) (hMap : Set.MapsTo f1PhaseToContact U V)
    (hphi : ContinuousOn phi V) (hc : ContinuousOn c V)
    (hcnz : ∀ y ∈ V, c y ≠ 0) :
    ContinuousOn (f1ContactSymplect phi c) U := by
  have hP : ContinuousOn f1PhaseToContact U := h4c2c_exact_op_phaseToContact_continuousOn.mono hU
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

/-- Restrict an operator object to the specified finite family of open subcharts.
The comparisons retain the given chart family, and its moving sky whenever that family
covers the moving point in the module patches. -/
private theorem h4c2c_restrict_chosen_charts {Lam : ℂ} {ι κ : Type} [Fintype κ] [Nonempty κ]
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
      (∀ a, O'.UOp a = {q ∈ O.UOp (ref a) | f1PhaseToContact q ∈ U' a}) ∧
      (∀ a b, O'.phiY a b = O.phiY (ref a) (ref b) ∧ O'.cY a b = O.cY (ref a) (ref b) ∧
        O'.u1Shift a b = O.u1Shift (ref a) (ref b)) ∧
      h_to.base = id ∧ h_from.base = id ∧
      (∀ i, h_to.Vsrc i = {y ∈ O.UY i | ∃ a : κ, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ U' a}) ∧
      (∀ i a y, h_to.unit i a y = O.cY i (ref a) y ∧ h_to.shift i a y = O.u1Shift i (ref a) y) ∧
      (∀ (p : ι × P9Pt) (q : κ × P9Pt),
        AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f p q ↔
          ∃ a y, y ∈ U' a ∧ AtlasSame O.OY O.phiY p (ref a, y) ∧ AtlasSame O'.OY O'.phiY (a, y) q) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
        (h4CompAffHom (opToCalibratedAffine O') h_to h_from)
        (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O') (opToCalibratedAffine O')
        (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
        (idCalibratedAffineHom (opToCalibratedAffine O')) ∧
      h_to.Vtgt = U' ∧ h_from.Vsrc = U' ∧
      h_to.fInv = (fun p => (ref p.1, p.2)) ∧ h_from.f = (fun p => (ref p.1, p.2)) ∧
      h_from.Vtgt = h_to.Vsrc ∧ h_from.fInv = h_to.f ∧
      (∀ a i y, h_from.unit a i y = O.cY (ref a) i y ∧ h_from.shift a i y = O.u1Shift (ref a) i y) ∧
      (∀ x, O'.coneFrame x = O.coneFrame x ∧ O'.coneLocSys x = O.coneLocSys x) ∧
      (∀ x2 : MPt, h4HasLocalSkyModuleDataV1 O x2 →
        (∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O x) →
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
          let τ := O.modPatch (ref a)
          (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
          atlasCoord O.phiY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a) →
        h4HasLocalSkyModuleDataV1 O' x2 ∧
        h4IsOpRefinementNear O O' ref x2 ∧
        (∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O' x) ∧
      (∀ᶠ x in 𝓝 x2, h4HasOrder0SymbolLawAt O x → h4HasOrder0SymbolLawAt O' x) ∧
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
      (h4c2c_exact_op_p1p1Same_coord (ab1, ab2) τ z hne1 hne2)
    have hc := hAt.2.2.2.2.2.2.1 _ _ (ref a) _ hSame.1 (by rw [hSame.2]; exact hIn)
    exact ⟨a, hc.1, by dsimp only [atlasCoord]; rw [← hc.2, hSame.2]; exact hMem⟩
  obtain ⟨C', h_to, h_from, W_cov, hC', _, hU'_eq, hO'_eq0, hPhi'_eq0, hAlpha'_eq0, hc'_eq0, ha'_eq0,
    htau'_eq, he0', hbeta0', hW_cov_nhds, hW_cov_open, hW_cov_Q, hQ'_pt,
    hto_b, hfrom_b, hto_Vsrc, hto_us, hto_maps, hCmp_to, hCmp_from, hGerm_O, hGerm_O',
    hToTarget, hFromSource, hToInverse, hFromForward, hFromTarget, hFromInverse, hFromAffine⟩ :=
    h4c2c_calibrated_restrict_exact (opToCalibratedAffine O) ref U' hCal hOU' hSubU' hCov0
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
    (h4c2c_exact_op_phaseToContact_continuousOn.mono (hU_sec (ref a)).1).isOpen_inter_preimage (hSQ.1 (ref a)).1 (hOU' a)
  have hUOp'_conic : ∀ a, f1IsConic (UOp' a) := fun a q hq c hc =>
    ⟨(hSQ.1 (ref a)).2 q hq.1 c hc, by rw [h4c2c_exact_op_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp'_open : ∀ a b, IsOpen (OOp' a b) := fun a b =>
    (h4c2c_exact_op_phaseToContact_continuousOn.mono ((hSQ.2.1 (ref a) (ref b)).2.2.trans (hU_sec (ref a)).1)).isOpen_inter_preimage
      (hSQ.2.1 (ref a) (ref b)).1 (hAt'.2.1 a b).1
  have hOOp'_conic : ∀ a b, f1IsConic (OOp' a b) := fun a b q hq c hc =>
    ⟨(hSQ.2.1 (ref a) (ref b)).2.1 q hq.1 c hc, by rw [h4c2c_exact_op_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp'_sub : ∀ a b, OOp' a b ⊆ UOp' a := fun a b q hq =>
    ⟨(hSQ.2.1 (ref a) (ref b)).2.2 hq.1, by rw [← hU'_eq]; exact (hAt'.2.1 a b).2 hq.2⟩
  have hOOp'_sym : ∀ a b, Set.MapsTo (f1ContactSymplect (C'.phi a b) (C'.c a b)) (OOp' a b) (OOp' b a) := by
    intro a b q hq
    rw [hPhi'_eq, hc'_eq]
    have hqSec : q ∈ f1ConicSector := (hU_sec (ref a)).1 ((hSQ.2.1 (ref a) (ref b)).2.2 hq.1)
    have hqO : f1PhaseToContact q ∈ O.OY (ref a) (ref b) := (hO_sym (ref a) (ref b)).1 hq.1
    refine ⟨(hO_sym (ref a) (ref b)).2 hq.1, ?_⟩
    rw [h4c2c_exact_op_phaseToContact_symplect _ _ hqSec (hc_ne _ _ _ hqO), ← hPhi'_eq a b]
    exact hAt'.2.2.2.2.1 a b hq.2
  have hSym_cont : ∀ a b, ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b)) (OOp' a b) := by
    intro a b; rw [hPhi'_eq, hc'_eq]
    exact h4c2c_exact_op_symplect_continuousOn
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
     by rw [h4c2c_exact_op_symplect_conic _ _ hlam]; exact hOOp'_conic b c _ hq.2.2.1 lam hlam,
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
     by rw [h4c2c_exact_op_symplect_conic _ _ hlam]; exact hO3Op'_conic b c d _ hq.2.2.2.2 lam hlam⟩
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
        (h4c2c_exact_op_p1p1Same_coord (ab1, ab2) τ z hne1 hne2)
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
        (h4c2c_exact_op_atlas_inChart_open hAt (hQ_hol_x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2) (y := (x, q)) ⟨hxW, trivial⟩ hInO.1)
      have hDiff := (h4c2c_exact_op_atlasCoord_diffAt hAt (hQ_hol_x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2) (y := (x, q)) ⟨hxW, trivial⟩ hInO.1).comp q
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
          by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ hpt.1, hC.2]; exact hMemU'⟩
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
          have hIn_ev := hCont_q.eventually (h4c2c_exact_op_atlas_inChart_open hAt (hQ_hol_x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2) (y := (x, pt0.1)) ⟨hxW, trivial⟩ hInO.1)
          have hDiff := h4c2c_exact_op_atlasCoord_diffAt hAt (hQ_hol_x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2) (y := (x, pt0.1)) ⟨hxW, trivial⟩ hInO.1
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
          rw [hφ_std, h4c2c_exact_op_phaseToContact_contactToPhase _ ht'_ne]
          have hq2 : (h3BaseQ pt_std 0, h3BaseQ pt_std 1) = pt0.1 := rfl
          rw [hq2]; exact hInO.2
        have hCont_p2c : ContinuousAt (fun w => f1PhaseToContact (φ_st w)) pt_std :=
          (h4c2c_exact_op_phaseToContact_continuousOn.continuousAt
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
          dsimp only [wn] at hMem; rw [hHom, h4c2c_exact_op_phaseToContact_conic (inv_ne_zero hp0)] at hMem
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
        have hIn_ev := hCont_p1.eventually (h4c2c_exact_op_atlas_inChart_open hAt (hQ_hol_x τ.1 τ.2) (y := (x0, p1p1Coord (ab1, ab2) τ w)) ⟨hx0W, trivial⟩ hIn)
        have hDiff := h4c2c_exact_op_atlasCoord_diffAt hAt (hQ_hol_x τ.1 τ.2) (y := (x0, p1p1Coord (ab1, ab2) τ w)) ⟨hx0W, trivial⟩ hIn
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
    obtain ⟨ab1', ab2', w, hw1, hw2, hSame_p1⟩ := h4c2c_exact_op_p1p1_unit_rep ab1 ab2 z
    have hwD : w ∈ D1 := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw1,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hw2⟩
    obtain ⟨a, hne1', hne2', hIn', hMem'⟩ := hδc_cov ab1' ab2' x (Metric.ball_subset_ball (hδ_le ab1' ab2') hx) w hwD
    let τ := O.modPatch (ref a)
    have hSame_τ := h4c2c_exact_op_p1p1Same_trans hSame_p1 (h4c2c_exact_op_p1p1Same_coord (ab1', ab2') τ w hne1' hne2')
    obtain ⟨hne1, hne2, hCoordEq⟩ := h4c2c_exact_op_p1p1Same_eq_coord (σ := (ab1, ab2)) (τ := τ) hSame_τ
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
      fun a b ha hb => h4c2c_exact_op_atlas_in_overlap hAt' ha hb
    have hInOOp : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ OOp' a b := by
      intro a b ha hb
      have hEa := hEqC a ha; have hEb := hEqC b hb
      exact ⟨by rw [hEa.2.1]; exact hxO.2.1 (ref a) (ref b) hEa.1 hEb.1,
        by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht]; exact (hOvC a b ha hb).1⟩
    have hInO3 : ∀ a b c, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasInChart C'.O (C'.Q x ab1 ab2 z) b → AtlasInChart C'.O (C'.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ O3Op' a b c := by
      intro a b c ha hb hc
      have hEa := hEqC a ha; have hEb := hEqC b hb; have hEc := hEqC c hc
      have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
        dsimp only [f1ContactSymplect]
        rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
      have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
        have h1 := (hOvC a b ha hb).1; rw [hO'_eq] at h1
        rw [hc'_eq]; exact hc_ne (ref a) (ref b) _ h1.1
      have ht' : (C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hcnz) ht
      have hxO' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht'
      refine ⟨by rw [hEa.2.1]; exact hxO.2.2.1 (ref a) (ref b) (ref c) hEa.1 hEb.1 hEc.1,
        hInOOp a b ha hb, ?_, hInOOp a c ha hc⟩
      rw [hSym_eq]
      exact ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
        by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩
    refine ⟨fun a ha => ⟨by rw [(hEqC a ha).2.1]; exact hxO.1 (ref a) (hEqC a ha).1,
        by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht]; exact (hEqC a ha).2.2⟩,
      hInOOp, hInO3, fun a b c d ha hb hc hd => ?_⟩
    have hEa := hEqC a ha; have hEb := hEqC b hb; have hEc := hEqC c hc; have hEd := hEqC d hd
    have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
          ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
      dsimp only [f1ContactSymplect]
      rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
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
        by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht']; exact (hOvC u v hu hv).1⟩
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
      rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht', (hOvC b c hb hc).2]; rfl
    refine ⟨by rw [hEb.2.1]; exact hxO'.2.2.1 (ref b) (ref c) (ref d) hEb.1 hEc.1 hEd.1,
      hInOOp' b c hb hc, ?_, hInOOp' b d hb hd⟩
    rw [hSym_bc]
    exact ⟨by rw [hEc.2.1]; exact hxO''.2.1 (ref c) (ref d) hEc.1 hEd.1,
      by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht'']; exact (hOvC c d hc hd).1⟩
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
  -- Transport the moving sky on the same chosen charts.
  have hMoveSkyClock : ∀ x2 : MPt, h4HasLocalSkyModuleDataV1 O x2 →
      (∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O x) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
        let τ := O.modPatch (ref a)
        (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
        atlasCoord O.phiY (O.Q x2 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a) →
      h4HasLocalSkyModuleDataV1 O' x2 ∧
      h4IsOpRefinementNear O O' ref x2 ∧
      (∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O' x) ∧
      (∀ᶠ x in 𝓝 x2, h4HasOrder0SymbolLawAt O x → h4HasOrder0SymbolLawAt O' x) ∧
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
    intro x2 ⟨W,hW,hWO,hHol,hAtW⟩ hClock hP2
    obtain ⟨K,hK,hKO,hxK⟩ := mem_nhds_iff.mp hClock
    let W2 := W ∩ K
    have hW2_nhds : W2 ∈ 𝓝 x2 := inter_mem hW (hKO.mem_nhds hxK)
    have hW2_is : IsOpen W2 := hWO.inter hKO
    have hQ2_hol : ∀ a b, IsAtlasHolOn O.OY O.phiY (W2 ×ˢ Set.univ)
        (fun p : MPt × (ℂ × ℂ) => O.Q p.1 a b p.2) :=
      fun a b p hp => hHol a b p ⟨hp.1.1,hp.2⟩
    have hW2_at (x : MPt) (hx : x ∈ W2) :=
      And.intro (hAtW x hx.1).1 (And.intro (hK hx.2) (hAtW x hx.1).2)
    obtain ⟨Wp2, hWp2_nhds, hWp2_is, hWp2_sub, hWp2⟩ := hPatch_nbhd x2 W2 hW2_is
      (mem_of_mem_nhds hW2_nhds) hQ2_hol (fun x hx => (hW2_at x hx).1) hP2
    have hCov2_U' : ∀ x ∈ Wp2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
        AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) ∈ U' a := by
      intro x hx ab1 ab2 z
      obtain ⟨a, hne1, hne2, hIn, hMem⟩ := hWp2 x hx ab1 ab2 z
      let τ := O.modPatch (ref a)
      have hSame := (hW2_at x (hWp2_sub hx)).1.1 ab1 ab2 z τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)
        (h4c2c_exact_op_p1p1Same_coord (ab1, ab2) τ z hne1 hne2)
      have hc := hAt.2.2.2.2.2.2.1 _ _ (ref a) _ hSame.1 (by rw [hSame.2]; exact hIn)
      exact ⟨a, hc.1, by dsimp only [atlasCoord]; rw [← hc.2, hSame.2]; exact hMem⟩
    have hQ2'_hol : ∀ ab1 ab2, IsAtlasHolOn C'.O C'.phi (Wp2 ×ˢ Set.univ)
        (fun y : MPt × (ℂ × ℂ) => C'.Q y.1 ab1 ab2 y.2) := by
      intro ab1 ab2 ⟨x, z⟩ ⟨hx, _⟩
      obtain ⟨a, haIn, haMem⟩ := hCov2_U' x hx ab1 ab2 z
      have hIn_ev := h4c2c_exact_op_atlas_inChart_open hAt (hQ2_hol ab1 ab2) (y := (x, z)) ⟨hWp2_sub hx, trivial⟩ haIn
      have hDiff := h4c2c_exact_op_atlasCoord_diffAt hAt (hQ2_hol ab1 ab2) (y := (x, z)) ⟨hWp2_sub hx, trivial⟩ haIn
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
      have hIn_ev := h4c2c_exact_op_atlas_inChart_open hAt' (hQ2'_hol ab1 ab2) (y := (x, z)) ⟨hx, trivial⟩ ha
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
        fun a b ha hb => h4c2c_exact_op_atlas_in_overlap hAt' ha hb
      have hInOOp : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ OOp' a b := by
        intro a b ha hb
        have hEa := hCoord2 x hx ab1 ab2 z a ha; have hEb := hCoord2 x hx ab1 ab2 z b hb
        exact ⟨by rw [hEa.2.1]; exact hxO.2.1 (ref a) (ref b) hEa.1 hEb.1,
          by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht]; exact (hOvC a b ha hb).1⟩
      have hInO3 : ∀ a b c, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
          AtlasInChart C'.O (C'.Q x ab1 ab2 z) b → AtlasInChart C'.O (C'.Q x ab1 ab2 z) c →
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ O3Op' a b c := by
        intro a b c ha hb hc
        have hEa := hCoord2 x hx ab1 ab2 z a ha; have hEb := hCoord2 x hx ab1 ab2 z b hb
        have hEc := hCoord2 x hx ab1 ab2 z c hc
        have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
            f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
              ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
          dsimp only [f1ContactSymplect]; rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
        have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
          have h1 := (hOvC a b ha hb).1; rw [hO'_eq] at h1
          rw [hc'_eq]; exact hc_ne (ref a) (ref b) _ h1.1
        have ht' : (C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hcnz) ht
        have hxO' := (hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z _ ht'
        refine ⟨by rw [hEa.2.1]; exact hxO.2.2.1 (ref a) (ref b) (ref c) hEa.1 hEb.1 hEc.1,
          hInOOp a b ha hb, ?_, hInOOp a c ha hc⟩
        rw [hSym_eq]
        exact ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
          by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩
      refine ⟨fun a ha => ⟨by rw [(hCoord2 x hx ab1 ab2 z a ha).2.1]; exact hxO.1 (ref a) (hCoord2 x hx ab1 ab2 z a ha).1,
          by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht]; exact (hCoord2 x hx ab1 ab2 z a ha).2.2⟩,
        hInOOp, hInO3, fun a b c d ha hb hc hd => ?_⟩
      have hEa := hCoord2 x hx ab1 ab2 z a ha; have hEb := hCoord2 x hx ab1 ab2 z b hb
      have hEc := hCoord2 x hx ab1 ab2 z c hc; have hEd := hCoord2 x hx ab1 ab2 z d hd
      have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
        dsimp only [f1ContactSymplect]; rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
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
        dsimp only [f1ContactSymplect]; rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht', (hOvC b c hb hc).2]; rfl
      refine ⟨by rw [hEa.2.1]; exact hxO.2.2.2 (ref a) (ref b) (ref c) (ref d) hEa.1 hEb.1 hEc.1 hEd.1,
        hInO3 a b c ha hb hc, hInO3 a c d ha hc hd, hInO3 a b d ha hb hd, ?_⟩
      rw [hSym_eq]
      refine ⟨by rw [hEb.2.1]; exact hxO'.2.2.1 (ref b) (ref c) (ref d) hEb.1 hEc.1 hEd.1,
        ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
         by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩,
        by rw [hSym_bc]; exact ⟨by rw [hEc.2.1]; exact hxO''.2.1 (ref c) (ref d) hEc.1 hEd.1,
          by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht'']; exact (hOvC c d hc hd).1⟩,
        ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref d) hEb.1 hEd.1,
         by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht']; exact (hOvC b d hb hd).1⟩⟩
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
            h4c2c_exact_op_atlas_same_trans hAt' (h4c2c_exact_op_atlas_same_symm hAt' ⟨ha1In, rfl⟩)
              (h4c2c_exact_op_atlas_same_trans hAt' hS' ⟨ha2In, rfl⟩)
          have hS12 : AtlasSame O.OY O.phiY (ref a1, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1)
              (ref a2, atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2) :=
            ⟨by have h1 := hS12'.1; rw [hO'_eq] at h1; exact h1.1, by rw [← hPhi'_eq]; exact hS12'.2⟩
          exact h4c2c_exact_op_atlas_same_trans hAt (h4c2c_exact_op_atlas_same_trans hAt (h4c2c_exact_op_atlas_same_symm hAt ha1S) hS12) ha2S
        · intro hS
          have hres := h4c2c_exact_op_atlas_same_trans hAt (h4c2c_exact_op_atlas_same_trans hAt ha1S hS) (h4c2c_exact_op_atlas_same_symm hAt ha2S)
          have hS12' : AtlasSame C'.O C'.phi (a1, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1)
              (a2, atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2) :=
            ⟨by rw [hO'_eq]; exact ⟨hres.1, h1U, by rw [hres.2]; exact h2U⟩, by rw [hPhi'_eq]; exact hres.2⟩
          exact h4c2c_exact_op_atlas_same_trans hAt'
            (⟨ha1In, rfl⟩ : AtlasSame C'.O C'.phi (C'.Q x ab1 ab2 z) (a1, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1))
            (h4c2c_exact_op_atlas_same_trans hAt' hS12' (h4c2c_exact_op_atlas_same_symm hAt'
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
        have h0j := (h4c2c_exact_op_atlas_in_overlap hAt hIn0 hIn).1
        have hIn0_ev := h4c2c_exact_op_atlas_inChart_open hAt (hQ2_hol a b) (y := (x, z)) ⟨hWp2_sub hx, trivial⟩ hIn0
        have hDiff0 := h4c2c_exact_op_atlasCoord_diffAt hAt (hQ2_hol a b) (y := (x, z)) ⟨hWp2_sub hx, trivial⟩ hIn0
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
          have hov_i0 := h4c2c_exact_op_atlas_in_overlap hAt (hCoord2 x hx a b z i hIni).1 ha0.1
          have hcoc := hCon.1.2.2 (ref i) (ref a0) j _ hov_i0.1 (by rw [hov_i0.2]; exact (h4c2c_exact_op_atlas_in_overlap hAt ha0.1 hInj).1)
          rw [hov_i0.2] at hcoc
          change O.cY (ref a0) j (atlasCoord O.phiY (O.Q x a b z) (ref a0)) * s a b z a0 = _
          rw [hs_tr, ← mul_assoc, hcoc]
        have hsC : IsSkyLineSection O.OY O.phiY O.cY (O.Q x) 0 0 sC := by
          refine ⟨fun a b j z hz => ?_, fun a b z i j hi hj => ?_,
            fun b z j hz h1 h2 => ?_, fun a z j hz h1 h2 => ?_⟩
          · obtain ⟨i, hiIn, hiMem⟩ := hCov2_U' x hx a b z
            have hiIn' : AtlasInChart C'.O (C'.Q x a b z) i := ((hQ'_pt x a b z (hCov2_U' x hx a b z)).2.1 i).mpr ⟨hiIn, hiMem⟩
            have hIn_i_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
              (h4c2c_exact_op_atlas_inChart_open hAt' (hQ2'_hol a b) ⟨hx, trivial⟩ hiIn')
            have hIn_j_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
              (h4c2c_exact_op_atlas_inChart_open hAt (hQ2_hol a b) ⟨hWp2_sub hx, trivial⟩ hz)
            have hDiff_i := (h4c2c_exact_op_atlasCoord_diffAt hAt (hQ2_hol a b) ⟨hWp2_sub hx, trivial⟩ hiIn).comp z
              ((differentiableAt_const x).prodMk differentiableAt_id)
            have hij := (h4c2c_exact_op_atlas_in_overlap hAt hiIn hz).1
            have hprod := (((hCon.1.1 (ref i) j).differentiableAt ((hAt.2.1 (ref i) j).1.mem_nhds hij)).comp z hDiff_i).mul
              ((hs.1 a b i).differentiableAt (Filter.mem_of_superset hIn_i_ev fun _ h => h))
            refine (hprod.congr_of_eventuallyEq ?_).differentiableWithinAt
            filter_upwards [hIn_i_ev, hIn_j_ev] with z' hz'i hz'j
            exact hsC_eq a b z' j i hz'j hz'i
          · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x a b z (hCov2_U' x hx a b z)).1
            rw [hsC_eq a b z j k hj hkIn, hsC_eq a b z i k hi hkIn, ← mul_assoc]
            have hov_ki := h4c2c_exact_op_atlas_in_overlap hAt (hCoord2 x hx a b z k hkIn).1 hi
            have hcoc := hCon.1.2.2 (ref k) i j _ hov_ki.1 (by rw [hov_ki.2]; exact (h4c2c_exact_op_atlas_in_overlap hAt hi hj).1)
            rw [hov_ki.2] at hcoc; rw [hcoc]
          · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x false b z (hCov2_U' x hx false b z)).1
            have hS := hSx.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
            have hkIn2 : AtlasInChart C'.O (C'.Q x true b (z.1⁻¹, z.2)) k := by
              have hS'i := h4c2c_exact_op_atlas_same_symm hAt' ((hSame'_iff false b z true b (z.1⁻¹, z.2)).mpr hS)
              exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
            rw [hsC_eq false b z j k h1 hkIn, hsC_eq true b (z.1⁻¹, z.2) j k h2 hkIn2]
            have hCoordEq : atlasCoord O.phiY (O.Q x false b z) (ref k) = atlasCoord O.phiY (O.Q x true b (z.1⁻¹, z.2)) (ref k) := by
              have hc := (hAt.2.2.2.2.2.2.1 _ _ (ref k) _ hS.1 (by rw [hS.2]; exact (hCoord2 x hx true b _ k hkIn2).1)).2
              rw [hS.2] at hc; exact hc.symm
            rw [hCoordEq, hs.2.2.1 b z k hz hkIn hkIn2]; simp
          · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x a false z (hCov2_U' x hx a false z)).1
            have hS := hSx.1 a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩
            have hkIn2 : AtlasInChart C'.O (C'.Q x a true (z.1, z.2⁻¹)) k := by
              have hS'i := h4c2c_exact_op_atlas_same_symm hAt' ((hSame'_iff a false z a true (z.1, z.2⁻¹)).mpr hS)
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
    let transferModule (x : MPt) (hx : x ∈ Wp2) := hModAt_transfer x W2 hW2_is (hWp2_sub hx) hQ2_hol (hW2_at x (hWp2_sub hx)).1
        (hW2_at x (hWp2_sub hx)).2.2.2
        (fun ab1 ab2 z t ht => ⟨((hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z t ht).1,
          ((hW2_at x (hWp2_sub hx)).2.2.1 ab1 ab2 z t ht).2.1⟩)
        (hWp2 x hx)
    have hLoc2' : h4HasLocalSkyModuleDataV1 O' x2 := by
      refine ⟨Wp2, hWp2_nhds, hWp2_is, hQ2'_hol, fun x hx => ?_⟩
      have hT := transferModule x hx
      exact ⟨hSky2' x hx,hPhase2 x hx,hT.1⟩
    have hClock2' : ∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O' x := by
      filter_upwards [hWp2_nhds] with x hx
      intro ab1 ab2 z a b ha hb
      dsimp only [O']; rw [htau'_eq, htau'_eq, hc'_eq, ha'_eq, (hCoord2 x hx ab1 ab2 z a ha).2.1]
      exact (hW2_at x (hWp2_sub hx)).2.1 ab1 ab2 z (ref a) (ref b) (hCoord2 x hx ab1 ab2 z a ha).1
        (hCoord2 x hx ab1 ab2 z b hb).1
    have hRef2' : h4IsOpRefinementNear O O' ref x2 := by
      filter_upwards [hWp2_nhds] with x hx
      have hT := transferModule x hx
      exact ⟨fun ab1 ab2 z =>
          ⟨(hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).1,
           fun a ha => ⟨(hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).2.2 a ha, htau'_eq x ab1 ab2 z a⟩⟩,
        fun ab1 ab2 z t ht => ⟨(hPhase2 x hx ab1 ab2 z t ht).1, (hPhase2 x hx ab1 ab2 z t ht).2.1⟩,
        hT.2.2.1, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    have hLaw2' : ∀ᶠ x in 𝓝 x2, h4HasOrder0SymbolLawAt O x → h4HasOrder0SymbolLawAt O' x := by
      filter_upwards [hWp2_nhds] with x hx
      exact (transferModule x hx).2.1
    refine ⟨hLoc2', hRef2', hClock2', hLaw2', fun ab1 ab2 z i hi => ?_, ?_⟩
    · rw [hto_Vsrc i]
      obtain ⟨a, haIn, haMem⟩ := hCov2_U' x2 (mem_of_mem_nhds hWp2_nhds) ab1 ab2 z
      have hov := h4c2c_exact_op_atlas_in_overlap hAt hi haIn
      exact ⟨(hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ _ hi), a, hov.1, by dsimp only [opToCalibratedAffine]; rw [hov.2]; exact haMem⟩
    · filter_upwards [hWp2_nhds] with x hx ab1 ab2 z
      obtain ⟨a0, ha0In, ha0S⟩ := (hQ'_pt x ab1 ab2 z (hCov2_U' x hx ab1 ab2 z)).1
      have ha0U := (hCoord2 x hx ab1 ab2 z a0 ha0In).2.2
      refine ⟨(hto_maps _ _).mpr ⟨a0, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0, ha0U,
        h4c2c_exact_op_atlas_same_symm hAt ha0S, h4c2c_exact_op_atlas_same_symm hAt' ⟨ha0In, rfl⟩⟩, ?_⟩
      intro i a hi _ _ _ haIn
      dsimp only [O']; rw [htau'_eq, (hto_us i a _).1, (hto_us i a _).2]
      exact (hW2_at x (hWp2_sub hx)).2.1 ab1 ab2 z i (ref a) hi (hCoord2 x hx ab1 ab2 z a haIn).1
  exact ⟨O', h_to, h_from, hO', hRef', hSym_pres, hU'_eq, hO'_eq, fun _ => rfl,
    fun a b => ⟨hPhi'_eq a b, hc'_eq a b, ha'_eq a b⟩, hto_b, hfrom_b, hto_Vsrc, hto_us, hto_maps,
    by rw [hOpToCal]; exact hCmp_to, by rw [hOpToCal]; exact hCmp_from,
    by rw [hOpToCal]; exact hGerm_O, by rw [hOpToCal]; exact hGerm_O',
    hToTarget, hFromSource, hToInverse, hFromForward, hFromTarget, hFromInverse, hFromAffine, fun _ => ⟨rfl,rfl⟩, hMoveSkyClock⟩

private theorem h4c2c_choose_refinement_data {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    (ref : α → ι) (U : α → Set P9Pt) (hOpen : ∀ a, IsOpen (U a))
    (hSub : ∀ a, U a ⊆ O.UY (ref a)) (hCov : h4c2c_chartsCoverSky O 0 ref U) :
    ∃ R : H4C2cChosenRefinement Lam O ref U, h4ChosenMovingSkyClockV1 R := by
  classical
  have hNE : Nonempty α := ⟨(hCov false false (0, 0)).choose⟩
  obtain ⟨O',toHom,fromHom,hO',hRef,hLaw,hU,_,hP,hφ,htBase,hfBase,htSrc,htUnit,_,ht,hf,_,_,
    htTgt,hfSrc,htInv,hfMap,hfTgt,_,hfUnit,hFrame,hMoveSkyClock⟩ :=
    @h4c2c_restrict_chosen_charts Lam ι α inferInstance hNE O hO ref U hOpen hSub hCov
  have hMaps (x : MPt) (h : ∀ᶠ w in 𝓝 x, ∀ a b z,
      AtlasMapsTo O.OY O.phiY O'.OY O'.phiY toHom.Vsrc toHom.f (O.Q w a b z) (O'.Q w a b z) ∧
      ∀ i j, AtlasInChart O.OY (O.Q w a b z) i →
        let y := atlasCoord O.phiY (O.Q w a b z) i
        y ∈ toHom.Vsrc i → AtlasInChart O'.OY (toHom.f (i,y)) j → AtlasInChart O'.OY (O'.Q w a b z) j →
        O'.tau w a b z j = (toHom.unit i j y)⁻¹ * O.tau w a b z i + toHom.shift i j y) :
      ∀ᶠ w in 𝓝 x, h4c2c_affineSkyMapAt (opToCalibratedAffine O) (opToCalibratedAffine O') toHom w := by
    filter_upwards [h] with w hw
    refine ⟨fun a z => (a,z),fun b z => (b,z),fun a b z => ?_⟩
    change AtlasMapsTo O.OY O.phiY O'.OY O'.phiY toHom.Vsrc toHom.f (O.Q w a b z)
        (O'.Q (toHom.base w) a b z) ∧
      (∀ i j, AtlasInChart O.OY (O.Q w a b z) i →
        let y := atlasCoord O.phiY (O.Q w a b z) i
        y ∈ toHom.Vsrc i → AtlasInChart O'.OY (toHom.f (i,y)) j →
        AtlasInChart O'.OY (O'.Q (toHom.base w) a b z) j →
        O'.tau (toHom.base w) a b z j = (toHom.unit i j y)⁻¹ * O.tau w a b z i + toHom.shift i j y)
    rw [congrFun htBase w]
    exact hw a b z
  have hMove (x : MPt) (hNear : h4IsOpLocalDataNear O x) (hCover : h4c2c_chartsCoverSky O x ref U) :
      h4IsOpLocalDataNear O' x ∧ h4IsOpRefinementNear O O' ref x ∧
      (∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
        atlasCoord O.phiY (O.Q x a b z) i ∈ toHom.Vsrc i) ∧
      (∀ᶠ u in 𝓝 x, h4c2c_affineSkyMapAt (opToCalibratedAffine O) (opToCalibratedAffine O') toHom u) := by
    obtain ⟨W,hW,hWO,hHol,hAtW⟩ := hNear
    have hSky : h4HasLocalSkyModuleDataV1 O x :=
      ⟨W,hW,hWO,hHol,fun y hy => ⟨(hAtW y hy).1,(hAtW y hy).2.2.1,(hAtW y hy).2.2.2.1⟩⟩
    have hClock : ∀ᶠ y in 𝓝 x, h4MovingAffineClockAtV1 O y :=
      Filter.mem_of_superset hW fun y hy => (hAtW y hy).2.1
    obtain ⟨⟨W',hW',_,hHol',hAtW'⟩,hRef',hClock',hLaw',hKeep,hm⟩ := hMoveSkyClock x hSky hClock hCover
    refine ⟨?_,hRef',hKeep,hMaps x hm⟩
    let K := {y | y ∈ W ∧ y ∈ W' ∧ h4MovingAffineClockAtV1 O' y ∧
      (h4HasOrder0SymbolLawAt O y → h4HasOrder0SymbolLawAt O' y)}
    have hK : K ∈ 𝓝 x := by
      filter_upwards [hW,hW',hClock',hLaw'] with y hy hy' hc hl
      exact ⟨hy,hy',hc,hl⟩
    obtain ⟨V,hVK,hVO,hVx⟩ := mem_nhds_iff.mp hK
    refine ⟨V,hVO.mem_nhds hVx,hVO,fun a b p hp => hHol' a b p ⟨(hVK hp.1).2.1,hp.2⟩,?_⟩
    intro y hy
    obtain ⟨hy0,hy1,hyc,hyLaw⟩ := hVK hy
    have hSrc := hAtW y hy0
    have hTgt := hAtW' y hy1
    have hFrames := hFrame y
    refine ⟨hTgt.1,hyc,hTgt.2.1,hTgt.2.2,hyLaw hSrc.2.2.2.2.1,?_,?_⟩
    · rw [hFrames.1]
      exact hSrc.2.2.2.2.2.1
    · rw [hFrames.1,hFrames.2]
      exact hSrc.2.2.2.2.2.2
  let R : H4C2cChosenRefinement Lam O ref U :=
    ⟨O',toHom,fromHom,hO',hRef,hLaw,hU,hP,fun a b => (hφ a b).1,htBase,hfBase,htSrc,
      fun i a y => (htUnit i a y).1,fun a i y => (hfUnit a i y).1,ht,hf,htTgt,hfSrc,hfTgt,
      htInv,hfMap,hMove⟩
  refine ⟨R,hFrame,?_⟩
  intro x hNear hClock hCover
  obtain ⟨hLoc,hRef,hClock',_,hKeep,hm⟩ := hMoveSkyClock x hNear hClock hCover
  exact ⟨hLoc,hRef,hClock',hKeep,hMaps x hm⟩

theorem S_h_4c2c_chosen_moving_sky_clock_v1_v1 : T_h_4c2c_chosen_moving_sky_clock_v1 := by
  intro Lam ι n O ref U hO hOpen hU hCover
  exact h4c2c_choose_refinement_data hO ref U hOpen hU hCover

end ProjectiveTwistorEinsteinGerms.Cards

end
