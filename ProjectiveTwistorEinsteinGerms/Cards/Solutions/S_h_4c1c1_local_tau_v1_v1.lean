module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1c1_local_tau_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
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
# Proof of Appendix H.4 Block C1c (`S_h_4c1c_tau_gluing_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private abbrev h4c1_proj (n : ℕ) (i : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) i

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
      ((if σ.1 = τ.1 then (1 : ℂ) else -(q 0 ^ 2)⁻¹) • h4c1_proj 2 0) q := by
    by_cases h : σ.1 = τ.1
    · have heq : (fun w : H3ModQ => χ w 0) = h4c1_proj 2 0 :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte, one_smul]; exact ContinuousLinearMap.hasFDerivAt _
    · have heq : (fun w : H3ModQ => χ w 0) = fun w => (w 0)⁻¹ :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte]
      exact (hasDerivAt_inv (h1 h)).comp_hasFDerivAt q (h4c1_proj 2 0).hasFDerivAt
  have hd1 : HasFDerivAt (fun w : H3ModQ => χ w 1)
      ((if σ.2 = τ.2 then (1 : ℂ) else -(q 1 ^ 2)⁻¹) • h4c1_proj 2 1) q := by
    by_cases h : σ.2 = τ.2
    · have heq : (fun w : H3ModQ => χ w 1) = h4c1_proj 2 1 :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte, one_smul]; exact ContinuousLinearMap.hasFDerivAt _
    · have heq : (fun w : H3ModQ => χ w 1) = fun w => (w 1)⁻¹ :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte]
      exact (hasDerivAt_inv (h2 h)).comp_hasFDerivAt q (h4c1_proj 2 1).hasFDerivAt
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


private lemma h4c1_f1ToDrop_one : f1ToDrop 0 f1ZOne = f1DropOne := by
  ext r y p; by_cases hr : r = 0 <;> simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]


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
    rw [hIterP _ (f1Piece (f1ToDrop m P1) r) (f1Piece (f1ToDrop m P2) r) (fun x hx => hP (m - r) x hx) q hq,
      hIterY _ (f1Piece (f1ToDrop n Q1) s) (f1Piece (f1ToDrop n Q2) s) (fun x hx => hQ (n - s) x hx) q hq]
  · rfl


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


private lemma h4c1_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) :
    opModIsAnalytic d W v2 := by
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro qt hqt
    exact ((hv1.2.2.2.2.1 r).1 qt hqt).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
        fun p hp => heq (d - r) ((p.1 0, p.1 1), p.2) hp⟩)
  · intro qt hqt c hc
    have h1 := heq (d - r) ((qt.1 0, qt.1 1), qt.2) hqt
    have h2 := heq (d - r) ((qt.1 0, qt.1 1), c * qt.2) (hv1.2.2.1 qt hqt c hc)
    dsimp only [h3ModPiece, opModToH3Form] at h1 h2 ⊢
    rw [← h1, ← h2]; exact (hv1.2.2.2.2.1 r).2 qt hqt c hc
  · intro K hK hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hv1.2.2.2.2.2 K hK hKsub
    refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
    have h1 := heq (d - r) ((qt.1 0, qt.1 1), qt.2) (hKsub hqt)
    dsimp only [opModToH3Form] at h1 ⊢; rw [← h1]; exact hG r qt hqt


private lemma h4c1_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · exact (hv1.2.2.2.2.1 r).1.add (hv2.2.2.2.2.1 r).1
  · intro qt hqt c hc
    have h1 := (hv1.2.2.2.2.1 r).2 qt hqt c hc
    have h2 := (hv2.2.2.2.2.1 r).2 qt hqt c hc
    dsimp only [h3ModPiece, opModToH3Form] at h1 h2
    dsimp only [h3ModPiece, opModToH3Form, opModAdd]
    rw [h1, h2]; ring
  · intro K hK hKsub
    obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hv1.2.2.2.2.2 K hK hKsub
    obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hv2.2.2.2.2.2 K hK hKsub
    let A := max A1 A2
    refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
    have h1 : ‖opModToH3Form d v1 r qt.1 qt.2‖ ≤ M1 * A ^ r * (r.factorial : ℝ) :=
      (hG1 r qt hqt).trans (by have := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r; gcongr)
    have h2 : ‖opModToH3Form d v2 r qt.1 qt.2‖ ≤ M2 * A ^ r * (r.factorial : ℝ) :=
      (hG2 r qt hqt).trans (by have := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r; gcongr)
    calc ‖opModToH3Form d (opModAdd v1 v2) r qt.1 qt.2‖
        ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
      _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
      _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring


private lemma h4c1_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {c : ℂ} {v : OpModSec}
    (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · exact analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1
  · intro qt hqt lam hlam
    have h1 := (hv.2.2.2.2.1 r).2 qt hqt lam hlam
    dsimp only [h3ModPiece, opModToH3Form] at h1
    dsimp only [h3ModPiece, opModToH3Form, opModSmul]
    rw [h1]; ring
  · intro K hK hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hK hKsub
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
    calc ‖c * opModToH3Form d v r qt.1 qt.2‖
        = ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖ := norm_mul _ _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hG r qt hqt) (norm_nonneg c)
      _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring


private lemma h4c1_opModIsAnalytic_drop_one {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic 0 W v) (h0 : ∀ pt ∈ W, v 0 pt.1 pt.2 = 0) :
    opModIsAnalytic (-1) W v := by
  refine ⟨fun k hk pt hpt => ?_, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · by_cases hkz : k = 0
    · subst hkz; exact h0 pt hpt
    · exact hv.1 k (by omega) pt hpt
  · have hEq : h3ModPiece (opModToH3Form (-1) v) r = h3ModPiece (opModToH3Form 0 v) (r + 1) := by
      ext qt; dsimp only [h3ModPiece, opModToH3Form]; congr 1; omega
    rw [hEq]; exact (hv.2.2.2.2.1 (r + 1)).1
  · intro qt hqt c hc
    have hEq : ∀ t', opModToH3Form (-1) v r qt.1 t' = opModToH3Form 0 v (r + 1) qt.1 t' := fun t' => by
      dsimp only [opModToH3Form]; congr 1; omega
    dsimp only [h3ModPiece]; rw [hEq, hEq]
    have hDeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    rw [hDeg]; exact (hv.2.2.2.2.1 (r + 1)).2 qt hqt c hc
  · intro K hK hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hK hKsub
    refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r qt hqt => ?_⟩
    have hEq : opModToH3Form (-1) v r qt.1 qt.2 = opModToH3Form 0 v (r + 1) qt.1 qt.2 := by
      dsimp only [opModToH3Form]; congr 1; omega
    rw [hEq]
    have hr_le : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have hnat : r + 1 ≤ 2 ^ (r + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast hnat
    have hfact : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    calc ‖opModToH3Form 0 v (r + 1) qt.1 qt.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := hG (r + 1) qt hqt
      _ = M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by rw [hfact]
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by gcongr
      _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by rw [mul_pow, pow_succ, pow_succ]; ring


private lemma h4c1_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  have hCont_to : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun k hk _ _ => by simp [opModGen0, ne_of_gt hk],
    hOW.preimage hCont_to, fun qt hqt c hc => (hCW _ hqt).2 c hc, fun qt hqt => (hCW _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r qt _ => ?_⟩⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
        ext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
        ext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, Int.zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero]
      positivity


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


private lemma h4c1_semi_principal (hG1 : T_g_1_local_model_v1)
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {V_s V_t : Set H3ModQ} {rZ_s rTh_s rZ_t rTh_t : ℝ}
    {Φ : F1PhasePt → F1PhasePt} {χ : H3ModQ → H3ModQ} {lam : H3ModQ → ℂ}
    {ψ : F1ZSym → F1ZSym} {F : OpModSec → OpModSec}
    (hOVs : IsOpen V_s) (hOVt : IsOpen V_t)
    (hrZs : 0 < rZ_s) (hrThs : 0 < rTh_s) (hrZt : 0 < rZ_t) (hrTht : 0 < rTh_t)
    (_ : Set.MapsTo χ V_t V_s)
    (_ : Set.MapsTo Φ (h3Tube V_t rZ_t rTh_t) (h3Tube V_s rZ_s rTh_s))
    (hLam0 : ∀ q ∈ V_t, Φ (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q, 0, 0]))
    (hψ : f1IsLocalOpMap (h3Tube V_s rZ_s rTh_s) (h3Tube V_t rZ_t rTh_t) ψ (fun f q => f (Φ q)))
    (hF : h4IsOpModSemiOn (h3Tube V_s rZ_s rTh_s)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct ψ F)
    {v : OpModSec}
    (hv : opModIsAnalytic 0 {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} v) :
    ∀ pt ∈ ({pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}),
      opModPrincipal 0 (F v) pt.1 pt.2 =
        opModPrincipal 0 v (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1) 1 *
          opModPrincipal 0 (F opModGen0) pt.1 pt.2 := by
  let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
  have hCont_q : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
  have hOWs : IsOpen W_s := (hOVs.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
  have hOWt : IsOpen W_t := (hOVt.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
  have hCWs : ∀ pt ∈ W_s, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_s := fun pt hpt =>
    ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  have hGen_s : opModIsAnalytic 0 W_s opModGen0 := h4c1_opModGen0_analytic hOWs hCWs
  let G : F1ZSym := fun d y _ => if d = 0 then v 0 (y 1, y 2) 1 else 0
  have hG_ana : f1ZIsAnalytic 0 (h3Tube V_s rZ_s rTh_s) G := by
    have hTube := h4c1_h3Tube_open_conic hOVs hrZs hrThs
    have hV0_ana : AnalyticOnNhd ℂ (fun pt : F1PhasePt => v 0 (pt.1 1, pt.1 2) 1) (h3Tube V_s rZ_s rTh_s) := by
      intro pt hpt
      have h1 : AnalyticAt ℂ (fun x : F1PhasePt => (h3BaseQ x, (1 : ℂ))) pt :=
        (h4c1_analyticAt_pi fun i => by
          fin_cases i
          · exact ((h4c1_proj 3 1).analyticAt pt.1).comp analyticAt_fst
          · exact ((h4c1_proj 3 2).analyticAt pt.1).comp analyticAt_fst).prod analyticAt_const
      have hmem : (h3BaseQ pt, (1 : ℂ)) ∈ opModToH3Set W_s := ⟨by simpa [h3BaseQ] using hpt.2.1, one_ne_zero⟩
      exact AnalyticAt.comp (g := h3ModPiece (opModToH3Form 0 v) 0)
        (f := fun x : F1PhasePt => (h3BaseQ x, (1 : ℂ))) ((hv.2.2.2.2.1 0).1 (h3BaseQ pt, (1 : ℂ)) hmem) h1
    refine ⟨fun d hd _ _ => by simp [G, ne_of_gt hd], hTube.1, hTube.2.1, fun r => ?_, fun K hK hKsub => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : f1Piece (f1ToDrop 0 G) 0 = fun pt => v 0 (pt.1 1, pt.1 2) 1 := by
          ext pt; simp [f1Piece, f1ToDrop, G]
        rw [hEq]; exact ⟨hV0_ana, fun _ _ _ _ => by simp⟩
      · have hEq : f1Piece (f1ToDrop 0 G) r = fun _ => (0 : ℂ) := by
          ext pt; simp [f1Piece, f1ToDrop, G, hr]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    · obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hV0_ana.continuousOn.mono hKsub)).isBounded.subset_closedBall (0 : ℂ)
      refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r pt hpt => ?_⟩
      by_cases hr : r = 0
      · subst hr
        have hle : ‖v 0 (pt.1 1, pt.1 2) 1‖ ≤ M := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨pt, hpt, rfl⟩
        simpa [f1ToDrop, G] using hle.trans (le_max_left M 0)
      · simp only [f1ToDrop, G, Int.zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr, ↓reduceIte, norm_zero]
        positivity
  have hGact_ana : opModIsAnalytic 0 W_s (h4GermStdModAct G opModGen0) := by
    have hEq := h4b2.1.2.2 V_s rZ_s rTh_s W_s 0 0 G opModGen0 hOVs hrZs hrThs hOWs
      (fun pt hpt => ⟨hpt.2, hpt.1⟩) hG_ana hGen_s
    have hG1_act := (hG1.2.2.2.1 V_s rZ_s rTh_s hOVs hrZs hrThs).1 0 0 G (opModToH3Form 0 opModGen0)
      hG_ana (by
        have hWs_eq : opModToH3Set W_s = g1ConeDom V_s := by
          ext ⟨q, t⟩; simp only [opModToH3Set, W_s, g1ConeDom, Set.mem_ofPred_eq]
          have hq : (![q 0, q 1] : H3ModQ) = q := by ext i; fin_cases i <;> rfl
          rw [hq]
        rw [← hWs_eq]; exact hGen_s.2)
    have hStd : opModIsAnalytic 0 W_s (opStdModAct 0 0 G opModGen0) := by
      have hWs_eq : opModToH3Set W_s = g1ConeDom V_s := by
        ext ⟨q, t⟩; simp only [opModToH3Set, W_s, g1ConeDom, Set.mem_ofPred_eq]
        have hq : (![q 0, q 1] : H3ModQ) = q := by ext i; fin_cases i <;> rfl
        rw [hq]
      refine ⟨fun k hk pt _ => by simp [opStdModAct, opModOfH3Form, not_le.mpr hk], ?_⟩
      have hForm : opModToH3Form 0 (opStdModAct 0 0 G opModGen0) = h3Act 0 G (opModToH3Form 0 opModGen0) := by
        ext r q t
        have hq : (![q 0, q 1] : H3ModQ) = q := by ext i; fin_cases i <;> rfl
        simp [opModToH3Form, opStdModAct, opModOfH3Form, hq]
      rw [hWs_eq, hForm]
      rw [zero_add] at hG1_act
      exact hG1_act
    exact h4c1_opModIsAnalytic_congr hStd (fun d pt hpt => (hEq d pt hpt).symm)
  let w : OpModSec := opModAdd v (opModSmul (-1) (h4GermStdModAct G opModGen0))
  have hw0 : opModIsAnalytic 0 W_s w := h4c1_opModIsAnalytic_add hv (h4c1_opModIsAnalytic_smul hGact_ana)
  have hw_vanish : ∀ pt ∈ W_s, w 0 pt.1 pt.2 = 0 := by
    intro pt hpt
    have hpr := h4c1_germStdModAct_principal0 h4b2 hOVs hrZs hrThs hOWs (fun p hp => ⟨hp.2, hp.1⟩) hG_ana hGen_s pt hpt
    have hhom := (hv.2.2.2.2.1 0).2 (![pt.1.1, pt.1.2], 1) ⟨by simpa using hpt.1, one_ne_zero⟩ pt.2 hpt.2
    simp only [h3ModPiece, opModToH3Form, Nat.cast_zero, sub_zero, zpow_zero, one_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hhom
    dsimp only [w, opModAdd, opModSmul]
    dsimp only [opModPrincipal] at hpr
    rw [hpr, hhom]
    simp [f1Principal, G, opModGen0]
  have hw_neg1 : opModIsAnalytic (-1) W_s w := h4c1_opModIsAnalytic_drop_one hw0 hw_vanish
  have hFw_neg1 : opModIsAnalytic (-1) W_t (F w) := hF.2.2.2.1 (-1) w hw_neg1
  have hF_add := hF.2.1 0 v (opModSmul (-1) (h4GermStdModAct G opModGen0)) hv (h4c1_opModIsAnalytic_smul hGact_ana)
  have hF_smul := hF.2.2.1 0 (-1) (h4GermStdModAct G opModGen0) hGact_ana
  have hF_semi := hF.2.2.2.2 0 0 G opModGen0 hG_ana hGen_s
  have hψG := hψ.2.2.2.2.1 0 G hG_ana
  have hFgen : opModIsAnalytic 0 W_t (F opModGen0) := hF.2.2.2.1 0 opModGen0 hGen_s
  intro pt hpt
  have h0_eq : F w 0 pt.1 pt.2 = 0 := hFw_neg1.1 0 (by omega) pt hpt
  have h1 := hF_add 0 pt hpt
  have h2 := hF_smul 0 pt hpt
  have h3 := hF_semi 0 pt hpt
  dsimp only [opModAdd, opModSmul] at h1 h2
  have hFv_eq : F v 0 pt.1 pt.2 = h4GermStdModAct (ψ G) (F opModGen0) 0 pt.1 pt.2 := by
    rw [h1, h2, h3] at h0_eq
    linear_combination h0_eq
  have hpr_t := h4c1_germStdModAct_principal0 h4b2 hOVt hrZt hrTht hOWt (fun p hp => ⟨hp.2, hp.1⟩) hψG.1 hFgen pt hpt
  have hpt_std : (![0, pt.1.1, pt.1.2], ![1, 0, 0]) ∈ h3Tube V_t rZ_t rTh_t :=
    ⟨one_ne_zero, hpt.1, by simp [hrZt], by simp [hrTht], by simp [hrTht]⟩
  have hψ_pr := hψG.2 _ hpt_std
  dsimp only at hψ_pr
  have hL := hLam0 ![pt.1.1, pt.1.2] hpt.1
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hL
  rw [hL] at hψ_pr
  dsimp only [opModPrincipal] at hpr_t ⊢
  rw [hFv_eq, hpr_t, hψ_pr]
  simp [f1Principal, G]

/-- Upgrade tube-mapped `h4IsOpModSemiOn` from `T_h_4b2` Part (2.1) to arbitrary open `(V1, V2)`
satisfying `Set.MapsTo χ V2 V1` via compact closed-ball shrinking and `h4c1_opModIsAnalytic_of_local`. -/


private lemma h4c1_semi_of_mapsTo {V_s' V_t' V1 V2 : Set H3ModQ} {rZ_s rTh_s rZ' rTh' : ℝ}
    {Φ : F1PhasePt → F1PhasePt} {χ : H3ModQ → H3ModQ} {lam : H3ModQ → ℂ}
    {ψ : F1ZSym → F1ZSym} {τ : OpModSec → OpModSec}
    (hOV1 : IsOpen V1) (hV1 : V1 ⊆ V_s') (hOV2 : IsOpen V2) (hV2 : V2 ⊆ V_t')
    (hrZs : 0 < rZ_s) (hrThs : 0 < rTh_s) (hrZ' : 0 < rZ') (hrTh' : 0 < rTh')
    (hχ_cont : ContinuousOn χ V_t') (hΦ_cont : ContinuousOn Φ (h3Tube V_t' rZ' rTh'))
    (hΦ_hom : ∀ pt ∈ h3Tube V_t' rZ' rTh', ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hLam0 : ∀ q ∈ V_t', lam q ≠ 0 ∧ Φ (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q, 0, 0]))
    (hMapχ : Set.MapsTo χ V2 V1)
    (hTubeSemi : ∀ (U1 U2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
      IsOpen U1 → U1 ⊆ V_s' → IsOpen U2 → U2 ⊆ V_t' →
      0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
      0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
      Set.MapsTo χ U2 U1 → Set.MapsTo Φ (h3Tube U2 rZ2 rTh2) (h3Tube U1 rZ1 rTh1) →
      h4IsOpModSemiOn (h3Tube U1 rZ1 rTh1)
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ U1 ∧ pt.2 ≠ 0}
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ U2 ∧ pt.2 ≠ 0}
        h4GermStdModAct h4GermStdModAct ψ τ) :
    h4IsOpModSemiOn (h3Tube V1 rZ_s rTh_s)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct ψ τ := by
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
  let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
  have hCont_q : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
  have hOW2 : IsOpen W2 := (hOV2.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
  have hCW2 : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2 := fun pt hpt =>
    ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  have hLoc : ∀ q0 ∈ V2, ∃ U2 : Set H3ModQ, IsOpen U2 ∧ q0 ∈ U2 ∧ U2 ⊆ V2 ∧
      h4IsOpModSemiOn (h3Tube V1 rZ_s rTh_s) W1
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ U2 ∧ pt.2 ≠ 0}
        h4GermStdModAct h4GermStdModAct ψ τ := by
    intro q0 hq0
    let pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
    have hpt0_mem : pt0 ∈ h3Tube V_t' rZ' rTh' :=
      ⟨one_ne_zero, by have : h3BaseQ pt0 = q0 := (by ext i; fin_cases i <;> rfl); rw [this]; exact hV2 hq0,
       by simp [pt0, hrZ'], by simp [pt0, hrTh'], by simp [pt0, hrTh']⟩
    have hΦ_pt0 : Φ pt0 ∈ h3Tube V1 rZ_s rTh_s := by
      have hL := hLam0 q0 (hV2 hq0)
      rw [hL.2]
      refine ⟨hL.1, ?_, by simp [hrZs], by simp [hrThs], by simp [hrThs]⟩
      have : h3BaseQ (![0, χ q0 0, χ q0 1], ![lam q0, 0, 0]) = χ q0 := by ext i; fin_cases i <;> rfl
      rw [this]; exact hMapχ hq0
    have hTube1_open := (h4c1_h3Tube_open_conic hOV1 hrZs hrThs).1
    have hTubeT_open := (h4c1_h3Tube_open_conic hOV2 hrZ' hrTh').1
    have hΦ_ca : ContinuousAt Φ pt0 := hΦ_cont.continuousAt (Filter.mem_of_superset
      (hTubeT_open.mem_nhds
        ⟨one_ne_zero, by have : h3BaseQ pt0 = q0 := (by ext i; fin_cases i <;> rfl); rw [this]; exact hq0,
         by simp [pt0, hrZ'], by simp [pt0, hrTh'], by simp [pt0, hrTh']⟩)
      (fun w hw => ⟨hw.1, hV2 hw.2.1, hw.2.2⟩))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hΦ_ca.preimage_mem_nhds (hTube1_open.mem_nhds hΦ_pt0))
    obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.isOpen_iff.mp hOV2 q0 hq0
    have hχ_ca : ContinuousAt χ q0 := hχ_cont.continuousAt (Filter.mem_of_superset (hOV2.mem_nhds hq0) hV2)
    obtain ⟨ε2, hε2_pos, hε2⟩ := Metric.eventually_nhds_iff.mp (hχ_ca.preimage_mem_nhds (hOV1.mem_nhds (hMapχ hq0)))
    let ε := min (min ε1 ε2) (δ / 2)
    let rZ2 := min rZ' (δ / 2)
    let rTh2 := min rTh' (δ / 2)
    have hε_pos : 0 < ε := lt_min (lt_min hε1_pos hε2_pos) (half_pos hδ_pos)
    have hrZ2_pos : 0 < rZ2 := lt_min hrZ' (half_pos hδ_pos)
    have hrTh2_pos : 0 < rTh2 := lt_min hrTh' (half_pos hδ_pos)
    let U2 : Set H3ModQ := Metric.ball q0 ε
    have hU2_sub : U2 ⊆ V2 := fun q hq => hε1 (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq)
    have hU2_χ : Set.MapsTo χ U2 V1 := fun q hq =>
      hε2 (lt_of_lt_of_le (Metric.mem_ball.mp hq) ((min_le_left _ _).trans (min_le_right _ _)))
    have hMap2 : Set.MapsTo Φ (h3Tube U2 rZ2 rTh2) (h3Tube V1 rZ_s rTh_s) := by
      intro w hw
      have hwT : w ∈ h3Tube V_t' rZ' rTh' :=
        ⟨hw.1, hV2 (hU2_sub hw.2.1), lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
         lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
      have hp0 : w.2 0 ≠ 0 := hw.1
      let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
      have hdist : dist wn pt0 < δ := by
        rw [Prod.dist_eq]; refine max_lt ?_ ?_
        · rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
          · simpa [wn, pt0, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ w) q0 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ w) q0 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
          · simp [wn, pt0, inv_mul_cancel₀ hp0, hδ_pos]
          · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh2 := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
            simpa [wn, pt0, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh2 := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
            simpa [wn, pt0, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
      have hMem := hδ hdist
      have hHom := hΦ_hom w hwT (w.2 0)⁻¹ (inv_ne_zero hp0)
      dsimp only [wn] at hMem; rw [hHom] at hMem
      have hConic := (h4c1_h3Tube_open_conic hOV1 hrZs hrThs).2.1 _ hMem (w.2 0) hp0
      simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hConic
    exact ⟨U2, Metric.isOpen_ball, Metric.mem_ball_self hε_pos, hU2_sub,
      hTubeSemi V1 U2 rZ_s rTh_s rZ2 rTh2 hOV1 hV1 Metric.isOpen_ball (hU2_sub.trans hV2)
        hrZs le_rfl hrThs le_rfl hrZ2_pos (min_le_left _ _) hrTh2_pos (min_le_left _ _) hU2_χ hMap2⟩
  refine ⟨fun d m1 m2 hm1 hm2 heq k pt hpt => by
      obtain ⟨U2, _, hq0, _, hS⟩ := hLoc ![pt.1.1, pt.1.2] hpt.1
      exact hS.1 d m1 m2 hm1 hm2 heq k pt ⟨hq0, hpt.2⟩,
    fun d m1 m2 hm1 hm2 k pt hpt => by
      obtain ⟨U2, _, hq0, _, hS⟩ := hLoc ![pt.1.1, pt.1.2] hpt.1
      exact hS.2.1 d m1 m2 hm1 hm2 k pt ⟨hq0, hpt.2⟩,
    fun d c v hv k pt hpt => by
      obtain ⟨U2, _, hq0, _, hS⟩ := hLoc ![pt.1.1, pt.1.2] hpt.1
      exact hS.2.2.1 d c v hv k pt ⟨hq0, hpt.2⟩,
    fun d v hv => h4c1_opModIsAnalytic_of_local hOW2 hCW2 fun pt hpt => by
      obtain ⟨U2, _, hq0, hU2sub, hS⟩ := hLoc ![pt.1.1, pt.1.2] hpt.1
      exact ⟨{p | (![p.1.1, p.1.2] : H3ModQ) ∈ U2 ∧ p.2 ≠ 0}, ⟨hq0, hpt.2⟩,
        fun p hp => ⟨hU2sub hp.1, hp.2⟩, hS.2.2.2.1 d v hv⟩,
    fun m d P v hP hv k pt hpt => by
      obtain ⟨U2, _, hq0, _, hS⟩ := hLoc ![pt.1.1, pt.1.2] hpt.1
      exact hS.2.2.2.2 m d P v hP hv k pt ⟨hq0, hpt.2⟩⟩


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


private lemma h4c1_f1ZAdd_analytic {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      have h1 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 := (hQ.2.2.2.1 r).2 q hq c hc
      dsimp only [f1Piece, f1ToDrop] at h1 h2
      dsimp only [f1Piece, f1ToDrop, f1ZAdd]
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
      dsimp only [f1Piece, f1ToDrop] at h1
      dsimp only [f1Piece, f1ToDrop, f1ZSmul]
      rw [h1]; ring⟩,
    fun K hK hKsub => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKsub
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r q hq => ?_⟩
  calc ‖c * f1ToDrop m P r q.1 q.2‖ = ‖c‖ * ‖f1ToDrop m P r q.1 q.2‖ := norm_mul _ _
    _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg c)
    _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

/-- Helper: `h4GermStdModAct` satisfies all standard module-action laws on `(h3Tube V rZ rTh, W)`
via `T_f_1`, `T_g_1` Part (4), and `T_h_4b2` Part (1.3). -/


private lemma h4c1_germStdModAct_laws
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set ((ℂ × ℂ) × ℂ)}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hWV : ∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) :
    let U := h3Tube V rZ rTh
    (∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
      opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2)) ∧
    (∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (h4GermStdModAct P v)) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (h4GermStdModAct f1ZOne v) v) ∧
    (∀ m1 m2 d P Q v, f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZProd m1 m2 P Q) v)
        (h4GermStdModAct P (h4GermStdModAct Q v))) ∧
    (∀ m d P1 P2 v, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZAdd P1 P2) v)
        (opModAdd (h4GermStdModAct P1 v) (h4GermStdModAct P2 v))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZSmul c P) v) (opModSmul c (h4GermStdModAct P v))) ∧
    (∀ m d P m1 m2, f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      opModEqOn W (h4GermStdModAct P (opModAdd m1 m2))
        (opModAdd (h4GermStdModAct P m1) (h4GermStdModAct P m2))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct P (opModSmul c v)) (opModSmul c (h4GermStdModAct P v))) := by
  intro U
  have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  have hLoc_ball : ∀ pt ∈ W, ∃ V0 : Set H3ModQ, IsOpen V0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V0 ∧ V0 ⊆ V ∧
      {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0} ⊆ W := by
    intro pt hpt
    have hpt1 : (pt.1, (1 : ℂ)) ∈ W := by
      have h := (hCW pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hCW pt hpt).1)
      rwa [inv_mul_cancel₀ (hCW pt hpt).1] at h
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hOW (pt.1, (1 : ℂ)) hpt1
    obtain ⟨rV, hrV_pos, hrV⟩ := Metric.isOpen_iff.mp hOV ![pt.1.1, pt.1.2] (hWV pt hpt).2
    let ε := min r rV
    have hε_pos : 0 < ε := lt_min hr_pos hrV_pos
    refine ⟨Metric.ball ![pt.1.1, pt.1.2] ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hrV, fun p ⟨hpV, hpt0⟩ => ?_⟩
    have hp1 : (p.1, (1 : ℂ)) ∈ W := by
      apply hr; rw [Metric.mem_ball, Prod.dist_eq, dist_self]; refine max_lt ?_ hr_pos
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · exact ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 0).trans_lt (Metric.mem_ball.mp hpV)).trans_le (min_le_left _ _)
      · exact ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 1).trans_lt (Metric.mem_ball.mp hpV)).trans_le (min_le_left _ _)
    have h := (hCW _ hp1).2 p.2 hpt0; rwa [mul_one] at h
  have hW_cone_eq : ∀ V0 : Set H3ModQ,
      opModToH3Set {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0} = g1ConeDom V0 := fun V0 => by
    ext ⟨q, t⟩; simp only [opModToH3Set, g1ConeDom, Set.mem_ofPred_eq]
    have hq : (![q 0, q 1] : H3ModQ) = q := by ext i; fin_cases i <;> rfl
    rw [hq]
  have hAct_ana : ∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (h4GermStdModAct P v) := by
    intro m d P v hP hv
    refine h4c1_opModIsAnalytic_of_local hOW hCW fun pt hpt => ?_
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hv0 : opModIsAnalytic d W0 v := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hTubeSub0 : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hP0 : f1ZIsAnalytic m (h3Tube V0 rZ rTh) P :=
      h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub0 hP
    have hEq := h4b2.1.2.2 V0 rZ rTh W0 m d P v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hv0
    have hG0 := (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).1 m d P (opModToH3Form d v) hP0
      (by rw [← hW_cone_eq V0]; exact hv0.2)
    have hStd : opModIsAnalytic (m + d) W0 (opStdModAct m d P v) := by
      refine ⟨fun k hk _ _ => by simp [opStdModAct, opModOfH3Form, not_le.mpr hk], ?_⟩
      have hForm : opModToH3Form (m + d) (opStdModAct m d P v) = h3Act m P (opModToH3Form d v) := by
        ext r q t; have hle : m + d - (r : ℤ) ≤ m + d := by omega
        have hq : (![q 0, q 1] : H3ModQ) = q := by ext i; fin_cases i <;> rfl
        simp [opModToH3Form, opStdModAct, opModOfH3Form, hle, hq]
      rw [hW_cone_eq V0, hForm]; exact hG0
    exact ⟨W0, ⟨hptV0, (hCW pt hpt).1⟩, hW0sub, h4c1_opModIsAnalytic_congr hStd (fun k p hp => (hEq k p hp).symm)⟩
  have hCong_on : ∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
      opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2) := by
    intro m d P1 P2 m1 m2 hP1 hP2 hm1 hm2 hPe hme k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hE1 := h4b2.1.2.2 V0 rZ rTh W0 m d P1 m1 hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩)
      (h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP1)
      (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm1) k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE2 := h4b2.1.2.2 V0 rZ rTh W0 m d P2 m2 hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩)
      (h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP2)
      (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm2) k pt ⟨hptV0, (hCW pt hpt).1⟩
    rw [hE1, hE2]; dsimp only [opStdModAct, opModOfH3Form]; split_ifs with hk
    · exact (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.1 m P1 P2 (opModToH3Form d m1) (opModToH3Form d m2)
        (fun d' q hq => hPe d' q (hTubeSub hq))
        (fun r qt hqt => hme (d - r) ((qt.1 0, qt.1 1), qt.2) (hW0sub (by rwa [← hW_cone_eq V0] at hqt)))
        _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · rfl
  refine ⟨hCong_on, hAct_ana, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d v hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, _, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hE := h4b2.1.2.2 V0 rZ rTh W0 0 d f1ZOne v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩)
      (h4c1_f1ZOne_analytic hT0.1 hT0.2.1) hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    rw [hE]; dsimp only [opStdModAct, opModOfH3Form]; split_ifs with hk
    · have h1 := (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.1 d (opModToH3Form d v)
        (by rw [← hW_cone_eq V0]; exact hv0.2) (0 + d - k).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
      change g1Act 0 f1ZOne (opModToH3Form d v) (0 + d - k).toNat (![pt.1.1, pt.1.2], pt.2).1 (![pt.1.1, pt.1.2], pt.2).2 = _
      rw [h1]; dsimp only [opModToH3Form]; congr 1; omega
    · exact (hv.1 k (by omega) pt hpt).symm
  · intro m1 m2 d P Q v hP hQ hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP
    have hQ0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hQ
    have hPQ0 := h4c1_f1ZProd_analytic hF1 hP0 hQ0
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hQv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub (hAct_ana m2 d Q v hQ hv)
    have hE_lhs := h4b2.1.2.2 V0 rZ rTh W0 (m1 + m2) d (f1ZProd m1 m2 P Q) v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hPQ0 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE_rhs := h4b2.1.2.2 V0 rZ rTh W0 m1 (m2 + d) P (h4GermStdModAct Q v) hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hQv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE_Qv := h4b2.1.2.2 V0 rZ rTh W0 m2 d Q v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hQ0 hv0
    rw [hE_lhs, hE_rhs]; dsimp only [opStdModAct, opModOfH3Form]
    by_cases hk : k ≤ m1 + m2 + d
    · have hk2 : k ≤ m1 + (m2 + d) := by omega
      rw [ite_eq_left hk, ite_eq_left hk2]
      have hidx : (m1 + m2 + d - k).toNat = (m1 + (m2 + d) - k).toNat := by congr 1; omega
      rw [hidx]
      have hG_ass := (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.2.2.2.2.1 m1 m2 d P Q (opModToH3Form d v)
        hP0 hQ0 (by rw [← hW_cone_eq V0]; exact hv0.2) (m1 + (m2 + d) - k).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
      have hG_cg := (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.1 m1 P P (h3Act m2 Q (opModToH3Form d v))
        (opModToH3Form (m2 + d) (h4GermStdModAct Q v)) (fun _ _ _ => rfl) (fun r qt hqt => by
          have hmem : ((qt.1 0, qt.1 1), qt.2) ∈ W0 := by rwa [← hW_cone_eq V0] at hqt
          have h1 := hE_Qv (m2 + d - r) ((qt.1 0, qt.1 1), qt.2) hmem
          dsimp only [opModToH3Form]; rw [h1]
          have hle : m2 + d - (r : ℤ) ≤ m2 + d := by omega
          have hq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by ext i; fin_cases i <;> rfl
          simp [opStdModAct, opModOfH3Form, hle, hq])
        (m1 + (m2 + d) - k).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
      exact hG_ass.trans hG_cg
    · have hk2 : ¬ k ≤ m1 + (m2 + d) := by omega
      rw [ite_eq_right hk, ite_eq_right hk2]
  · intro m d P1 P2 v hP1 hP2 hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP10 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP1
    have hP20 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP2
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hEl := h4b2.1.2.2 V0 rZ rTh W0 m d (f1ZAdd P1 P2) v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) (h4c1_f1ZAdd_analytic hP10 hP20) hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE1 := h4b2.1.2.2 V0 rZ rTh W0 m d P1 v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP10 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE2 := h4b2.1.2.2 V0 rZ rTh W0 m d P2 v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP20 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    dsimp only [opModAdd]; rw [hEl, hE1, hE2]; dsimp only [opStdModAct, opModOfH3Form]
    split_ifs with hk
    · exact (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.1 m d P1 P2 (opModToH3Form d v)
        hP10 hP20 (by rw [← hW_cone_eq V0]; exact hv0.2) _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · simp
  · intro m d c P v hP hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (p.1, c' * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c' hc' => ⟨hp.1, mul_ne_zero hc' hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hEl := h4b2.1.2.2 V0 rZ rTh W0 m d (f1ZSmul c P) v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) (h4c1_f1ZSmul_analytic hP0) hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hEr := h4b2.1.2.2 V0 rZ rTh W0 m d P v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    dsimp only [opModSmul]; rw [hEl, hEr]; dsimp only [opStdModAct, opModOfH3Form]
    split_ifs with hk
    · exact (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.2.1 m d c P (opModToH3Form d v)
        hP0 (by rw [← hW_cone_eq V0]; exact hv0.2) _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · simp
  · intro m d P m1 m2 hP hm1 hm2 k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP
    have hm10 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm1
    have hm20 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm2
    have hEl := h4b2.1.2.2 V0 rZ rTh W0 m d P (opModAdd m1 m2) hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 (h4c1_opModIsAnalytic_add hm10 hm20) k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE1 := h4b2.1.2.2 V0 rZ rTh W0 m d P m1 hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hm10 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE2 := h4b2.1.2.2 V0 rZ rTh W0 m d P m2 hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hm20 k pt ⟨hptV0, (hCW pt hpt).1⟩
    dsimp only [opModAdd]; rw [hEl, hE1, hE2]; dsimp only [opStdModAct, opModOfH3Form]
    split_ifs with hk
    · exact (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.2.2.1 m d P (opModToH3Form d m1) (opModToH3Form d m2)
        hP0 (by rw [← hW_cone_eq V0]; exact hm10.2) (by rw [← hW_cone_eq V0]; exact hm20.2) _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · simp
  · intro m d c P v hP hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (p.1, c' * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c' hc' => ⟨hp.1, mul_ne_zero hc' hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hEl := h4b2.1.2.2 V0 rZ rTh W0 m d P (opModSmul c v) hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 (h4c1_opModIsAnalytic_smul hv0) k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hEr := h4b2.1.2.2 V0 rZ rTh W0 m d P v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    dsimp only [opModSmul]; rw [hEl, hEr]; dsimp only [opStdModAct, opModOfH3Form]
    split_ifs with hk
    · exact (hG1.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.2.2.2.1 m d c P (opModToH3Form d v)
        hP0 (by rw [← hW_cone_eq V0]; exact hv0.2) _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · simp


private lemma h4c1_part1_local_tau_at
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {Lam : ℂ} {n1 : ℕ} (O : IndependentOperatorTuple (Fin n1)) (x : MPt)
    (hC1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O))
    (hDarb1 : h4IsDarbouxCalibratedAffine (opToCalibratedAffine O))
    {W_x : Set MPt} (hOWx : IsOpen W_x) (hxWx : x ∈ W_x)
    (hQ_hol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W_x ×ˢ Set.univ) (fun y => O.Q y.1 ab1 ab2 y.2))
    (hSky_x : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (hUOp_eq : ∀ a, O.UOp a = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.UY a})
    (hOOp_eq : ∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b})
    (hModDom_eq : ∀ a q t, (q, t) ∈ O.modDom x a ↔ t ≠ 0 ∧ AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q) a)
    (hPhi_sheaf : ∀ a b, f1IsSheafLocalOpMap (O.UOp b) (O.OOp a b) (O.phiOp a b)
      (f1ContactSymplect (O.phiY a b) (O.cY a b)))
    (hPhi_inv : ∀ a b V_s V_t V_r,
      IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp b →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ O.OOp a b →
      IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s → V_r ⊆ O.OOp b a →
      Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) V_t V_s →
      Set.MapsTo (f1ContactSymplect (O.phiY b a) (O.cY b a)) V_r V_t →
      ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (O.phiOp b a (O.phiOp a b P)) P)
    (V_st : Fin n1 → Set H3ModQ) (rZ_st rTh_st : Fin n1 → ℝ)
    (φ_st φInv_st : Fin n1 → F1PhasePt → F1PhasePt)
    (straight straightInv : Fin n1 → F1ZSym → F1ZSym)
    (hSt : ∀ a : Fin n1,
      IsOpen (V_st a) ∧ 0 < rZ_st a ∧ 0 < rTh_st a ∧
      (∀ q, AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q) a → (![q.1, q.2] : H3ModQ) ∈ V_st a) ∧
      AnalyticOnNhd ℂ (φ_st a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) ∧
      AnalyticOnNhd ℂ (φInv_st a) (O.UOp a) ∧
      Set.MapsTo (φInv_st a) (O.UOp a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) ∧
      (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), φ_st a q ∈ f1ConicSector ∧ φInv_st a (φ_st a q) = q) ∧
      (∀ w ∈ O.UOp a, φ_st a (φInv_st a w) = w) ∧
      (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), ∀ c : ℂ, c ≠ 0 →
        φ_st a (q.1, c • q.2) = ((φ_st a q).1, c • (φ_st a q).2)) ∧
      (∀ w ∈ O.UOp a, ∀ c : ℂ, c ≠ 0 →
        φInv_st a (w.1, c • w.2) = ((φInv_st a w).1, c • (φInv_st a w).2)) ∧
      (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), ∀ v : F1PhasePt,
        ∑ m : Fin 3, (φ_st a q).2 m * (fderiv ℂ (φ_st a) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
      (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a) ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q2) a →
        ∃ t' : ℂ, t' ≠ 0 ∧ φ_st a q = f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q2) a) t') ∧
      f1IsSheafLocalOpMap (O.UOp a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) (straight a) (φ_st a) ∧
      f1IsSheafLocalOpMap (h3Tube (V_st a) (rZ_st a) (rTh_st a)) (O.UOp a) (straightInv a) (φInv_st a) ∧
      (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp a →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
        Set.MapsTo (φ_st a) V_t V_s → Set.MapsTo (φInv_st a) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (straightInv a (straight a P)) P) ∧
      (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ O.UOp a →
        IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
        Set.MapsTo (φInv_st a) V_r V_t → Set.MapsTo (φ_st a) V_i V_r →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight a (straightInv a P)) P))
    (a b : Fin n1) (q0 : H3ModQ)
    (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b) :
    let σ := O.modPatch a
    let τ := O.modPatch b
    let χ : H3ModQ → H3ModQ := fun q => ![(p1p1Coord σ τ (q 0, q 1)).1, (p1p1Coord σ τ (q 0, q 1)).2]
    let χInv : H3ModQ → H3ModQ := fun q => ![(p1p1Coord τ σ (q 0, q 1)).1, (p1p1Coord τ σ (q 0, q 1)).2]
    let Φ : F1PhasePt → F1PhasePt := fun w => φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a w))
    let ΦInv : F1PhasePt → F1PhasePt := fun w => φInv_st a (f1ContactSymplect (O.phiY b a) (O.cY b a) (φ_st b w))
    let ψ : F1ZSym → F1ZSym := fun P => straight a (O.phiOp a b (straightInv b P))
    let ψInv : F1ZSym → F1ZSym := fun Q => straight b (O.phiOp b a (straightInv a Q))
    ∃ (V_t' V_s' : Set H3ModQ) (rZ_s rTh_s rZ' rTh' : ℝ) (lam : H3ModQ → ℂ)
      (τ_loc τInv_loc : OpModSec → OpModSec),
      IsOpen V_t' ∧ IsPreconnected V_t' ∧ q0 ∈ V_t' ∧
      IsOpen V_s' ∧ IsPreconnected V_s' ∧ χ q0 ∈ V_s' ∧
      0 < rZ_s ∧ rZ_s ≤ rZ_st b ∧ 0 < rTh_s ∧ rTh_s ≤ rTh_st b ∧
      0 < rZ' ∧ rZ' ≤ rZ_st a ∧ 0 < rTh' ∧ rTh' ≤ rTh_st a ∧
      (∀ q ∈ V_t', ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x a b) ∧
      (∀ q ∈ V_s', ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x b a) ∧
      Set.MapsTo χ V_t' V_s' ∧
      Set.MapsTo (φ_st a) (h3Tube V_t' rZ' rTh') (O.OOp a b) ∧
      Set.MapsTo (φ_st b) (h3Tube V_s' rZ_s rTh_s) (O.OOp b a) ∧
      f1IsSheafLocalOpMap (h3Tube V_s' rZ_s rTh_s) (h3Tube V_t' rZ' rTh') ψ Φ ∧
      ContinuousOn χ V_t' ∧ ContinuousOn χInv V_s' ∧
      ContinuousOn Φ (h3Tube V_t' rZ' rTh') ∧ ContinuousOn ΦInv (h3Tube V_s' rZ_s rTh_s) ∧
      (∀ pt ∈ h3Tube V_t' rZ' rTh', ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2)) ∧
      (∀ pt ∈ h3Tube V_s' rZ_s rTh_s, ∀ c : ℂ, c ≠ 0 → ΦInv (pt.1, c • pt.2) = ((ΦInv pt).1, c • (ΦInv pt).2)) ∧
      (∀ q ∈ V_t', lam q ≠ 0 ∧ Φ (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q, 0, 0])) ∧
      (∀ q ∈ V_s', χInv q ∈ V_t' → lam (χInv q) ≠ 0 ∧ ΦInv (![0, q 0, q 1], ![1, 0, 0]) = (![0, χInv q 0, χInv q 1], ![(lam (χInv q))⁻¹, 0, 0])) ∧
      (∀ pt ∈ {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ V_t' ∧ p.2 ≠ 0},
        opModPrincipal 0 (τ_loc opModGen0) pt.1 pt.2 = h4P1RootTrans σ τ pt.1) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
        0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
        0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
        Set.MapsTo χ V2 V1 → Set.MapsTo Φ (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1)
          {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V1 ∧ p.2 ≠ 0}
          {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V2 ∧ p.2 ≠ 0}
          h4GermStdModAct h4GermStdModAct ψ τ_loc) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
        0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
        0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
        Set.MapsTo χInv V1 V2 → Set.MapsTo ΦInv (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
        h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2)
          {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V2 ∧ p.2 ≠ 0}
          {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V1 ∧ p.2 ≠ 0}
          h4GermStdModAct h4GermStdModAct ψInv τInv_loc) ∧
      (∀ (V1 V2 : Set H3ModQ),
        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
        Set.MapsTo χ V2 V1 → Set.MapsTo χInv V1 V2 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V1 ∧ p.2 ≠ 0}
        let W2 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V2 ∧ p.2 ≠ 0}
        (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv_loc (τ_loc v)) v) ∧
        (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ_loc (τInv_loc w)) w)) := by
  intro σ τ χ χInv Φ ΦInv ψ ψInv
  have hAt := hC1.1.1
  have hCon := hC1.1.2.1
  dsimp only [opToCalibratedAffine] at hAt hCon hDarb1
  have hcnz : ∀ u v, ∀ y ∈ O.OY u v, O.cY u v y ≠ 0 := by
    intro u v y hy h0
    have h1 := hCon.1.2.2 u v u y hy (hAt.2.2.2.2.1 u v hy)
    rw [h0, mul_zero, hCon.1.2.1 u y ((hAt.2.1 u v).2 hy)] at h1; exact one_ne_zero h1.symm
  have hVov_open : ∀ u v : Fin n1, IsOpen {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x u v} := by
    intro u v
    let su := O.modPatch u; let sv := O.modPatch v
    have hCont_u : Continuous (fun q : H3ModQ => (x, (q 0, q 1))) :=
      continuous_const.prodMk ((continuous_apply 0).prodMk (continuous_apply 1))
    rw [Metric.isOpen_iff]; intro q hq
    have hIn_u := hCont_u.continuousAt.eventually
      (h4c1_atlas_inChart_open hAt (hQ_hol su.1 su.2) (y := (x, (q 0, q 1))) ⟨hxWx, trivial⟩ hq.2.2.2.1)
    have hIn_v := hCont_u.continuousAt.eventually
      (h4c1_atlas_inChart_open hAt (hQ_hol su.1 su.2) (y := (x, (q 0, q 1))) ⟨hxWx, trivial⟩ hq.2.2.2.2.1)
    have h1_ev : ∀ᶠ q' : H3ModQ in 𝓝 q, su.1 ≠ sv.1 → q' 0 ≠ 0 := by
      by_cases h : su.1 = sv.1
      · exact Filter.Eventually.of_forall fun _ hc => absurd h hc
      · filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hq.2.1 h))] with q' hq' _
        exact hq'
    have h2_ev : ∀ᶠ q' : H3ModQ in 𝓝 q, su.2 ≠ sv.2 → q' 1 ≠ 0 := by
      by_cases h : su.2 = sv.2
      · exact Filter.Eventually.of_forall fun _ hc => absurd h hc
      · filter_upwards [(continuous_apply 1).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hq.2.2.1 h))] with q' hq' _
        exact hq'
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hIn_u.and (hIn_v.and (h1_ev.and h2_ev)))
    refine ⟨ε, hε_pos, fun q' hq' => ?_⟩
    obtain ⟨hu', hv', h1', h2'⟩ := hε (Metric.mem_ball.mp hq')
    have hSame := hSky_x.1 su.1 su.2 (q' 0, q' 1) sv.1 sv.2 (p1p1Coord su sv (q' 0, q' 1))
      (h4c1_p1p1Same_coord su sv (q' 0, q' 1) h1' h2')
    have hv'_p : AtlasInChart O.OY (O.Q x sv.1 sv.2 (p1p1Coord su sv (q' 0, q' 1))) v :=
      (hAt.2.2.2.2.2.2.1 _ _ v _ (h4c1_atlas_same_symm hAt hSame).1
        (by rw [(h4c1_atlas_same_symm hAt hSame).2]; exact hv')).1
    have hOv := h4c1_atlas_in_overlap hAt hu' hv'
    exact ⟨(hModDom_eq u _ 1).mpr ⟨one_ne_zero, hu'⟩, h1', h2', hu', hv',
      by rw [hOOp_eq u v]; exact ⟨h4c1_contactToPhase_in_sector _ one_ne_zero,
        by rw [h4c1_phaseToContact_contactToPhase _ one_ne_zero]; exact hOv.1⟩,
      (hModDom_eq v _ 1).mpr ⟨one_ne_zero, hv'_p⟩⟩
  let Vov_ab : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x a b}
  let Vov_ba : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x b a}
  have hχ_map_ov : Set.MapsTo χ Vov_ab Vov_ba := by
    intro q hq
    have h1 : τ.1 ≠ σ.1 → (χ q) 0 ≠ 0 := fun hne => by
      have hne' : σ.1 ≠ τ.1 := Ne.symm hne
      simpa [χ, p1p1Coord, p1FactorCoord, hne'] using inv_ne_zero (hq.2.1 hne')
    have h2 : τ.2 ≠ σ.2 → (χ q) 1 ≠ 0 := fun hne => by
      have hne' : σ.2 ≠ τ.2 := Ne.symm hne
      simpa [χ, p1p1Coord, p1FactorCoord, hne'] using inv_ne_zero (hq.2.2.1 hne')
    have hIn_b : AtlasInChart O.OY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) b :=
      ((hModDom_eq b _ 1).mp hq.2.2.2.2.2.2).2
    have hSame := hSky_x.1 σ.1 σ.2 (q 0, q 1) τ.1 τ.2 (χ q 0, χ q 1)
      (h4c1_p1p1Same_coord σ τ (q 0, q 1) hq.2.1 hq.2.2.1)
    have hIn_a : AtlasInChart O.OY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) a :=
      (hAt.2.2.2.2.2.2.1 _ _ a _ (h4c1_atlas_same_symm hAt hSame).1
        (by rw [(h4c1_atlas_same_symm hAt hSame).2]; exact hq.2.2.2.1)).1
    have hOv := h4c1_atlas_in_overlap hAt hIn_b hIn_a
    have hInv_q : p1p1Coord τ σ (χ q 0, χ q 1) = (q 0, q 1) :=
      h4c1_p1p1Coord_inv σ τ (q 0, q 1) hq.2.1 hq.2.2.1
    exact ⟨hq.2.2.2.2.2.2, h1, h2, hIn_b, hIn_a,
      by rw [hOOp_eq b a]; exact ⟨h4c1_contactToPhase_in_sector _ one_ne_zero,
        by rw [h4c1_phaseToContact_contactToPhase _ one_ne_zero]; exact hOv.1⟩,
      by rw [hInv_q]; exact hq.1⟩
  have hχ_inv_ov : ∀ q ∈ Vov_ab, χInv (χ q) = q := fun q hq => by
    have h := h4c1_p1p1Coord_inv σ τ (q 0, q 1) hq.2.1 hq.2.2.1
    ext m; fin_cases m
    · simpa [χ, χInv] using congrArg Prod.fst h
    · simpa [χ, χInv] using congrArg Prod.snd h
  have hχ_inv_ov' : ∀ q ∈ Vov_ba, χ (χInv q) = q := fun q hq => by
    have h := h4c1_p1p1Coord_inv τ σ (q 0, q 1) hq.2.1 hq.2.2.1
    ext m; fin_cases m
    · simpa [χ, χInv] using congrArg Prod.fst h
    · simpa [χ, χInv] using congrArg Prod.snd h
  -- Obtain open balls V_s around χ q0 and V_t around q0 with tubes mapped into OOp b a / OOp a b
  have hSta := hSt a; have hStb := hSt b
  let q0_s : H3ModQ := χ q0
  have hq0_s : q0_s ∈ Vov_ba := hχ_map_ov hq0
  have hOOp_open : ∀ u v, IsOpen (O.OOp u v) := fun u v => by
    rw [hOOp_eq u v]
    have hSec_open : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    exact h4c1_phaseToContact_continuousOn.isOpen_inter_preimage hSec_open (hAt.2.1 u v).1
  have hTube_shrink_OOp : ∀ (u v : Fin n1) (q : H3ModQ),
      ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x u v →
      ∃ (ε rZ rTh : ℝ), 0 < ε ∧ 0 < rZ ∧ rZ ≤ rZ_st u ∧ 0 < rTh ∧ rTh ≤ rTh_st u ∧
        Metric.ball q ε ⊆ {p | ((p 0, p 1), (1 : ℂ)) ∈ opModDomOv O x u v} ∧
        Metric.ball q ε ⊆ V_st u ∧
        Set.MapsTo (φ_st u) (h3Tube (Metric.ball q ε) rZ rTh) (O.OOp u v) := by
    intro u v q hq
    have hStu := hSt u
    let pt_q : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
    have hqV : q ∈ V_st u := by
      have h := hStu.2.2.2.1 (q 0, q 1) hq.2.2.2.1
      have hqeq : (![q 0, q 1] : H3ModQ) = q := by ext m; fin_cases m <;> rfl
      rwa [hqeq] at h
    have hpt_mem : pt_q ∈ h3Tube (V_st u) (rZ_st u) (rTh_st u) :=
      ⟨one_ne_zero, by have : h3BaseQ pt_q = q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hqV,
       by simp [pt_q, hStu.2.1], by simp [pt_q, hStu.2.2.1], by simp [pt_q, hStu.2.2.1]⟩
    obtain ⟨t', ht'_ne, hφ_q⟩ := hStu.2.2.2.2.2.2.2.2.2.2.2.2.1 pt_q
      ⟨hpt_mem, ⟨by simp [pt_q], by simp [pt_q], by simp [pt_q], by simp [pt_q]⟩⟩ hq.2.2.2.1
    have hφ_in_O : φ_st u pt_q ∈ O.OOp u v := by
      rw [hφ_q, hOOp_eq u v]
      have hq2 : (h3BaseQ pt_q 0, h3BaseQ pt_q 1) = (q 0, q 1) := rfl
      rw [hq2]; exact ⟨h4c1_contactToPhase_in_sector _ ht'_ne,
        by rw [h4c1_phaseToContact_contactToPhase _ ht'_ne]; exact (h4c1_atlas_in_overlap hAt hq.2.2.2.1 hq.2.2.2.2.1).1⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hStu.2.2.2.2.1 pt_q hpt_mem).continuousAt.preimage_mem_nhds ((hOOp_open u v).mem_nhds hφ_in_O))
    obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.isOpen_iff.mp (hVov_open u v) q hq
    obtain ⟨ε2, hε2_pos, hε2⟩ := Metric.isOpen_iff.mp hStu.1 q hqV
    let ε := min (min ε1 ε2) (δ / 2); let rZ := min (rZ_st u) (δ / 2); let rTh := min (rTh_st u) (δ / 2)
    have hε_pos : 0 < ε := lt_min (lt_min hε1_pos hε2_pos) (half_pos hδ_pos)
    refine ⟨ε, rZ, rTh, hε_pos, lt_min hStu.2.1 (half_pos hδ_pos), min_le_left _ _,
      lt_min hStu.2.2.1 (half_pos hδ_pos), min_le_left _ _,
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hε1,
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hε2, fun w hw => ?_⟩
    have hw_big : w ∈ h3Tube (V_st u) (rZ_st u) (rTh_st u) :=
      ⟨hw.1, hε2 (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw.2.1),
       lt_of_lt_of_le hw.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _),
       lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
    have hp0 : w.2 0 ≠ 0 := hw.1
    let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
    have hdist : dist wn pt_q < δ := by
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · rw [dist_pi_lt_iff hδ_pos]; intro m; fin_cases m
        · simpa [wn, pt_q, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
      · rw [dist_pi_lt_iff hδ_pos]; intro m; fin_cases m
        · simp [wn, pt_q, inv_mul_cancel₀ hp0, hδ_pos]
        · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
          simpa [wn, pt_q, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
          simpa [wn, pt_q, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
    have hMem := hδ hdist
    have hHom := hStu.2.2.2.2.2.2.2.2.2.1 w hw_big (w.2 0)⁻¹ (inv_ne_zero hp0)
    dsimp only [wn] at hMem; rw [hHom, hOOp_eq u v] at hMem; rw [hOOp_eq u v]
    refine ⟨(hStu.2.2.2.2.2.2.2.1 w hw_big).1, ?_⟩
    simpa only [h4c1_phaseToContact_conic (inv_ne_zero hp0)] using hMem.2
  obtain ⟨ε_s, rZ_s, rTh_s, hεs_pos, hrZs_pos, hrZs_le, hrThs_pos, hrThs_le, hVs_ov, hVs_st, hφb_OOp⟩ :=
    hTube_shrink_OOp b a q0_s hq0_s
  let V_s : Set H3ModQ := Metric.ball q0_s ε_s
  obtain ⟨ε_t0, rZ_t0, rTh_t0, hεt0_pos, hrZt0_pos, hrZt0_le, hrTht0_pos, hrTht0_le, hVt0_ov, hVt0_st, hφa_OOp0⟩ :=
    hTube_shrink_OOp a b q0 hq0
  -- Analyticity of Φ on h3Tube (ball q0 ε_t0) rZ_t0 rTh_t0 and ΦInv on h3Tube V_s rZ_s rTh_s
  have hSym_ab_ana_liouv := h4c1_symplect_analytic_and_liouville (U := O.OOp a b) (V := O.OY a b)
    (Phi := O.phiY a b) (c := O.cY a b)
    (fun _ h => by rw [hOOp_eq] at h; exact h.1)
    (fun _ h => by rw [hOOp_eq] at h; exact h.2)
    (h4c1_diffOn_pi_to_analyticOnNhd (hAt.2.1 a b).1 (hAt.2.2.2.1 a b))
    (h4c1_diffOn_to_analyticOnNhd (hAt.2.1 a b).1 (hCon.1.1 a b))
    (hcnz a b)
    (fun y hy w => by
      have h1 := hCon.2.2.2.2 a b y hy w
      rwa [hDarb1 b (O.phiY a b y) ((hAt.2.1 b a).2 (hAt.2.2.2.2.1 a b hy)),
        hDarb1 a y ((hAt.2.1 a b).2 hy)] at h1)
  have hSym_ba_ana_liouv := h4c1_symplect_analytic_and_liouville (U := O.OOp b a) (V := O.OY b a)
    (Phi := O.phiY b a) (c := O.cY b a)
    (fun _ h => by rw [hOOp_eq] at h; exact h.1)
    (fun _ h => by rw [hOOp_eq] at h; exact h.2)
    (h4c1_diffOn_pi_to_analyticOnNhd (hAt.2.1 b a).1 (hAt.2.2.2.1 b a))
    (h4c1_diffOn_to_analyticOnNhd (hAt.2.1 b a).1 (hCon.1.1 b a))
    (hcnz b a)
    (fun y hy w => by
      have h1 := hCon.2.2.2.2 b a y hy w
      rwa [hDarb1 a (O.phiY b a y) ((hAt.2.1 a b).2 (hAt.2.2.2.2.1 b a hy)),
        hDarb1 b y ((hAt.2.1 b a).2 hy)] at h1)
  have hSym_maps : ∀ u v, Set.MapsTo (f1ContactSymplect (O.phiY u v) (O.cY u v)) (O.OOp u v) (O.OOp v u) := by
    intro u v w hw; rw [hOOp_eq] at hw ⊢
    have hcnz_w := hcnz u v _ hw.2
    have hp0 : (f1ContactSymplect (O.phiY u v) (O.cY u v) w).2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hcnz_w) hw.1
    exact ⟨hp0, by rw [h4c1_phaseToContact_symplect _ _ hw.1 hcnz_w]; exact hAt.2.2.2.2.1 u v hw.2⟩
  have hSym_inv : ∀ u v, ∀ w ∈ O.OOp u v,
      f1ContactSymplect (O.phiY v u) (O.cY v u) (f1ContactSymplect (O.phiY u v) (O.cY u v) w) = w := by
    intro u v w hw; rw [hOOp_eq] at hw
    have hcnz_w := hcnz u v _ hw.2
    have hcnz_vu := hcnz v u _ (hAt.2.2.2.2.1 u v hw.2)
    have hc_prod : O.cY v u (O.phiY u v (f1PhaseToContact w)) * O.cY u v (f1PhaseToContact w) = 1 := by
      have h1 := hCon.1.2.2 u v u (f1PhaseToContact w) hw.2 (hAt.2.2.2.2.1 u v hw.2)
      rwa [hCon.1.2.1 u _ ((hAt.2.1 u v).2 hw.2)] at h1
    rw [h4c1_symplect_comp hw.1 hcnz_w]
    have h1 : O.phiY v u (O.phiY u v (f1PhaseToContact w)) = f1PhaseToContact w := hAt.2.2.2.2.2.1 u v _ hw.2
    dsimp only [f1ContactSymplect]; rw [h1, hc_prod, inv_one, one_mul]
    exact Prod.ext (by ext m; fin_cases m <;> rfl)
      (by ext m; fin_cases m <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hw.1])
  have hTube_t0_sub : h3Tube (Metric.ball q0 ε_t0) rZ_t0 rTh_t0 ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) :=
    fun w hw => ⟨hw.1, hVt0_st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZt0_le,
      lt_of_lt_of_le hw.2.2.2.1 hrTht0_le, lt_of_lt_of_le hw.2.2.2.2 hrTht0_le⟩
  have hTube_s_sub : h3Tube V_s rZ_s rTh_s ⊆ h3Tube (V_st b) (rZ_st b) (rTh_st b) :=
    fun w hw => ⟨hw.1, hVs_st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZs_le,
      lt_of_lt_of_le hw.2.2.2.1 hrThs_le, lt_of_lt_of_le hw.2.2.2.2 hrThs_le⟩
  have hΦ_ana0 : AnalyticOnNhd ℂ Φ (h3Tube (Metric.ball q0 ε_t0) rZ_t0 rTh_t0) := fun w hw =>
    (hStb.2.2.2.2.2.1 _ (by rw [hUOp_eq]; have h := hSym_maps a b (hφa_OOp0 hw); rw [hOOp_eq] at h; exact ⟨h.1, (hAt.2.1 b a).2 h.2⟩)).comp
      ((hSym_ab_ana_liouv.1 _ (hφa_OOp0 hw)).comp (hSta.2.2.2.2.1 w (hTube_t0_sub hw)))
  have hΦInv_ana : AnalyticOnNhd ℂ ΦInv (h3Tube V_s rZ_s rTh_s) := fun w hw =>
    (hSta.2.2.2.2.2.1 _ (by rw [hUOp_eq]; have h := hSym_maps b a (hφb_OOp hw); rw [hOOp_eq] at h; exact ⟨h.1, (hAt.2.1 a b).2 h.2⟩)).comp
      ((hSym_ba_ana_liouv.1 _ (hφb_OOp hw)).comp (hStb.2.2.2.2.1 w (hTube_s_sub hw)))
  -- Compute lam q and Φ (![0, q 0, q 1], ![t, 0, 0]) explicitly on Metric.ball q0 ε_t0
  let lam : H3ModQ → ℂ := fun q =>
    ((φ_st b (![0, χ q 0, χ q 1], ![1, 0, 0])).2 0)⁻¹ *
      (O.cY a b (atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a))⁻¹ *
      (φ_st a (![0, q 0, q 1], ![1, 0, 0])).2 0
  have hLam_prop : ∀ q ∈ Metric.ball q0 ε_t0, lam q ≠ 0 ∧
      ∀ t : ℂ, t ≠ 0 → Φ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0]) := by
    intro q hq
    have hq_ov := hVt0_ov hq
    have hqs_ov := hχ_map_ov hq_ov
    have hqaV : q ∈ V_st a := hVt0_st hq
    have hqbV : χ q ∈ V_st b := by
      have h := hStb.2.2.2.1 (χ q 0, χ q 1) hqs_ov.2.2.2.1
      have heq : (![χ q 0, χ q 1] : H3ModQ) = χ q := by ext m; fin_cases m <;> rfl
      rwa [heq] at h
    let pt_a1 : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
    let pt_b1 : F1PhasePt := (![0, χ q 0, χ q 1], ![1, 0, 0])
    have hpta_mem : pt_a1 ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a) :=
      ⟨one_ne_zero, by have : h3BaseQ pt_a1 = q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hqaV,
       by simp [pt_a1, hSta.2.1], by simp [pt_a1, hSta.2.2.1], by simp [pt_a1, hSta.2.2.1]⟩
    have hptb_mem : pt_b1 ∈ h3Tube (V_st b) (rZ_st b) (rTh_st b) :=
      ⟨one_ne_zero, by have : h3BaseQ pt_b1 = χ q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hqbV,
       by simp [pt_b1, hStb.2.1], by simp [pt_b1, hStb.2.2.1], by simp [pt_b1, hStb.2.2.1]⟩
    obtain ⟨ta, hta_ne, hφa1⟩ := hSta.2.2.2.2.2.2.2.2.2.2.2.2.1 pt_a1
      ⟨hpta_mem, ⟨by simp [pt_a1], by simp [pt_a1], by simp [pt_a1], by simp [pt_a1]⟩⟩ hq_ov.2.2.2.1
    obtain ⟨tb, htb_ne, hφb1⟩ := hStb.2.2.2.2.2.2.2.2.2.2.2.2.1 pt_b1
      ⟨hptb_mem, ⟨by simp [pt_b1], by simp [pt_b1], by simp [pt_b1], by simp [pt_b1]⟩⟩ hqs_ov.2.2.2.1
    have hta_eq : (φ_st a pt_a1).2 0 = ta := by rw [hφa1]; rfl
    have htb_eq : (φ_st b pt_b1).2 0 = tb := by rw [hφb1]; rfl
    have hOv_ab := h4c1_atlas_in_overlap hAt hq_ov.2.2.2.1 hq_ov.2.2.2.2.1
    have hSameQ := hSky_x.1 σ.1 σ.2 (q 0, q 1) τ.1 τ.2 (χ q 0, χ q 1)
      (h4c1_p1p1Same_coord σ τ (q 0, q 1) hq_ov.2.1 hq_ov.2.2.1)
    have hyb_eq : O.phiY a b (atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a) =
        atlasCoord O.phiY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) b := by
      rw [hOv_ab.2]
      have h := (hAt.2.2.2.2.2.2.1 _ _ b _ (h4c1_atlas_same_symm hAt hSameQ).1
        (by rw [(h4c1_atlas_same_symm hAt hSameQ).2]; exact hq_ov.2.2.2.2.1)).2
      rw [(h4c1_atlas_same_symm hAt hSameQ).2] at h; exact h
    have hcnz_q := hcnz a b _ hOv_ab.1
    have hlam_ne : lam q ≠ 0 := by
      dsimp only [lam]; rw [hta_eq, htb_eq]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero htb_ne) (inv_ne_zero hcnz_q)) hta_ne
    refine ⟨hlam_ne, fun t ht => ?_⟩
    have hpt_a_t : (![0, q 0, q 1], ![t, 0, 0]) = (pt_a1.1, t • pt_a1.2) :=
      Prod.ext rfl (by ext m; fin_cases m <;> simp [pt_a1])
    have hpt_b_t : (![0, χ q 0, χ q 1], ![lam q * t, 0, 0]) = (pt_b1.1, (lam q * t) • pt_b1.2) :=
      Prod.ext rfl (by ext m; fin_cases m <;> simp [pt_b1])
    have hφa_t : φ_st a (![0, q 0, q 1], ![t, 0, 0]) =
        f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a) (t * ta) := by
      rw [hpt_a_t, hSta.2.2.2.2.2.2.2.2.2.1 pt_a1 hpta_mem t ht, hφa1]
      refine Prod.ext rfl (by
        ext m; fin_cases m
        · change t * ta = t * ta; rfl
        · change t * (ta * atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a 2) =
            t * ta * atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a 2; ring
        · change t * (ta * atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a 3) =
            t * ta * atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a 3; ring)
    have hSym_t : f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a (![0, q 0, q 1], ![t, 0, 0])) =
        f1ContactToPhase (atlasCoord O.phiY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) b)
          ((O.cY a b (atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a))⁻¹ * (t * ta)) := by
      rw [hφa_t]; dsimp only [f1ContactSymplect]
      rw [h4c1_phaseToContact_contactToPhase _ (mul_ne_zero ht hta_ne), hyb_eq]; rfl
    have hφb_eq : φ_st b (![0, χ q 0, χ q 1], ![lam q * t, 0, 0]) =
        f1ContactToPhase (atlasCoord O.phiY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) b)
          ((O.cY a b (atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a))⁻¹ * (t * ta)) := by
      rw [hpt_b_t, hStb.2.2.2.2.2.2.2.2.2.1 pt_b1 hptb_mem (lam q * t) (mul_ne_zero hlam_ne ht), hφb1]
      have hsc : lam q * t * tb = (O.cY a b (atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0, q 1)) a))⁻¹ * (t * ta) := by
        dsimp only [lam]; rw [hta_eq, htb_eq]; field_simp [htb_ne, hcnz_q]
      refine Prod.ext rfl (by
        ext m; fin_cases m
        · change lam q * t * tb = _; exact hsc
        · change lam q * t * (tb * atlasCoord O.phiY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) b 2) =
            _ * atlasCoord O.phiY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) b 2; rw [← hsc]; ring
        · change lam q * t * (tb * atlasCoord O.phiY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) b 3) =
            _ * atlasCoord O.phiY (O.Q x τ.1 τ.2 (χ q 0, χ q 1)) b 3; rw [← hsc]; ring)
    have hptb_t_mem : (![0, χ q 0, χ q 1], ![lam q * t, 0, 0]) ∈ h3Tube (V_st b) (rZ_st b) (rTh_st b) := by
      rw [hpt_b_t]; exact (h4c1_h3Tube_open_conic hStb.1 hStb.2.1 hStb.2.2.1).2.1 pt_b1 hptb_mem _ (mul_ne_zero hlam_ne ht)
    dsimp only [Φ]; rw [hSym_t, ← hφb_eq, (hStb.2.2.2.2.2.2.2.1 _ hptb_t_mem).2]
  -- Shrink V_t ⊆ Metric.ball q0 ε_t0 so χ(V_t) ⊆ V_s and Φ(h3Tube V_t rZ_t rTh_t) ⊆ h3Tube V_s rZ_s rTh_s
  have hχ_ana : AnalyticOnNhd ℂ χ (Metric.ball q0 ε_t0) := by
    intro q hq; have hq_ov := hVt0_ov hq
    refine h4c1_analyticAt_pi fun m => ?_; fin_cases m
    · change AnalyticAt ℂ (fun z : H3ModQ => if σ.1 = τ.1 then z 0 else (z 0)⁻¹) q
      by_cases h : σ.1 = τ.1
      · simp only [h, ↓reduceIte]; exact (h4c1_proj 2 0).analyticAt q
      · simp only [h, ↓reduceIte]; exact ((h4c1_proj 2 0).analyticAt q).inv (hq_ov.2.1 h)
    · change AnalyticAt ℂ (fun z : H3ModQ => if σ.2 = τ.2 then z 1 else (z 1)⁻¹) q
      by_cases h : σ.2 = τ.2
      · simp only [h, ↓reduceIte]; exact (h4c1_proj 2 1).analyticAt q
      · simp only [h, ↓reduceIte]; exact ((h4c1_proj 2 1).analyticAt q).inv (hq_ov.2.2.1 h)
  have hχInv_ana : AnalyticOnNhd ℂ χInv V_s := by
    intro q hq; have hq_ov := hVs_ov hq
    refine h4c1_analyticAt_pi fun m => ?_; fin_cases m
    · change AnalyticAt ℂ (fun z : H3ModQ => if τ.1 = σ.1 then z 0 else (z 0)⁻¹) q
      by_cases h : τ.1 = σ.1
      · simp only [h, ↓reduceIte]; exact (h4c1_proj 2 0).analyticAt q
      · simp only [h, ↓reduceIte]; exact ((h4c1_proj 2 0).analyticAt q).inv (hq_ov.2.1 h)
    · change AnalyticAt ℂ (fun z : H3ModQ => if τ.2 = σ.2 then z 1 else (z 1)⁻¹) q
      by_cases h : τ.2 = σ.2
      · simp only [h, ↓reduceIte]; exact (h4c1_proj 2 1).analyticAt q
      · simp only [h, ↓reduceIte]; exact ((h4c1_proj 2 1).analyticAt q).inv (hq_ov.2.2.1 h)
  let pt0_t : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  have hpt0_t_mem : pt0_t ∈ h3Tube (Metric.ball q0 ε_t0) rZ_t0 rTh_t0 :=
    ⟨one_ne_zero, by have : h3BaseQ pt0_t = q0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact Metric.mem_ball_self hεt0_pos,
     by simp [pt0_t, hrZt0_pos], by simp [pt0_t, hrTht0_pos], by simp [pt0_t, hrTht0_pos]⟩
  have hΦ_pt0_s : Φ pt0_t ∈ h3Tube V_s rZ_s rTh_s := by
    have hL := hLam_prop q0 (Metric.mem_ball_self hεt0_pos)
    rw [hL.2 1 one_ne_zero, mul_one]
    exact ⟨hL.1, by have : h3BaseQ (![0, χ q0 0, χ q0 1], ![lam q0, 0, 0]) = q0_s := (by ext m; fin_cases m <;> rfl); rw [this]; exact Metric.mem_ball_self hεs_pos,
      by simp [hrZs_pos], by simp [hrThs_pos], by simp [hrThs_pos]⟩
  obtain ⟨δ_Φ, hδΦ_pos, hδΦ⟩ := Metric.eventually_nhds_iff.mp
    ((hΦ_ana0 pt0_t hpt0_t_mem).continuousAt.preimage_mem_nhds
      ((h4c1_h3Tube_open_conic Metric.isOpen_ball hrZs_pos hrThs_pos).1.mem_nhds hΦ_pt0_s))
  obtain ⟨ε_χ, hεχ_pos, hεχ⟩ := Metric.eventually_nhds_iff.mp
    ((hχ_ana q0 (Metric.mem_ball_self hεt0_pos)).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds q0_s hεs_pos))
  let ε_t := min (min ε_t0 ε_χ) (δ_Φ / 2)
  let rZ_t := min rZ_t0 (δ_Φ / 2)
  let rTh_t := min rTh_t0 (δ_Φ / 2)
  have hεt_pos : 0 < ε_t := lt_min (lt_min hεt0_pos hεχ_pos) (half_pos hδΦ_pos)
  have hrZt_pos : 0 < rZ_t := lt_min hrZt0_pos (half_pos hδΦ_pos)
  have hrTht_pos : 0 < rTh_t := lt_min hrTht0_pos (half_pos hδΦ_pos)
  let V_t : Set H3ModQ := Metric.ball q0 ε_t
  have hVt_sub0 : V_t ⊆ Metric.ball q0 ε_t0 := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hTube_t_sub0 : h3Tube V_t rZ_t rTh_t ⊆ h3Tube (Metric.ball q0 ε_t0) rZ_t0 rTh_t0 := fun w hw =>
    ⟨hw.1, hVt_sub0 hw.2.1, lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
  have hMap_χ : Set.MapsTo χ V_t V_s := fun q hq =>
    hεχ (lt_of_lt_of_le (Metric.mem_ball.mp hq) ((min_le_left _ _).trans (min_le_right _ _)))
  have hΦ_hom : ∀ pt ∈ h3Tube (Metric.ball q0 ε_t0) rZ_t0 rTh_t0, ∀ c : ℂ, c ≠ 0 →
      Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2) := fun pt hpt c hc => by
    dsimp only [Φ]
    rw [hSta.2.2.2.2.2.2.2.2.2.1 pt (hTube_t0_sub hpt) c hc, h4c1_symplect_conic _ _ hc,
      hStb.2.2.2.2.2.2.2.2.2.2.1 _ (by
        have h := hSym_maps a b (hφa_OOp0 hpt); rw [hUOp_eq]; rw [hOOp_eq] at h; exact ⟨h.1, (hAt.2.1 b a).2 h.2⟩) c hc]
  have hΦInv_hom : ∀ pt ∈ h3Tube V_s rZ_s rTh_s, ∀ c : ℂ, c ≠ 0 →
      ΦInv (pt.1, c • pt.2) = ((ΦInv pt).1, c • (ΦInv pt).2) := fun pt hpt c hc => by
    dsimp only [ΦInv]
    rw [hStb.2.2.2.2.2.2.2.2.2.1 pt (hTube_s_sub hpt) c hc, h4c1_symplect_conic _ _ hc,
      hSta.2.2.2.2.2.2.2.2.2.2.1 _ (by
        have h := hSym_maps b a (hφb_OOp hpt); rw [hUOp_eq]; rw [hOOp_eq] at h; exact ⟨h.1, (hAt.2.1 a b).2 h.2⟩) c hc]
  have hMap_Φ : Set.MapsTo Φ (h3Tube V_t rZ_t rTh_t) (h3Tube V_s rZ_s rTh_s) := by
    intro w hw
    have hp0 := hw.1
    let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
    have hdist : dist wn pt0_t < δ_Φ := by
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · rw [dist_pi_lt_iff hδΦ_pos]; intro m; fin_cases m
        · simpa [wn, pt0_t, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδΦ_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q0 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδΦ_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q0 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδΦ_pos).le)
      · rw [dist_pi_lt_iff hδΦ_pos]; intro m; fin_cases m
        · simp [wn, pt0_t, inv_mul_cancel₀ hp0, hδΦ_pos]
        · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh_t := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
          simpa [wn, pt0_t, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδΦ_pos).le)
        · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh_t := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
          simpa [wn, pt0_t, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδΦ_pos).le)
    have hMem := hδΦ hdist
    have hHom := hΦ_hom w (hTube_t_sub0 hw) (w.2 0)⁻¹ (inv_ne_zero hp0)
    dsimp only [wn] at hMem; rw [hHom] at hMem
    have hC := (h4c1_h3Tube_open_conic Metric.isOpen_ball hrZs_pos hrThs_pos).2.1 _ hMem (w.2 0) hp0
    simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC
  have hΦ_inv_pt : ∀ pt ∈ h3Tube V_t rZ_t rTh_t, ΦInv (Φ pt) = pt := fun pt hpt => by
    have h1 := hφa_OOp0 (hTube_t_sub0 hpt)
    have h2 : f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt) ∈ O.UOp b := by
      have h := hSym_maps a b h1; rw [hUOp_eq]; rw [hOOp_eq] at h; exact ⟨h.1, (hAt.2.1 b a).2 h.2⟩
    dsimp only [ΦInv, Φ]
    rw [hStb.2.2.2.2.2.2.2.2.1 _ h2, hSym_inv a b _ h1, (hSta.2.2.2.2.2.2.2.1 pt (hTube_t0_sub (hTube_t_sub0 hpt))).2]
  have hΦ_liouv : ∀ pt ∈ h3Tube V_t rZ_t rTh_t, ∀ v : F1PhasePt,
      ∑ m : Fin 3, (Φ pt).2 m * (fderiv ℂ Φ pt v).1 m = ∑ m : Fin 3, pt.2 m * v.1 m := by
    intro pt hpt v
    have h1 := hφa_OOp0 (hTube_t_sub0 hpt)
    have h2 := hSym_maps a b h1
    have h2U : f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt) ∈ O.UOp b := by
      rw [hUOp_eq]; rw [hOOp_eq] at h2; exact ⟨h2.1, (hAt.2.1 b a).2 h2.2⟩
    have hDiff_a : DifferentiableAt ℂ (φ_st a) pt := (hSta.2.2.2.2.1 pt (hTube_t0_sub (hTube_t_sub0 hpt))).differentiableAt
    have hDiff_s : DifferentiableAt ℂ (f1ContactSymplect (O.phiY a b) (O.cY a b)) (φ_st a pt) :=
      (hSym_ab_ana_liouv.1 _ h1).differentiableAt
    have hDiff_bi : DifferentiableAt ℂ (φInv_st b) (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt)) :=
      (hStb.2.2.2.2.2.1 _ h2U).differentiableAt
    have hDiff_b : DifferentiableAt ℂ (φ_st b) (Φ pt) :=
      (hStb.2.2.2.2.1 (Φ pt) (hTube_s_sub (hMap_Φ hpt))).differentiableAt
    have hUOp_b_open : IsOpen (O.UOp b) := by
      rw [hUOp_eq]
      exact h4c1_phaseToContact_continuousOn.isOpen_inter_preimage
        (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) (hAt.1 b)
    have hComp_id : (fun w => φ_st b (φInv_st b w)) =ᶠ[𝓝 (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt))] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨O.UOp b, hUOp_b_open.mem_nhds h2U,
        fun w hw => hStb.2.2.2.2.2.2.2.2.1 w hw⟩
    have hL_bi : ∀ u : F1PhasePt,
        ∑ m : Fin 3, (Φ pt).2 m * (fderiv ℂ (φInv_st b) (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt)) u).1 m =
          ∑ m : Fin 3, (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt)).2 m * u.1 m := by
      intro u
      have hChain := (HasFDerivAt.comp (f := φInv_st b) (g := φ_st b)
        (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt)) hDiff_b.hasFDerivAt hDiff_bi.hasFDerivAt).fderiv
      have hId : fderiv ℂ (fun w => φ_st b (φInv_st b w))
            (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt)) =
          fderiv ℂ id (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt)) :=
        hComp_id.fderiv_eq
      rw [fderiv_id] at hId
      have hEval : fderiv ℂ (φ_st b) (Φ pt) (fderiv ℂ (φInv_st b) (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt)) u) = u := by
        have h := congrArg (fun L => L u) (hChain.symm.trans hId)
        simpa [ContinuousLinearMap.comp_apply] using h
      have hLb := hStb.2.2.2.2.2.2.2.2.2.2.2.1 (Φ pt) (hTube_s_sub (hMap_Φ hpt))
        (fderiv ℂ (φInv_st b) (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt)) u)
      rw [hEval, hStb.2.2.2.2.2.2.2.2.1 _ h2U] at hLb
      exact hLb.symm
    have hFderiv_Φ : fderiv ℂ Φ pt v =
        fderiv ℂ (φInv_st b) (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a pt))
          (fderiv ℂ (f1ContactSymplect (O.phiY a b) (O.cY a b)) (φ_st a pt) (fderiv ℂ (φ_st a) pt v)) := by
      have h := (hDiff_bi.hasFDerivAt.comp pt (hDiff_s.hasFDerivAt.comp pt hDiff_a.hasFDerivAt)).fderiv
      exact congrArg (fun L => L v) h
    rw [hFderiv_Φ, hL_bi, hSym_ab_ana_liouv.2 _ h1, hSta.2.2.2.2.2.2.2.2.2.2.2.1 pt (hTube_t0_sub (hTube_t_sub0 hpt)) v]
  -- Analyticity of lam and J on V_t
  have hlam_ana : AnalyticOnNhd ℂ lam V_t := by
    intro q hq
    have hq_ov := hVt0_ov (hVt_sub0 hq)
    have hqs_ov := hχ_map_ov hq_ov
    have hCont_pt : ∀ (f : H3ModQ → H3ModQ), AnalyticAt ℂ f q →
        AnalyticAt ℂ (fun z : H3ModQ => (![0, f z 0, f z 1], ![1, 0, 0]) : H3ModQ → F1PhasePt) q := fun f hf =>
      (h4c1_analyticAt_pi fun m => by
        fin_cases m
        · exact analyticAt_const
        · dsimp only; exact ((h4c1_proj 2 0).analyticAt (f q)).comp hf
        · dsimp only; exact ((h4c1_proj 2 1).analyticAt (f q)).comp hf).prod analyticAt_const
    have hta_ana : AnalyticAt ℂ (fun z => (φ_st a (![0, z 0, z 1], ![1, 0, 0])).2 0) q :=
      ((h4c1_proj 3 0).analyticAt _).comp
        (analyticAt_snd.comp ((hSta.2.2.2.2.1 _ ⟨one_ne_zero, by
          have : h3BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by ext m; fin_cases m <;> rfl
          rw [this]; exact hVt0_st (hVt_sub0 hq),
          by simp [hSta.2.1], by simp [hSta.2.2.1], by simp [hSta.2.2.1]⟩).comp (hCont_pt id analyticAt_id)))
    have htb_ana : AnalyticAt ℂ (fun z => (φ_st b (![0, χ z 0, χ z 1], ![1, 0, 0])).2 0) q :=
      ((h4c1_proj 3 0).analyticAt _).comp
        (analyticAt_snd.comp ((hStb.2.2.2.2.1 _ ⟨one_ne_zero, by
          have : h3BaseQ (![0, χ q 0, χ q 1], ![1, 0, 0]) = χ q := by ext m; fin_cases m <;> rfl
          rw [this]; exact hVs_st (hMap_χ hq),
          by simp [hStb.2.1], by simp [hStb.2.2.1], by simp [hStb.2.2.1]⟩).comp (hCont_pt χ (hχ_ana q (hVt_sub0 hq)))))
    have htb_ne : (φ_st b (![0, χ q 0, χ q 1], ![1, 0, 0])).2 0 ≠ 0 := by
      have h := (hStb.2.2.2.2.2.2.2.1 (![0, χ q 0, χ q 1], ![1, 0, 0])
        ⟨one_ne_zero, by have : h3BaseQ (![0, χ q 0, χ q 1], ![1, 0, 0]) = χ q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hVs_st (hMap_χ hq),
         by simp [hStb.2.1], by simp [hStb.2.2.1], by simp [hStb.2.2.1]⟩).1
      exact h
    have hQ_a_ana : AnalyticAt ℂ (fun z : H3ModQ => atlasCoord O.phiY (O.Q x σ.1 σ.2 (z 0, z 1)) a) q := by
      have hO_in := h4c1_atlas_inChart_open hAt (hQ_hol σ.1 σ.2) (y := (x, (q 0, q 1))) ⟨hxWx, trivial⟩ hq_ov.2.2.2.1
      have hDiff_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, (q 0, q 1)),
          DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q y.1 σ.1 σ.2 y.2) a) p := by
        filter_upwards [(hOWx.prod isOpen_univ).mem_nhds ⟨hxWx, trivial⟩, hO_in] with p hpW hpIn
        exact h4c1_atlasCoord_diffAt hAt (hQ_hol σ.1 σ.2) (y := p) hpW hpIn
      obtain ⟨U_p, hUp_sub, hUp_open, hp_in⟩ := mem_nhds_iff.mp hDiff_ev
      have hAna_p : AnalyticAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q y.1 σ.1 σ.2 y.2) a) (x, (q 0, q 1)) :=
        (h4c1_diffOn_pi_to_analyticOnNhd hUp_open (fun p hp => (hUp_sub hp).differentiableWithinAt)) _ hp_in
      exact AnalyticAt.comp (g := fun y : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q y.1 σ.1 σ.2 y.2) a)
        (f := fun z : H3ModQ => (x, (z 0, z 1))) hAna_p
        (h4c1_analyticAt_prodMk (f := fun _ : H3ModQ => x) analyticAt_const
          (h4c1_analyticAt_prodMk ((h4c1_proj 2 0).analyticAt q) ((h4c1_proj 2 1).analyticAt q)))
    have hc_ab_ana : AnalyticAt ℂ (fun z => O.cY a b (atlasCoord O.phiY (O.Q x σ.1 σ.2 (z 0, z 1)) a)) q :=
      AnalyticAt.comp (g := O.cY a b) (f := fun z : H3ModQ => atlasCoord O.phiY (O.Q x σ.1 σ.2 (z 0, z 1)) a)
        (h4c1_diffOn_to_analyticOnNhd (hAt.2.1 a b).1 (hCon.1.1 a b) _
          (h4c1_atlas_in_overlap hAt hq_ov.2.2.2.1 hq_ov.2.2.2.2.1).1) hQ_a_ana
    have hc_ab_ne := hcnz a b _ (h4c1_atlas_in_overlap hAt hq_ov.2.2.2.1 hq_ov.2.2.2.2.1).1
    exact ((htb_ana.inv htb_ne).mul (hc_ab_ana.inv hc_ab_ne)).mul hta_ana
  let J : H3ModQ → ℂ := fun q => h4P1RootTrans σ τ (q 0, q 1)
  have hJ_ana : AnalyticOnNhd ℂ J V_t := by
    intro q hq; have hq_ov := hVt0_ov (hVt_sub0 hq)
    dsimp only [J, h4P1RootTrans]
    have hf1 : AnalyticAt ℂ (fun z : H3ModQ => if σ.1 = τ.1 then (1 : ℂ) else (h4P1Phase σ.1 / h4P1Phase τ.1) * (z 0)⁻¹) q := by
      split_ifs with h
      · exact analyticAt_const
      · exact analyticAt_const.mul (((h4c1_proj 2 0).analyticAt q).inv (hq_ov.2.1 h))
    have hf2 : AnalyticAt ℂ (fun z : H3ModQ => if σ.2 = τ.2 then (1 : ℂ) else (h4P1Phase σ.2 / h4P1Phase τ.2) * (z 1)⁻¹) q := by
      split_ifs with h
      · exact analyticAt_const
      · exact analyticAt_const.mul (((h4c1_proj 2 1).analyticAt q).inv (hq_ov.2.2.1 h))
    exact hf1.mul hf2
  -- Sheaf-local op map properties and mutual inverses of ψ and ψInv
  have hψ_sheaf : f1IsSheafLocalOpMap (h3Tube V_s rZ_s rTh_s) (h3Tube V_t rZ_t rTh_t) ψ Φ := by
    intro V1 V2 hOV1 hCV1 hV1 hOV2 hCV2 hV2 hMap
    let W_b : Set F1PhasePt := φInv_st b ⁻¹' V1 ∩ O.OOp b a
    let W_a : Set F1PhasePt := φInv_st a ⁻¹' V2 ∩ O.OOp a b
    have hWb_open : IsOpen W_b :=
      ((hStb.2.2.2.2.2.1.continuousOn.mono fun w hw => by rw [hUOp_eq]; rw [hOOp_eq] at hw; exact ⟨hw.1, (hAt.2.1 b a).2 hw.2⟩).isOpen_inter_preimage
        (hOOp_open b a) hOV1) |> fun h => by rwa [Set.inter_comm] at h
    have hWb_conic : f1IsConic W_b := fun w hw c hc => by
      have hw2 := hw.2; rw [hOOp_eq] at hw2
      refine ⟨by show φInv_st b (w.1, c • w.2) ∈ V1
                 rw [hStb.2.2.2.2.2.2.2.2.2.2.1 w (by rw [hUOp_eq]; exact ⟨hw2.1, (hAt.2.1 b a).2 hw2.2⟩) c hc]
                 exact hCV1 _ hw.1 c hc,
              by show (w.1, c • w.2) ∈ O.OOp b a; rw [hOOp_eq]
                 exact ⟨mul_ne_zero hc hw2.1, by rw [h4c1_phaseToContact_conic hc]; exact hw2.2⟩⟩
    have hWa_open : IsOpen W_a :=
      ((hSta.2.2.2.2.2.1.continuousOn.mono fun w hw => by rw [hUOp_eq]; rw [hOOp_eq] at hw; exact ⟨hw.1, (hAt.2.1 a b).2 hw.2⟩).isOpen_inter_preimage
        (hOOp_open a b) hOV2) |> fun h => by rwa [Set.inter_comm] at h
    have hWa_conic : f1IsConic W_a := fun w hw c hc => by
      have hw2 := hw.2; rw [hOOp_eq] at hw2
      refine ⟨by show φInv_st a (w.1, c • w.2) ∈ V2
                 rw [hSta.2.2.2.2.2.2.2.2.2.2.1 w (by rw [hUOp_eq]; exact ⟨hw2.1, (hAt.2.1 a b).2 hw2.2⟩) c hc]
                 exact hCV2 _ hw.1 c hc,
              by show (w.1, c • w.2) ∈ O.OOp a b; rw [hOOp_eq]
                 exact ⟨mul_ne_zero hc hw2.1, by rw [h4c1_phaseToContact_conic hc]; exact hw2.2⟩⟩
    have hMap_Wa_Wb : Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) W_a W_b := fun w hw => by
      have hqV2 : φInv_st a w ∈ V2 := hw.1
      have hφq : φ_st a (φInv_st a w) = w := hSta.2.2.2.2.2.2.2.2.1 w (by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 a b).2 hw2.2⟩)
      exact ⟨by show φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) w) ∈ V1; rw [← hφq]; exact hMap hqV2,
        hSym_maps a b hw.2⟩
    have hMap_V2_Wa : Set.MapsTo (φ_st a) V2 W_a := fun q hq =>
      ⟨by show φInv_st a (φ_st a q) ∈ V2; rw [(hSta.2.2.2.2.2.2.2.1 q (hTube_t0_sub (hTube_t_sub0 (hV2 hq)))).2]; exact hq,
       hφa_OOp0 (hTube_t_sub0 (hV2 hq))⟩
    have hL1 := hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V1 W_b hOV1 hCV1 (hV1.trans hTube_s_sub)
      hWb_open hWb_conic (fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 b a).2 hw2.2⟩)
      (fun w hw => hw.1)
    have hL2 := hPhi_sheaf a b W_b W_a hWb_open hWb_conic
      (fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 b a).2 hw2.2⟩)
      hWa_open hWa_conic (fun _ h => h.2) hMap_Wa_Wb
    have hL3 := hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_a V2 hWa_open hWa_conic
      (fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 a b).2 hw2.2⟩)
      hOV2 hCV2 (hV2.trans (hTube_t_sub0.trans hTube_t0_sub)) hMap_V2_Wa
    exact h4c1_localOpMap_comp
      (Φ1 := fun q => φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) q)) (Φ2 := φ_st a)
      (h4c1_localOpMap_comp (Φ1 := φInv_st b) (Φ2 := f1ContactSymplect (O.phiY a b) (O.cY a b))
        hL1 hL2 hMap_Wa_Wb) hL3 hMap_V2_Wa
  have hψInv_sheaf : f1IsSheafLocalOpMap (h3Tube V_t rZ_t rTh_t) (h3Tube V_s rZ_s rTh_s) ψInv ΦInv := by
    intro V2 V1 hOV2 hCV2 hV2 hOV1 hCV1 hV1 hMap
    let W_a : Set F1PhasePt := φInv_st a ⁻¹' V2 ∩ O.OOp a b
    let W_b : Set F1PhasePt := φInv_st b ⁻¹' V1 ∩ O.OOp b a
    have hWa_open : IsOpen W_a :=
      ((hSta.2.2.2.2.2.1.continuousOn.mono fun w hw => by rw [hUOp_eq]; rw [hOOp_eq] at hw; exact ⟨hw.1, (hAt.2.1 a b).2 hw.2⟩).isOpen_inter_preimage
        (hOOp_open a b) hOV2) |> fun h => by rwa [Set.inter_comm] at h
    have hWa_conic : f1IsConic W_a := fun w hw c hc => by
      have hw2 := hw.2; rw [hOOp_eq] at hw2
      refine ⟨by show φInv_st a (w.1, c • w.2) ∈ V2
                 rw [hSta.2.2.2.2.2.2.2.2.2.2.1 w (by rw [hUOp_eq]; exact ⟨hw2.1, (hAt.2.1 a b).2 hw2.2⟩) c hc]
                 exact hCV2 _ hw.1 c hc,
              by show (w.1, c • w.2) ∈ O.OOp a b; rw [hOOp_eq]
                 exact ⟨mul_ne_zero hc hw2.1, by rw [h4c1_phaseToContact_conic hc]; exact hw2.2⟩⟩
    have hWb_open : IsOpen W_b :=
      ((hStb.2.2.2.2.2.1.continuousOn.mono fun w hw => by rw [hUOp_eq]; rw [hOOp_eq] at hw; exact ⟨hw.1, (hAt.2.1 b a).2 hw.2⟩).isOpen_inter_preimage
        (hOOp_open b a) hOV1) |> fun h => by rwa [Set.inter_comm] at h
    have hWb_conic : f1IsConic W_b := fun w hw c hc => by
      have hw2 := hw.2; rw [hOOp_eq] at hw2
      refine ⟨by show φInv_st b (w.1, c • w.2) ∈ V1
                 rw [hStb.2.2.2.2.2.2.2.2.2.2.1 w (by rw [hUOp_eq]; exact ⟨hw2.1, (hAt.2.1 b a).2 hw2.2⟩) c hc]
                 exact hCV1 _ hw.1 c hc,
              by show (w.1, c • w.2) ∈ O.OOp b a; rw [hOOp_eq]
                 exact ⟨mul_ne_zero hc hw2.1, by rw [h4c1_phaseToContact_conic hc]; exact hw2.2⟩⟩
    have hMap_Wb_Wa : Set.MapsTo (f1ContactSymplect (O.phiY b a) (O.cY b a)) W_b W_a := fun w hw => by
      have hqV1 : φInv_st b w ∈ V1 := hw.1
      have hφq : φ_st b (φInv_st b w) = w := hStb.2.2.2.2.2.2.2.2.1 w (by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 b a).2 hw2.2⟩)
      exact ⟨by show φInv_st a (f1ContactSymplect (O.phiY b a) (O.cY b a) w) ∈ V2; rw [← hφq]; exact hMap hqV1,
        hSym_maps b a hw.2⟩
    have hMap_V1_Wb : Set.MapsTo (φ_st b) V1 W_b := fun q hq =>
      ⟨by show φInv_st b (φ_st b q) ∈ V1; rw [(hStb.2.2.2.2.2.2.2.1 q (hTube_s_sub (hV1 hq))).2]; exact hq,
       hφb_OOp (hV1 hq)⟩
    have hL1 := hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V2 W_a hOV2 hCV2 (hV2.trans (hTube_t_sub0.trans hTube_t0_sub))
      hWa_open hWa_conic (fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 a b).2 hw2.2⟩)
      (fun w hw => hw.1)
    have hL2 := hPhi_sheaf b a W_a W_b hWa_open hWa_conic
      (fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 a b).2 hw2.2⟩)
      hWb_open hWb_conic (fun _ h => h.2) hMap_Wb_Wa
    have hL3 := hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_b V1 hWb_open hWb_conic
      (fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 b a).2 hw2.2⟩)
      hOV1 hCV1 (hV1.trans hTube_s_sub) hMap_V1_Wb
    exact h4c1_localOpMap_comp
      (Φ1 := fun q => φInv_st a (f1ContactSymplect (O.phiY b a) (O.cY b a) q)) (Φ2 := φ_st b)
      (h4c1_localOpMap_comp (Φ1 := φInv_st a) (Φ2 := f1ContactSymplect (O.phiY b a) (O.cY b a))
        hL1 hL2 hMap_Wb_Wa) hL3 hMap_V1_Wb
  have hψ_invs : ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t rZ_t rTh_t →
      Set.MapsTo Φ V2 V1 → Set.MapsTo ΦInv V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv (ψ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ (ψInv Q)) Q) := by
    intro V1 V2 hOV1 hCV1 hV1 hOV2 hCV2 hV2 hM1 hM2
    let W_b : Set F1PhasePt := φInv_st b ⁻¹' V1 ∩ O.OOp b a
    let W_a : Set F1PhasePt := φInv_st a ⁻¹' V2 ∩ O.OOp a b
    have hWb_open : IsOpen W_b :=
      ((hStb.2.2.2.2.2.1.continuousOn.mono fun w hw => by rw [hUOp_eq]; rw [hOOp_eq] at hw; exact ⟨hw.1, (hAt.2.1 b a).2 hw.2⟩).isOpen_inter_preimage
        (hOOp_open b a) hOV1) |> fun h => by rwa [Set.inter_comm] at h
    have hWb_conic : f1IsConic W_b := fun w hw c hc => by
      have hw2 := hw.2; rw [hOOp_eq] at hw2
      refine ⟨by show φInv_st b (w.1, c • w.2) ∈ V1
                 rw [hStb.2.2.2.2.2.2.2.2.2.2.1 w (by rw [hUOp_eq]; exact ⟨hw2.1, (hAt.2.1 b a).2 hw2.2⟩) c hc]
                 exact hCV1 _ hw.1 c hc,
              by show (w.1, c • w.2) ∈ O.OOp b a; rw [hOOp_eq]
                 exact ⟨mul_ne_zero hc hw2.1, by rw [h4c1_phaseToContact_conic hc]; exact hw2.2⟩⟩
    have hWa_open : IsOpen W_a :=
      ((hSta.2.2.2.2.2.1.continuousOn.mono fun w hw => by rw [hUOp_eq]; rw [hOOp_eq] at hw; exact ⟨hw.1, (hAt.2.1 a b).2 hw.2⟩).isOpen_inter_preimage
        (hOOp_open a b) hOV2) |> fun h => by rwa [Set.inter_comm] at h
    have hWa_conic : f1IsConic W_a := fun w hw c hc => by
      have hw2 := hw.2; rw [hOOp_eq] at hw2
      refine ⟨by show φInv_st a (w.1, c • w.2) ∈ V2
                 rw [hSta.2.2.2.2.2.2.2.2.2.2.1 w (by rw [hUOp_eq]; exact ⟨hw2.1, (hAt.2.1 a b).2 hw2.2⟩) c hc]
                 exact hCV2 _ hw.1 c hc,
              by show (w.1, c • w.2) ∈ O.OOp a b; rw [hOOp_eq]
                 exact ⟨mul_ne_zero hc hw2.1, by rw [h4c1_phaseToContact_conic hc]; exact hw2.2⟩⟩
    have hWb_U : W_b ⊆ O.UOp b := fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 b a).2 hw2.2⟩
    have hWa_U : W_a ⊆ O.UOp a := fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 a b).2 hw2.2⟩
    have hMap_ab : Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) W_a W_b := fun w hw =>
      ⟨by show φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) w) ∈ V1
          rw [← hSta.2.2.2.2.2.2.2.2.1 w (hWa_U hw)]; exact hM1 hw.1, hSym_maps a b hw.2⟩
    have hMap_ba : Set.MapsTo (f1ContactSymplect (O.phiY b a) (O.cY b a)) W_b W_a := fun w hw =>
      ⟨by show φInv_st a (f1ContactSymplect (O.phiY b a) (O.cY b a) w) ∈ V2
          rw [← hStb.2.2.2.2.2.2.2.2.1 w (hWb_U hw)]; exact hM2 hw.1, hSym_maps b a hw.2⟩
    have hMap_V2_Wa : Set.MapsTo (φ_st a) V2 W_a := fun q hq =>
      ⟨by show φInv_st a (φ_st a q) ∈ V2; rw [(hSta.2.2.2.2.2.2.2.1 q (hTube_t0_sub (hTube_t_sub0 (hV2 hq)))).2]; exact hq,
       hφa_OOp0 (hTube_t_sub0 (hV2 hq))⟩
    have hMap_V1_Wb : Set.MapsTo (φ_st b) V1 W_b := fun q hq =>
      ⟨by show φInv_st b (φ_st b q) ∈ V1; rw [(hStb.2.2.2.2.2.2.2.1 q (hTube_s_sub (hV1 hq))).2]; exact hq,
       hφb_OOp (hV1 hq)⟩
    refine ⟨fun m P hP => ?_, fun m Q hQ => ?_⟩
    · have hQ1 : f1ZIsAnalytic m W_b (straightInv b P) :=
        (hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V1 W_b hOV1 hCV1 (hV1.trans hTube_s_sub) hWb_open hWb_conic hWb_U (fun _ h => h.1)).2.2.2.2.1 m P hP |>.1
      have hQ2 : f1ZIsAnalytic m W_a (O.phiOp a b (straightInv b P)) :=
        (hPhi_sheaf a b W_b W_a hWb_open hWb_conic hWb_U hWa_open hWa_conic (fun _ h => h.2) hMap_ab).2.2.2.2.1 m _ hQ1 |>.1
      have hC1 : f1ZEqOn W_a (straightInv a (straight a (O.phiOp a b (straightInv b P)))) (O.phiOp a b (straightInv b P)) :=
        hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_a V2 W_a hWa_open hWa_conic hWa_U hOV2 hCV2 (hV2.trans (hTube_t_sub0.trans hTube_t0_sub))
          hWa_open hWa_conic Subset.rfl hMap_V2_Wa (fun _ h => h.1) m _ hQ2
      have hC2 : f1ZEqOn W_b (O.phiOp b a (straightInv a (ψ P))) (straightInv b P) := fun d q hq =>
        ((hPhi_sheaf b a W_a W_b hWa_open hWa_conic hWa_U hWb_open hWb_conic (fun _ h => h.2) hMap_ba).1 _ _ hC1 d q hq).trans
          (hPhi_inv a b W_b W_a W_b hWb_open hWb_conic hWb_U hWa_open hWa_conic (fun _ h => h.2)
            hWb_open hWb_conic Subset.rfl (fun _ h => h.2) hMap_ab hMap_ba m _ hQ1 d q hq)
      have hC3 := hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 V1 W_b V1 hOV1 hCV1 (hV1.trans hTube_s_sub)
        hWb_open hWb_conic hWb_U hOV1 hCV1 Subset.rfl (fun _ h => h.1) hMap_V1_Wb m P hP
      intro d q hq
      exact ((hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_b V1 hWb_open hWb_conic hWb_U hOV1 hCV1 (hV1.trans hTube_s_sub) hMap_V1_Wb).1
        _ _ hC2 d q hq).trans (hC3 d q hq)
    · have hQ1 : f1ZIsAnalytic m W_a (straightInv a Q) :=
        (hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V2 W_a hOV2 hCV2 (hV2.trans (hTube_t_sub0.trans hTube_t0_sub)) hWa_open hWa_conic hWa_U (fun _ h => h.1)).2.2.2.2.1 m Q hQ |>.1
      have hQ2 : f1ZIsAnalytic m W_b (O.phiOp b a (straightInv a Q)) :=
        (hPhi_sheaf b a W_a W_b hWa_open hWa_conic hWa_U hWb_open hWb_conic (fun _ h => h.2) hMap_ba).2.2.2.2.1 m _ hQ1 |>.1
      have hC1 : f1ZEqOn W_b (straightInv b (straight b (O.phiOp b a (straightInv a Q)))) (O.phiOp b a (straightInv a Q)) :=
        hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_b V1 W_b hWb_open hWb_conic hWb_U hOV1 hCV1 (hV1.trans hTube_s_sub)
          hWb_open hWb_conic Subset.rfl hMap_V1_Wb (fun _ h => h.1) m _ hQ2
      have hC2 : f1ZEqOn W_a (O.phiOp a b (straightInv b (ψInv Q))) (straightInv a Q) := fun d q hq =>
        ((hPhi_sheaf a b W_b W_a hWb_open hWb_conic hWb_U hWa_open hWa_conic (fun _ h => h.2) hMap_ab).1 _ _ hC1 d q hq).trans
          (hPhi_inv b a W_a W_b W_a hWa_open hWa_conic hWa_U hWb_open hWb_conic (fun _ h => h.2)
            hWa_open hWa_conic Subset.rfl (fun _ h => h.2) hMap_ba hMap_ab m _ hQ1 d q hq)
      have hC3 := hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 V2 W_a V2 hOV2 hCV2 (hV2.trans (hTube_t_sub0.trans hTube_t0_sub))
        hWa_open hWa_conic hWa_U hOV2 hCV2 Subset.rfl (fun _ h => h.1) hMap_V2_Wa m Q hQ
      intro d q hq
      exact ((hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_a V2 hWa_open hWa_conic hWa_U hOV2 hCV2 (hV2.trans (hTube_t_sub0.trans hTube_t0_sub)) hMap_V2_Wa).1
        _ _ hC2 d q hq).trans (hC3 d q hq)
  -- Invoke T_h_4b2 Part (2.1) with E_μ := (Fin 0 → ℂ) (0-dimensional subsingleton normed space)!
  have hFam_of_zero : ∀ {m : ℤ} {U : Set F1PhasePt} {R : (Fin 0 → ℂ) → F1ZSym},
      f1ZIsAnalytic m U (R 0) → h2FamilyIsAnalytic m (Set.univ : Set (Fin 0 → ℂ)) U R := by
    intro m U R hR
    have hReq : R = fun _ => R 0 := funext fun μ => by rw [Subsingleton.elim μ 0]
    rw [hReq]
    refine ⟨⟨isOpen_univ, hR.2.1, hR.2.2.1, fun _ _ => hR.1, fun r =>
      ⟨(hR.2.2.2.1 r).1.comp analyticOnNhd_snd (fun p hp => hp.2), fun _ _ => (hR.2.2.2.1 r).2⟩⟩,
      fun S K _ _ hK hKsub => ?_⟩
    obtain ⟨M, A, hM, hA, hG⟩ := hR.2.2.2.2 K hK hKsub
    exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hG⟩⟩
  have hZero_of_fam : ∀ {m : ℤ} {U : Set F1PhasePt} {R : (Fin 0 → ℂ) → F1ZSym},
      h2FamilyIsAnalytic m (Set.univ : Set (Fin 0 → ℂ)) U R → f1ZIsAnalytic m U (R 0) := by
    intro m U R hFam
    refine ⟨hFam.1.2.2.2.1 0 trivial, hFam.1.2.1, hFam.1.2.2.1, fun r => ⟨?_, (hFam.1.2.2.2.2 r).2 0 trivial⟩, ?_⟩
    · intro q hq
      exact ((hFam.1.2.2.2.2 r).1 (0, q) ⟨trivial, hq⟩).comp (analyticAt_const.prod analyticAt_id)
    · intro K hK hKsub
      obtain ⟨M, A, _, _, hG⟩ := hFam.2 {(0 : Fin 0 → ℂ)} K isCompact_singleton (fun _ _ => trivial) hK hKsub
      exact ⟨M, A, hG 0 rfl⟩
  obtain ⟨Ω', V_t', V_s', rZ', rTh', τf, τInvf, _, h0Ω', _, hOVt', hPreVt', hq0Vt', hVt'_sub,
    hOVs', hPreVs', hq0sVs', hVs'_sub, hrZ'_pos, hrZ'_le, hrTh'_pos, hrTh'_le,
    hMap_χ', hMap_Φ', hMain, _⟩ :=
    h4b2.2.1.1 (Fin 0 → ℂ) Set.univ 0 V_s V_t q0 rZ_s rTh_s rZ_t rTh_t
      (fun _ => Φ) (fun _ => ΦInv) (fun _ => χ) (fun _ => χInv) (fun _ => lam) (fun _ => J)
      (fun _ => ψ) (fun _ => ψInv)
      isOpen_univ trivial Metric.isOpen_ball (convex_ball _ _).isPreconnected
      Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self hεt_pos)
      hrZs_pos hrThs_pos hrZt_pos hrTht_pos
      (fun p hp => (hΦ_ana0 p.2 (hTube_t_sub0 hp.2)).comp analyticAt_snd)
      (fun p hp => (hΦInv_ana p.2 hp.2).comp analyticAt_snd)
      (fun p hp => (hχ_ana p.2 (hVt_sub0 hp.2)).comp analyticAt_snd)
      (fun p hp => (hχInv_ana p.2 hp.2).comp analyticAt_snd)
      (fun p hp => (hlam_ana p.2 hp.2).comp analyticAt_snd)
      (fun p hp => (hJ_ana p.2 hp.2).comp analyticAt_snd)
      (fun _ _ q hq => by
        have hq_ov := hVt0_ov (hVt_sub0 hq)
        exact ⟨hMap_χ hq, hχ_inv_ov q hq_ov, (hLam_prop q (hVt_sub0 hq)).1,
          h4c1_rootTrans_ne_zero σ τ (q 0, q 1) hq_ov.2.1 hq_ov.2.2.1,
          h4c1_rootTrans_sq_det σ τ q hq_ov.2.1 hq_ov.2.2.1⟩)
      (fun _ _ => ⟨hMap_Φ, hΦ_inv_pt, fun pt hpt => hΦ_hom pt (hTube_t_sub0 hpt), hΦ_liouv,
        fun q hq t ht => (hLam_prop q (hVt_sub0 hq)).2 t ht⟩)
      (fun _ _ => hψ_sheaf) (fun _ _ => hψInv_sheaf) (fun _ _ => hψ_invs)
      (fun V1 V2 m P hOV1 hCV1 hV1 hOV2 hCV2 hV2 hM hFam =>
        hFam_of_zero ((hψ_sheaf V1 V2 hOV1 hCV1 hV1 hOV2 hCV2 hV2 (hM 0 trivial)).2.2.2.2.1 m (P 0) (hZero_of_fam hFam)).1)
      (fun V1 V2 m Q hOV1 hCV1 hV1 hOV2 hCV2 hV2 hM hFam =>
        hFam_of_zero ((hψInv_sheaf V2 V1 hOV2 hCV2 hV2 hOV1 hCV1 hV1 (hM 0 trivial)).2.2.2.2.1 m (Q 0) (hZero_of_fam hFam)).1)
  have hTube'_sub_t : h3Tube V_t' rZ' rTh' ⊆ h3Tube V_t rZ_t rTh_t := fun w hw =>
    ⟨hw.1, hVt'_sub hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ'_le,
     lt_of_lt_of_le hw.2.2.2.1 hrTh'_le, lt_of_lt_of_le hw.2.2.2.2 hrTh'_le⟩
  have hTube_s'_sub : h3Tube V_s' rZ_s rTh_s ⊆ h3Tube V_s rZ_s rTh_s := fun w hw =>
    ⟨hw.1, hVs'_sub hw.2.1, hw.2.2⟩
  have hM0 := hMain 0 h0Ω'
  refine ⟨V_t', V_s', rZ_s, rTh_s, rZ', rTh', lam, τf 0, τInvf 0,
    hOVt', hPreVt', hq0Vt', hOVs', hPreVs', hq0sVs',
    hrZs_pos, hrZs_le, hrThs_pos, hrThs_le,
    hrZ'_pos, hrZ'_le.trans ((min_le_left _ _).trans hrZt0_le),
    hrTh'_pos, hrTh'_le.trans ((min_le_left _ _).trans hrTht0_le),
    fun q hq => hVt0_ov (hVt_sub0 (hVt'_sub hq)),
    fun q hq => hVs_ov (hVs'_sub hq),
    hMap_χ' 0 h0Ω',
    fun w hw => hφa_OOp0 (hTube_t_sub0 (hTube'_sub_t hw)),
    fun w hw => hφb_OOp (hTube_s'_sub hw),
    fun V1 V2 hOV1 hCV1 hV1 hOV2 hCV2 hV2 hM =>
      hψ_sheaf V1 V2 hOV1 hCV1 (hV1.trans hTube_s'_sub) hOV2 hCV2 (hV2.trans hTube'_sub_t) hM,
    (hχ_ana.mono (hVt'_sub.trans hVt_sub0)).continuousOn,
    (hχInv_ana.mono hVs'_sub).continuousOn,
    (hΦ_ana0.mono (hTube'_sub_t.trans hTube_t_sub0)).continuousOn,
    (hΦInv_ana.mono hTube_s'_sub).continuousOn,
    fun pt hpt => hΦ_hom pt (hTube_t_sub0 (hTube'_sub_t hpt)),
    fun pt hpt => hΦInv_hom pt (hTube_s'_sub hpt),
    fun q hq => ⟨(hLam_prop q (hVt_sub0 (hVt'_sub hq))).1, by
      simpa only [mul_one] using (hLam_prop q (hVt_sub0 (hVt'_sub hq))).2 1 one_ne_zero⟩,
    fun q hq hqInv => by
      have hL := hLam_prop (χInv q) (hVt_sub0 (hVt'_sub hqInv))
      have hqeq : χ (χInv q) = q := hχ_inv_ov' q (hVs_ov (hVs'_sub hq))
      have hEq1 := hL.2 (lam (χInv q))⁻¹ (inv_ne_zero hL.1)
      rw [mul_inv_cancel₀ hL.1, hqeq] at hEq1
      have hMem : (![0, χInv q 0, χInv q 1], ![(lam (χInv q))⁻¹, 0, 0]) ∈ h3Tube V_t rZ_t rTh_t :=
        ⟨inv_ne_zero hL.1, by have : h3BaseQ (![0, χInv q 0, χInv q 1], ![(lam (χInv q))⁻¹, 0, 0]) = χInv q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hVt'_sub hqInv,
         by simp [hrZt_pos], by simp [hrTht_pos], by simp [hrTht_pos]⟩
      refine ⟨hL.1, ?_⟩
      have h2 := congrArg ΦInv hEq1
      rw [hΦ_inv_pt _ hMem] at h2; exact h2.symm,
    fun pt hpt => by
      have h1 := hM0.1 pt hpt
      dsimp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1
      exact h1,
    hM0.2.1, hM0.2.2.1, hM0.2.2.2⟩

/-- Step 5B: Global stalkwise gluing of `tauMod x a b` and full proof of all 6 `tauMod` axioms of
`OpIsLocallyStandardModuleAtV2 O x` via `h4c1_part1_local_tau_at`, `h4c1_semi_of_mapsTo`,
`h4c1_semi_principal`, and `T_h_4b2` Part (2.2) uniqueness. -/




theorem S_h_4c1c1_local_tau_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1) :
    T_h_4c1c1_local_tau_v1 :=
  ⟨fun _ _ _ _ hOV hrZ hrTh hOW hCW hWV =>
     h4c1_germStdModAct_laws hF1 hG1 h4b2 hOV hrZ hrTh hOW hCW hWV,
   fun _ _ _ _ _ _ hOV hrZ hrTh hOW hWV hP hv =>
     h4c1_germStdModAct_principal0 h4b2 hOV hrZ hrTh hOW hWV hP hv,
   fun _ _ _ _ _ _ _ _ _ _ _ hOVs hOVt hrZs hrThs hrZt hrTht hMχ hMΦ hLam0 hψ hF _ hv =>
     h4c1_semi_principal hG1 h4b2 hOVs hOVt hrZs hrThs hrZt hrTht hMχ hMΦ hLam0 hψ hF hv,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ hOV1 hV1 hOV2 hV2 hrZs hrThs hrZ' hrTh' hχC hΦC hΦH hLam0 hMχ hTS =>
     h4c1_semi_of_mapsTo hOV1 hV1 hOV2 hV2 hrZs hrThs hrZ' hrTh' hχC hΦC hΦH hLam0 hMχ hTS,
   fun _ _ O x _ V_st rZ_st rTh_st φ_st φInv_st straight straightInv
     hC1 hDarb1 hOWx hxWx hQ_hol hSky_x hUOp_eq hOOp_eq hModDom_eq hPhi_sheaf hPhi_inv hSt a b q0 hq0 =>
     h4c1_part1_local_tau_at h4b2 O x hC1 hDarb1 hOWx hxWx hQ_hol hSky_x hUOp_eq hOOp_eq
       hModDom_eq hPhi_sheaf hPhi_inv V_st rZ_st rTh_st φ_st φInv_st straight straightInv hSt a b q0 hq0⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
