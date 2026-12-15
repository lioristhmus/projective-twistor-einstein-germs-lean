module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1c_tau_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1c1_local_tau_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Proof of Appendix H.4 Block C1c (`S_h_4c1c_tau_gluing_v1_v1`)

Global stalk gluing of moving operator modules `tauMod` on Darboux-refined operator tuples,
consuming `T_h_4c1c1_local_tau_v1` for the local standard-module laws and stalk intertwiners.
-/

@[expose] public section

noncomputable section

open scoped Topology BigOperators Classical
open Filter Set

namespace ProjectiveTwistorEinsteinGerms.Cards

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



private abbrev h4c1_Wof (V : Set H3ModQ) : Set ((ℂ × ℂ) × ℂ) :=
  {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V ∧ p.2 ≠ 0}

private abbrev h4c1_chi {n1 : ℕ} (O : IndependentOperatorTuple (Fin n1)) (a b : Fin n1) (q : H3ModQ) : H3ModQ :=
  ![(p1p1Coord (O.modPatch a) (O.modPatch b) (q 0, q 1)).1,
    (p1p1Coord (O.modPatch a) (O.modPatch b) (q 0, q 1)).2]

private abbrev h4c1_StProp {n1 : ℕ} (O : IndependentOperatorTuple (Fin n1)) (x : MPt)
    (V_st : Fin n1 → Set H3ModQ) (rZ_st rTh_st : Fin n1 → ℝ)
    (φ_st φInv_st : Fin n1 → F1PhasePt → F1PhasePt)
    (straight straightInv : Fin n1 → F1ZSym → F1ZSym) : Prop :=
  ∀ a : Fin n1,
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
      ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight a (straightInv a P)) P)

private abbrev h4c1_LocProp {n1 : ℕ} (O : IndependentOperatorTuple (Fin n1)) (x : MPt)
    (rZ_st rTh_st : Fin n1 → ℝ)
    (φ_st φInv_st : Fin n1 → F1PhasePt → F1PhasePt)
    (straight straightInv : Fin n1 → F1ZSym → F1ZSym)
    (Vt_l Vs_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → Set H3ModQ)
    (rZs_l rThs_l rZt_l rTht_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → ℝ)
    (lam_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → H3ModQ → ℂ)
    (τ_l τInv_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → OpModSec → OpModSec) : Prop :=
  ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b),
    let σ := O.modPatch a
    let τ := O.modPatch b
    let χ : H3ModQ → H3ModQ := fun q => ![(p1p1Coord σ τ (q 0, q 1)).1, (p1p1Coord σ τ (q 0, q 1)).2]
    let χInv : H3ModQ → H3ModQ := fun q => ![(p1p1Coord τ σ (q 0, q 1)).1, (p1p1Coord τ σ (q 0, q 1)).2]
    let Φ : F1PhasePt → F1PhasePt := fun w => φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a w))
    let ΦInv : F1PhasePt → F1PhasePt := fun w => φInv_st a (f1ContactSymplect (O.phiY b a) (O.cY b a) (φ_st b w))
    let ψ : F1ZSym → F1ZSym := fun P => straight a (O.phiOp a b (straightInv b P))
    let ψInv : F1ZSym → F1ZSym := fun Q => straight b (O.phiOp b a (straightInv a Q))
    let V_t' := Vt_l a b q0 hq0
    let V_s' := Vs_l a b q0 hq0
    let rZ_s := rZs_l a b q0 hq0
    let rTh_s := rThs_l a b q0 hq0
    let rZ' := rZt_l a b q0 hq0
    let rTh' := rTht_l a b q0 hq0
    let lam := lam_l a b q0 hq0
    let τ_loc := τ_l a b q0 hq0
    let τInv_loc := τInv_l a b q0 hq0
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
      h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h4c1_Wof V1) (h4c1_Wof V2)
        h4GermStdModAct h4GermStdModAct ψ τ_loc) ∧
    (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
      IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
      0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
      0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
      Set.MapsTo χInv V1 V2 → Set.MapsTo ΦInv (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
      h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h4c1_Wof V2) (h4c1_Wof V1)
        h4GermStdModAct h4GermStdModAct ψInv τInv_loc) ∧
    (∀ (V1 V2 : Set H3ModQ),
      IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
      Set.MapsTo χ V2 V1 → Set.MapsTo χInv V1 V2 →
      (∀ d v, opModIsAnalytic d (h4c1_Wof V1) v → opModEqOn (h4c1_Wof V1) (τInv_loc (τ_loc v)) v) ∧
      (∀ d w, opModIsAnalytic d (h4c1_Wof V2) w → opModEqOn (h4c1_Wof V2) (τ_loc (τInv_loc w)) w))

private lemma h4c1_part1_glue_tau_semi
    (h4c1c1 : T_h_4c1c1_local_tau_v1)
    {n1 : ℕ} (O : IndependentOperatorTuple (Fin n1)) (x : MPt)
    (hPhi_sheaf : ∀ a b, f1IsSheafLocalOpMap (O.UOp b) (O.OOp a b) (O.phiOp a b)
      (f1ContactSymplect (O.phiY a b) (O.cY a b)))
    (V_st : Fin n1 → Set H3ModQ) (rZ_st rTh_st : Fin n1 → ℝ)
    (φ_st φInv_st : Fin n1 → F1PhasePt → F1PhasePt)
    (straight straightInv : Fin n1 → F1ZSym → F1ZSym)
    (hModAct_eq : ∀ a P v, O.modAct x a P v = h4GermStdModAct (straight a P) v)
    (hSt : h4c1_StProp O x V_st rZ_st rTh_st φ_st φInv_st straight straightInv)
    (Vt_l Vs_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → Set H3ModQ)
    (rZs_l rThs_l rZt_l rTht_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → ℝ)
    (lam_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → H3ModQ → ℂ)
    (τ_l τInv_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → OpModSec → OpModSec)
    (hLoc : h4c1_LocProp O x rZ_st rTh_st φ_st φInv_st straight straightInv Vt_l Vs_l rZs_l rThs_l rZt_l rTht_l lam_l τ_l τInv_l)
    (tau : Fin n1 → Fin n1 → OpModSec → OpModSec)
    (hSemi_fwd : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (V1 V2 : Set H3ModQ) (rZ1 rTh1 : ℝ),
      IsOpen V1 → V1 ⊆ Vs_l a b q0 hq0 → IsOpen V2 → V2 ⊆ Vt_l a b q0 hq0 →
      0 < rZ1 → rZ1 ≤ rZs_l a b q0 hq0 → 0 < rTh1 → rTh1 ≤ rThs_l a b q0 hq0 →
      Set.MapsTo (h4c1_chi O a b) V2 V1 →
      h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h4c1_Wof V1) (h4c1_Wof V2)
        h4GermStdModAct h4GermStdModAct (fun P => straight a (O.phiOp a b (straightInv b P))) (τ_l a b q0 hq0))
    (hMatched_balls : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (V1 V2 : Set H3ModQ) (q1 : H3ModQ),
      IsOpen V1 → V1 ⊆ Vs_l a b q0 hq0 → IsOpen V2 → V2 ⊆ Vt_l a b q0 hq0 →
      q1 ∈ V2 → h4c1_chi O a b q1 ∈ V1 →
      ∃ B1 B2 : Set H3ModQ,
        IsOpen B1 ∧ IsPreconnected B1 ∧ h4c1_chi O a b q1 ∈ B1 ∧ B1 ⊆ V1 ∧
        IsOpen B2 ∧ IsPreconnected B2 ∧ q1 ∈ B2 ∧ B2 ⊆ V2 ∧
        Set.MapsTo (h4c1_chi O a b) B2 B1 ∧ Set.MapsTo (h4c1_chi O b a) B1 B2)
    (hGlue_eq : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
      OpModOvPair O x a b W_src W_tgt → ((q0 0, q0 1), (1 : ℂ)) ∈ W_tgt →
      ∃ B1 B2 : Set H3ModQ,
        IsOpen B1 ∧ IsPreconnected B1 ∧ h4c1_chi O a b q0 ∈ B1 ∧ B1 ⊆ Vs_l a b q0 hq0 ∧ h4c1_Wof B1 ⊆ W_src ∧
        IsOpen B2 ∧ IsPreconnected B2 ∧ q0 ∈ B2 ∧ B2 ⊆ Vt_l a b q0 hq0 ∧ h4c1_Wof B2 ⊆ W_tgt ∧
        Set.MapsTo (h4c1_chi O a b) B2 B1 ∧ Set.MapsTo (h4c1_chi O b a) B1 B2 ∧
        ∀ d v, opModIsAnalytic d W_src v → opModEqOn (h4c1_Wof B2) (tau a b v) (τ_l a b q0 hq0 v))
    (hClause1 : ∀ a b W_src W_tgt, OpModOvPair O x a b W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (tau a b m1) (tau a b m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (tau a b (opModAdd m1 m2)) (opModAdd (tau a b m1) (tau a b m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (tau a b (opModSmul c v)) (opModSmul c (tau a b v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (tau a b v))) :
    ∀ a b U_src U_tgt W_src W_tgt,
      OpModOvPair O x a b W_src W_tgt →
      OpModDomLiftsInto O x b U_src W_src →
      OpModDomLiftsInto O x a U_tgt W_tgt →
      U_tgt ⊆ O.OOp a b →
      Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt (tau a b (O.modAct x b P v)) (O.modAct x a (O.phiOp a b P) (tau a b v)) := by
  let χ : Fin n1 → Fin n1 → H3ModQ → H3ModQ := h4c1_chi O
  let Φ : Fin n1 → Fin n1 → F1PhasePt → F1PhasePt := fun a b w =>
    φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a w))
  let ψ : Fin n1 → Fin n1 → F1ZSym → F1ZSym := fun a b P =>
    straight a (O.phiOp a b (straightInv b P))
  let W_of : Set H3ModQ → Set ((ℂ × ℂ) × ℂ) := h4c1_Wof
  have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  have hWof_open : ∀ V, IsOpen V → IsOpen (W_of V) := fun V hOV =>
    (hOV.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
  have hWof_conic : ∀ V, ∀ p ∈ W_of V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W_of V := fun V p hp =>
    ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
  have hBall_in_W : ∀ (W : Set ((ℂ × ℂ) × ℂ)) (pt : (ℂ × ℂ) × ℂ),
      IsOpen W → (∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W) → pt ∈ W →
      ∃ ε > 0, W_of (Metric.ball ![pt.1.1, pt.1.2] ε) ⊆ W := by
    intro W pt hOW hCW hpt
    have hpt1 : (pt.1, (1 : ℂ)) ∈ W := by
      have h := (hCW pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hCW pt hpt).1)
      rwa [inv_mul_cancel₀ (hCW pt hpt).1] at h
    obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hOW (pt.1, (1 : ℂ)) hpt1
    refine ⟨ε, hε_pos, fun p ⟨hpV, hpt0⟩ => ?_⟩
    have hp1 : (p.1, (1 : ℂ)) ∈ W := by
      apply hε; rw [Metric.mem_ball, Prod.dist_eq, dist_self]; refine max_lt ?_ hε_pos
      rw [Prod.dist_eq]; exact max_lt
        ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 0).trans_lt (Metric.mem_ball.mp hpV))
        ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 1).trans_lt (Metric.mem_ball.mp hpV))
    have h := (hCW _ hp1).2 p.2 hpt0; rwa [mul_one] at h
  intro a b U_src U_tgt W_src W_tgt hOv hLs hLt hUt hMap m d P v hP hv k pt hpt
  have hpt1 : (pt.1, (1 : ℂ)) ∈ W_tgt := by
    have h := (hOv.2.2.2.2.1 pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hOv.2.2.2.2.1 pt hpt).1)
    rwa [inv_mul_cancel₀ (hOv.2.2.2.2.1 pt hpt).1] at h
  let q0 : H3ModQ := ![pt.1.1, pt.1.2]
  have hq0_ov : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b := hOv.2.2.2.2.2.1 hpt1
  obtain ⟨B1, B2, hOB1, _, hχ0B1, hB1s, hWB1, hOB2, _, hq0B2, hB2t, hWB2, hM1, _, hGab⟩ :=
    hGlue_eq a b q0 hq0_ov W_src W_tgt hOv hpt1
  obtain ⟨_, _, _, _, _, _, hrZs0, hrZs0_st, hrThs0, hrThs0_st, hrZt0, hrZt0_st, hrTht0, hrTht0_st,
    _, _, _, hφa_O, hφb_O, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hLoc a b q0 hq0_ov
  -- Shrink C1 ∋ χ a b q0 and rZ1, rTh1 so φ_st b maps h3Tube C1 rZ1 rTh1 into U_src, and C2 ∋ q0 so φ_st a maps into U_tgt!
  have hSta := hSt a; have hStb := hSt b
  have hShrink_U : ∀ (u : Fin n1) (U_u : Set F1PhasePt) (W_u : Set ((ℂ × ℂ) × ℂ)) (V_u : Set H3ModQ)
      (rZ_u rTh_u : ℝ) (q_u : H3ModQ),
      OpModDomLiftsInto O x u U_u W_u → IsOpen V_u → q_u ∈ V_u → W_of V_u ⊆ W_u →
      0 < rZ_u → rZ_u ≤ rZ_st u → 0 < rTh_u → rTh_u ≤ rTh_st u →
      ∃ (ε rZ rTh : ℝ), 0 < ε ∧ 0 < rZ ∧ rZ ≤ rZ_u ∧ 0 < rTh ∧ rTh ≤ rTh_u ∧
        Metric.ball q_u ε ⊆ V_u ∧ Set.MapsTo (φ_st u) (h3Tube (Metric.ball q_u ε) rZ rTh) U_u := by
    intro u U_u W_u V_u rZ_u rTh_u q_u hLu hOVu hquVu hWVu hrZu hrZu' hrThu hrThu'
    have hStu := hSt u
    have hIn_u := (hLu.2.2.2.2.2.2 ((q_u 0, q_u 1), 1) (hWVu ⟨by have : (![q_u 0, q_u 1] : H3ModQ) = q_u := (by ext n; fin_cases n <;> rfl); rw [this]; exact hquVu, one_ne_zero⟩))
    have hquVst : q_u ∈ V_st u := by
      have h := hStu.2.2.2.1 (q_u 0, q_u 1) hIn_u.1
      have heq : (![q_u 0, q_u 1] : H3ModQ) = q_u := by ext n; fin_cases n <;> rfl
      rwa [heq] at h
    let pt_u : F1PhasePt := (![0, q_u 0, q_u 1], ![1, 0, 0])
    have hpt_u_mem : pt_u ∈ h3Tube (V_st u) (rZ_st u) (rTh_st u) :=
      ⟨one_ne_zero, by have : h3BaseQ pt_u = q_u := (by ext n; fin_cases n <;> rfl); rw [this]; exact hquVst,
       by simp [pt_u, hStu.2.1], by simp [pt_u, hStu.2.2.1], by simp [pt_u, hStu.2.2.1]⟩
    obtain ⟨t', ht'_ne, hφu⟩ := hStu.2.2.2.2.2.2.2.2.2.2.2.2.1 pt_u
      ⟨hpt_u_mem, ⟨by simp [pt_u], by simp [pt_u], by simp [pt_u], by simp [pt_u]⟩⟩ hIn_u.1
    have hφu_U : φ_st u pt_u ∈ U_u := by
      rw [hφu]; have hq2 : (h3BaseQ pt_u 0, h3BaseQ pt_u 1) = (q_u 0, q_u 1) := rfl; rw [hq2]
      have h1 := hLu.2.1 _ hIn_u.2 t' ht'_ne
      have heq : ((f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch u).1 (O.modPatch u).2 (q_u 0, q_u 1)) u) 1).1,
          t' • (f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch u).1 (O.modPatch u).2 (q_u 0, q_u 1)) u) 1).2) =
          f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch u).1 (O.modPatch u).2 (q_u 0, q_u 1)) u) t' :=
        Prod.ext rfl (by ext n; fin_cases n <;> simp [f1ContactToPhase])
      rwa [heq] at h1
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hStu.2.2.2.2.1 pt_u hpt_u_mem).continuousAt.preimage_mem_nhds (hLu.1.mem_nhds hφu_U))
    obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.isOpen_iff.mp hOVu q_u hquVu
    obtain ⟨ε2, hε2_pos, hε2⟩ := Metric.isOpen_iff.mp hStu.1 q_u hquVst
    let ε := min (min ε1 ε2) (δ / 2); let rZ := min rZ_u (δ / 2); let rTh := min rTh_u (δ / 2)
    refine ⟨ε, rZ, rTh, lt_min (lt_min hε1_pos hε2_pos) (half_pos hδ_pos),
      lt_min hrZu (half_pos hδ_pos), min_le_left _ _, lt_min hrThu (half_pos hδ_pos), min_le_left _ _,
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hε1, fun w hw => ?_⟩
    have hwBig : w ∈ h3Tube (V_st u) (rZ_st u) (rTh_st u) :=
      ⟨hw.1, hε2 (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw.2.1),
       (lt_of_lt_of_le hw.2.2.1 (min_le_left _ _)).trans_le hrZu',
       (lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _)).trans_le hrThu',
       (lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)).trans_le hrThu'⟩
    have hp0 := hw.1
    let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
    have hdist : dist wn pt_u < δ := by
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · rw [dist_pi_lt_iff hδ_pos]; intro n; fin_cases n
        · simpa [wn, pt_u, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q_u 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q_u 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
      · rw [dist_pi_lt_iff hδ_pos]; intro n; fin_cases n
        · simp [wn, pt_u, inv_mul_cancel₀ hp0, hδ_pos]
        · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
          simpa [wn, pt_u, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
          simpa [wn, pt_u, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
    have hMem := hδ hdist
    dsimp only [wn] at hMem; rw [hStu.2.2.2.2.2.2.2.2.2.1 w hwBig (w.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
    have hC := hLu.2.1 _ hMem (w.2 0) hp0
    simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC
  obtain ⟨ε1, rZ1, rTh1, hε1_pos, hrZ1_pos, hrZ1_le, hrTh1_pos, hrTh1_le, hB1_s, hMap_bU⟩ :=
    hShrink_U b U_src W_src B1 (rZs_l a b q0 hq0_ov) (rThs_l a b q0 hq0_ov) (χ a b q0)
      hLs hOB1 hχ0B1 hWB1 hrZs0 hrZs0_st hrThs0 hrThs0_st
  obtain ⟨ε2, rZ2, rTh2, hε2_pos, hrZ2_pos, hrZ2_le, hrTh2_pos, hrTh2_le, hB2_t, hMap_aU⟩ :=
    hShrink_U a U_tgt W_tgt B2 (rZt_l a b q0 hq0_ov) (rTht_l a b q0 hq0_ov) q0
      hLt hOB2 hq0B2 hWB2 hrZt0 hrZt0_st hrTht0 hrTht0_st
  obtain ⟨C1, C2, hOC1, _, hχ0C1, hC1sub, hOC2, _, hq0C2, hC2sub, hMC1, _⟩ :=
    hMatched_balls a b q0 hq0_ov (Metric.ball (χ a b q0) ε1) (Metric.ball q0 ε2) q0
      Metric.isOpen_ball (hB1_s.trans hB1s) Metric.isOpen_ball (hB2_t.trans hB2t)
      (Metric.mem_ball_self hε2_pos) (Metric.mem_ball_self hε1_pos)
  have hT1 := h4c1_h3Tube_open_conic hOC1 hrZ1_pos hrTh1_pos
  have hT2 := h4c1_h3Tube_open_conic hOC2 hrZ2_pos hrTh2_pos
  have hT1_st : h3Tube C1 rZ1 rTh1 ⊆ h3Tube (V_st b) (rZ_st b) (rTh_st b) := fun w hw =>
    ⟨hw.1, hStb.2.2.2.1 (h3BaseQ w 0, h3BaseQ w 1)
      ((hLs.2.2.2.2.2.2 ((h3BaseQ w 0, h3BaseQ w 1), 1) (hWB1 ⟨hB1_s (hC1sub hw.2.1), one_ne_zero⟩)).1) |> fun h => by
        have : (![h3BaseQ w 0, h3BaseQ w 1] : H3ModQ) = h3BaseQ w := by ext n; fin_cases n <;> rfl
        rwa [this] at h,
     lt_of_lt_of_le hw.2.2.1 (hrZ1_le.trans hrZs0_st),
     lt_of_lt_of_le hw.2.2.2.1 (hrTh1_le.trans hrThs0_st),
     lt_of_lt_of_le hw.2.2.2.2 (hrTh1_le.trans hrThs0_st)⟩
  have hT2_st : h3Tube C2 rZ2 rTh2 ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) := fun w hw =>
    ⟨hw.1, hSta.2.2.2.1 (h3BaseQ w 0, h3BaseQ w 1)
      ((hLt.2.2.2.2.2.2 ((h3BaseQ w 0, h3BaseQ w 1), 1) (hWB2 ⟨hB2_t (hC2sub hw.2.1), one_ne_zero⟩)).1) |> fun h => by
        have : (![h3BaseQ w 0, h3BaseQ w 1] : H3ModQ) = h3BaseQ w := by ext n; fin_cases n <;> rfl
        rwa [this] at h,
     lt_of_lt_of_le hw.2.2.1 (hrZ2_le.trans hrZt0_st),
     lt_of_lt_of_le hw.2.2.2.1 (hrTh2_le.trans hrTht0_st),
     lt_of_lt_of_le hw.2.2.2.2 (hrTh2_le.trans hrTht0_st)⟩
  have hMap_bU1 : Set.MapsTo (φ_st b) (h3Tube C1 rZ1 rTh1) U_src := fun w hw =>
    hMap_bU ⟨hw.1, hC1sub hw.2.1, hw.2.2⟩
  have hMap_aU2 : Set.MapsTo (φ_st a) (h3Tube C2 rZ2 rTh2) U_tgt := fun w hw =>
    hMap_aU ⟨hw.1, hC2sub hw.2.1, hw.2.2⟩
  have hStb_P : f1ZIsAnalytic m (h3Tube C1 rZ1 rTh1) (straight b P) :=
    (hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U_src (h3Tube C1 rZ1 rTh1) hLs.1 hLs.2.1 hLs.2.2.1
      hT1.1 hT1.2.1 hT1_st hMap_bU1).2.2.2.2.1 m P hP |>.1
  have hW1_sub_Ws : W_of C1 ⊆ W_src := fun p hp => hWB1 ⟨hB1_s (hC1sub hp.1), hp.2⟩
  have hW2_sub_Wt : W_of C2 ⊆ W_tgt := fun p hp => hWB2 ⟨hB2_t (hC2sub hp.1), hp.2⟩
  have hvC1 : opModIsAnalytic d (W_of C1) v := h4c1_opModIsAnalytic_mono (hWof_open C1 hOC1) (hWof_conic C1) hW1_sub_Ws hv
  have hModAct_b_ana : opModIsAnalytic (m + d) W_src (O.modAct x b P v) := by
    refine h4c1_opModIsAnalytic_of_local hLs.2.2.2.1 hLs.2.2.2.2.1 fun p hp => ?_
    obtain ⟨εp, hεp_pos, hεp⟩ := hBall_in_W W_src p hLs.2.2.2.1 hLs.2.2.2.2.1 hp
    obtain ⟨ε', rZ', rTh', hε'_pos, hrZ'_pos, hrZ'_le, hrTh'_pos, hrTh'_le, hBp, hMap_p⟩ :=
      hShrink_U b U_src W_src (Metric.ball ![p.1.1, p.1.2] εp) (rZ_st b) (rTh_st b) ![p.1.1, p.1.2]
        hLs Metric.isOpen_ball (Metric.mem_ball_self hεp_pos) hεp hStb.2.1 le_rfl hStb.2.2.1 le_rfl
    let Vp : Set H3ModQ := Metric.ball ![p.1.1, p.1.2] ε'
    have hTp := h4c1_h3Tube_open_conic (V := Vp) Metric.isOpen_ball hrZ'_pos hrTh'_pos
    have hTp_st : h3Tube Vp rZ' rTh' ⊆ h3Tube (V_st b) (rZ_st b) (rTh_st b) := fun w hw =>
      ⟨hw.1, hStb.2.2.2.1 (h3BaseQ w 0, h3BaseQ w 1)
        ((hLs.2.2.2.2.2.2 ((h3BaseQ w 0, h3BaseQ w 1), 1) (hεp ⟨hBp hw.2.1, one_ne_zero⟩)).1) |> fun h => by
          have : (![h3BaseQ w 0, h3BaseQ w 1] : H3ModQ) = h3BaseQ w := by ext n; fin_cases n <;> rfl
          rwa [this] at h,
       lt_of_lt_of_le hw.2.2.1 hrZ'_le, lt_of_lt_of_le hw.2.2.2.1 hrTh'_le, lt_of_lt_of_le hw.2.2.2.2 hrTh'_le⟩
    have hPp : f1ZIsAnalytic m (h3Tube Vp rZ' rTh') (straight b P) :=
      (hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U_src (h3Tube Vp rZ' rTh') hLs.1 hLs.2.1 hLs.2.2.1
        hTp.1 hTp.2.1 hTp_st hMap_p).2.2.2.2.1 m P hP |>.1
    have hvp := h4c1_opModIsAnalytic_mono (hWof_open Vp Metric.isOpen_ball) (hWof_conic Vp) (fun z hz => hεp ⟨hBp hz.1, hz.2⟩) hv
    have hLaws := h4c1c1.1 _ _ _ _ Metric.isOpen_ball hrZ'_pos hrTh'_pos
      (hWof_open Vp Metric.isOpen_ball) (hWof_conic Vp) (fun z hz => ⟨hz.2, hz.1⟩)
    exact ⟨W_of Vp, ⟨Metric.mem_ball_self hε'_pos, (hLs.2.2.2.2.1 p hp).1⟩, fun z hz => hεp ⟨hBp hz.1, hz.2⟩,
      by rw [hModAct_eq b P v]; exact hLaws.2.1 m d (straight b P) v hPp hvp⟩
  have hS_C := hSemi_fwd a b q0 hq0_ov C1 C2 rZ1 rTh1 hOC1 (hC1sub.trans (hB1_s.trans hB1s))
    hOC2 (hC2sub.trans (hB2_t.trans hB2t)) hrZ1_pos hrZ1_le hrTh1_pos hrTh1_le hMC1
  have hptC2 : pt ∈ W_of C2 := ⟨hq0C2, (hOv.2.2.2.2.1 pt hpt).1⟩
  have h1 := hGab (m + d) (O.modAct x b P v) hModAct_b_ana k pt ⟨hB2_t (hC2sub hq0C2), hptC2.2⟩
  have h2 : τ_l a b q0 hq0_ov (O.modAct x b P v) k pt.1 pt.2 =
      h4GermStdModAct (ψ a b (straight b P)) (τ_l a b q0 hq0_ov v) k pt.1 pt.2 := by
    rw [hModAct_eq b P v]; exact hS_C.2.2.2.2 m d (straight b P) v hStb_P hvC1 k pt hptC2
  -- Show ψ a b (straight b P) = straight a (O.phiOp a b P) on a tiny tube h3Tube U2_s rZ2_s rTh2_s around q0!
  -- Pick U2_s ⊆ C2 mapped by Φ a b into h3Tube C1 rZ1 rTh1!
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hΦC0, _, hΦH0, _, hLam0, _, _, _, _, _⟩ := hLoc a b q0 hq0_ov
  let pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  have hΦ_pt0 : Φ a b pt0 ∈ h3Tube C1 rZ1 rTh1 := by
    have hL := (hLam0 q0 (hB2_t (hC2sub hq0C2) |> hB2t)).2
    rw [show Φ a b pt0 = _ from hL]
    refine ⟨(hLam0 q0 (hB2_t (hC2sub hq0C2) |> hB2t)).1, ?_, by simp [hrZ1_pos], by simp [hrTh1_pos], by simp [hrTh1_pos]⟩
    have : h3BaseQ (![0, χ a b q0 0, χ a b q0 1], ![lam_l a b q0 hq0_ov q0, 0, 0]) = χ a b q0 := by ext n; fin_cases n <;> rfl
    rw [this]; exact hχ0C1
  have hΦ_ca : ContinuousAt (Φ a b) pt0 := hΦC0.continuousAt
    (Filter.mem_of_superset
      ((h4c1_h3Tube_open_conic hOC2 hrZ2_pos hrTh2_pos).1.mem_nhds
        ⟨one_ne_zero, by have : h3BaseQ pt0 = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq0C2,
         by simp [pt0, hrZ2_pos], by simp [pt0, hrTh2_pos], by simp [pt0, hrTh2_pos]⟩)
      (fun w hw => ⟨hw.1, hB2t (hB2_t (hC2sub hw.2.1)),
        lt_of_lt_of_le hw.2.2.1 hrZ2_le, lt_of_lt_of_le hw.2.2.2.1 hrTh2_le, lt_of_lt_of_le hw.2.2.2.2 hrTh2_le⟩))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hΦ_ca.preimage_mem_nhds (hT1.1.mem_nhds hΦ_pt0))
  obtain ⟨εs, hεs_pos, hεs⟩ := Metric.isOpen_iff.mp hOC2 q0 hq0C2
  let ε_u := min εs (δ / 2); let rZ_u := min rZ2 (δ / 2); let rTh_u := min rTh2 (δ / 2)
  let U2_s := Metric.ball q0 ε_u
  have hU2s_sub : U2_s ⊆ C2 := (Metric.ball_subset_ball (min_le_left _ _)).trans hεs
  have hTu := h4c1_h3Tube_open_conic (V := U2_s) (Metric.isOpen_ball (x := q0) (ε := ε_u)) (lt_min hrZ2_pos (half_pos hδ_pos)) (lt_min hrTh2_pos (half_pos hδ_pos))
  have hTu_sub_T2 : h3Tube U2_s rZ_u rTh_u ⊆ h3Tube C2 rZ2 rTh2 := fun w hw =>
    ⟨hw.1, hU2s_sub hw.2.1, lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
  have hMap_Tu_T1 : Set.MapsTo (Φ a b) (h3Tube U2_s rZ_u rTh_u) (h3Tube C1 rZ1 rTh1) := by
    intro w hw; have hp0 := hw.1
    have hwBig : w ∈ h3Tube (Vt_l a b q0 hq0_ov) (rZt_l a b q0 hq0_ov) (rTht_l a b q0 hq0_ov) :=
      ⟨hw.1, hB2t (hB2_t (hC2sub (hU2s_sub hw.2.1))),
       (lt_of_lt_of_le hw.2.2.1 (min_le_left _ _)).trans_le hrZ2_le,
       (lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _)).trans_le hrTh2_le,
       (lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)).trans_le hrTh2_le⟩
    let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
    have hdist : dist wn pt0 < δ := by
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · rw [dist_pi_lt_iff hδ_pos]; intro n; fin_cases n
        · simpa [wn, pt0, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q0 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q0 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
      · rw [dist_pi_lt_iff hδ_pos]; intro n; fin_cases n
        · simp [wn, pt0, inv_mul_cancel₀ hp0, hδ_pos]
        · have h1' : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh_u := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
          simpa [wn, pt0, dist_zero_right] using h1'.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · have h2' : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh_u := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
          simpa [wn, pt0, dist_zero_right] using h2'.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
    have hMem := hδ hdist
    dsimp only [wn] at hMem
    rw [show Φ a b (w.1, (w.2 0)⁻¹ • w.2) = _ from hΦH0 w hwBig (w.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
    have hC := hT1.2.1 _ hMem (w.2 0) hp0
    simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC
  -- Build intermediate conic open W_b := φInv_st b ⁻¹' h3Tube C1 rZ1 rTh1 ∩ U_src and W_a := φInv_st a ⁻¹' h3Tube U2_s rZ_u rTh_u ∩ U_tgt
  let W_b : Set F1PhasePt := φInv_st b ⁻¹' h3Tube C1 rZ1 rTh1 ∩ U_src
  let W_a : Set F1PhasePt := φInv_st a ⁻¹' h3Tube U2_s rZ_u rTh_u ∩ U_tgt
  have hWb_open : IsOpen W_b :=
    ((hStb.2.2.2.2.2.1.continuousOn.mono hLs.2.2.1).isOpen_inter_preimage hLs.1 hT1.1) |> fun h => by rwa [Set.inter_comm] at h
  have hWb_conic : f1IsConic W_b := fun w hw c hc =>
    ⟨by show φInv_st b (w.1, c • w.2) ∈ h3Tube C1 rZ1 rTh1
        rw [hStb.2.2.2.2.2.2.2.2.2.2.1 w (hLs.2.2.1 hw.2) c hc]; exact hT1.2.1 _ hw.1 c hc,
     hLs.2.1 w hw.2 c hc⟩
  have hWa_open : IsOpen W_a :=
    ((hSta.2.2.2.2.2.1.continuousOn.mono hLt.2.2.1).isOpen_inter_preimage hLt.1 hTu.1) |> fun h => by rwa [Set.inter_comm] at h
  have hWa_conic : f1IsConic W_a := fun w hw c hc =>
    ⟨by show φInv_st a (w.1, c • w.2) ∈ h3Tube U2_s rZ_u rTh_u
        rw [hSta.2.2.2.2.2.2.2.2.2.2.1 w (hLt.2.2.1 hw.2) c hc]; exact hTu.2.1 _ hw.1 c hc,
     hLt.2.1 w hw.2 c hc⟩
  have hMap_Wa_Wb : Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) W_a W_b := fun w hw =>
    ⟨by show φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) w) ∈ h3Tube C1 rZ1 rTh1
        rw [← hSta.2.2.2.2.2.2.2.2.1 w (hLt.2.2.1 hw.2)]; exact hMap_Tu_T1 hw.1,
     hMap hw.2⟩
  have hMap_Tu_Wa : Set.MapsTo (φ_st a) (h3Tube U2_s rZ_u rTh_u) W_a := fun q hq =>
    ⟨by show φInv_st a (φ_st a q) ∈ h3Tube U2_s rZ_u rTh_u
        rw [(hSta.2.2.2.2.2.2.2.1 q (hT2_st (hTu_sub_T2 hq))).2]; exact hq,
     hMap_aU2 (hTu_sub_T2 hq)⟩
  have hCancel_b : f1ZEqOn W_b (straightInv b (straight b P)) P :=
    hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U_src (h3Tube C1 rZ1 rTh1) W_b hLs.1 hLs.2.1 hLs.2.2.1
      hT1.1 hT1.2.1 hT1_st hWb_open hWb_conic (fun _ h => h.2) hMap_bU1 (fun _ h => h.1) m P hP
  have hEq_sym : f1ZEqOn (h3Tube U2_s rZ_u rTh_u) (ψ a b (straight b P)) (straight a (O.phiOp a b P)) :=
    (hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_a (h3Tube U2_s rZ_u rTh_u) hWa_open hWa_conic
      (fun _ h => hLt.2.2.1 h.2) hTu.1 hTu.2.1 (hTu_sub_T2.trans hT2_st) hMap_Tu_Wa).1 _ _
      ((hPhi_sheaf a b W_b W_a hWb_open hWb_conic (fun _ h => hLs.2.2.1 h.2) hWa_open hWa_conic
        (fun _ h => hUt h.2) hMap_Wa_Wb).1 _ _ hCancel_b)
  have hAna_st_phiP : f1ZIsAnalytic m (h3Tube U2_s rZ_u rTh_u) (straight a (O.phiOp a b P)) :=
    (hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U_tgt (h3Tube U2_s rZ_u rTh_u) hLt.1 hLt.2.1 hLt.2.2.1
      hTu.1 hTu.2.1 (hTu_sub_T2.trans hT2_st) (fun w hw => hMap_aU2 (hTu_sub_T2 hw))).2.2.2.2.1 m _
      ((hPhi_sheaf a b U_src U_tgt hLs.1 hLs.2.1 hLs.2.2.1 hLt.1 hLt.2.1 hUt hMap).2.2.2.2.1 m P hP).1 |>.1
  have hAna_ψP : f1ZIsAnalytic m (h3Tube U2_s rZ_u rTh_u) (ψ a b (straight b P)) :=
    (hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_a (h3Tube U2_s rZ_u rTh_u) hWa_open hWa_conic
      (fun _ h => hLt.2.2.1 h.2) hTu.1 hTu.2.1 (hTu_sub_T2.trans hT2_st) hMap_Tu_Wa).2.2.2.2.1 m _
      ((hPhi_sheaf a b W_b W_a hWb_open hWb_conic (fun _ h => hLs.2.2.1 h.2) hWa_open hWa_conic
        (fun _ h => hUt h.2) hMap_Wa_Wb).2.2.2.2.1 m _
        ((hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h3Tube C1 rZ1 rTh1) W_b hT1.1 hT1.2.1 hT1_st
          hWb_open hWb_conic (fun _ h => hLs.2.2.1 h.2) (fun _ h => h.1)).2.2.2.2.1 m _ hStb_P).1).1 |>.1
  have hLaws := h4c1c1.1 _ _ _ _ Metric.isOpen_ball (lt_min hrZ2_pos (half_pos hδ_pos))
    (lt_min hrTh2_pos (half_pos hδ_pos)) (hWof_open U2_s Metric.isOpen_ball) (hWof_conic U2_s) (fun p hp => ⟨hp.2, hp.1⟩)
  have hTau_l_ana := h4c1_opModIsAnalytic_mono (hWof_open U2_s Metric.isOpen_ball) (hWof_conic U2_s)
    (show W_of U2_s ⊆ W_of C2 from fun p hp => ⟨hU2s_sub hp.1, hp.2⟩) (hS_C.2.2.2.1 d v hvC1)
  have hTau_g_ana := h4c1_opModIsAnalytic_mono (hWof_open U2_s Metric.isOpen_ball) (hWof_conic U2_s)
    (fun p hp => hW2_sub_Wt ⟨hU2s_sub hp.1, hp.2⟩) ((hClause1 a b W_src W_tgt hOv).2.2.2 d v hv)
  have h3 := hLaws.1 m d (ψ a b (straight b P)) (straight a (O.phiOp a b P)) (τ_l a b q0 hq0_ov v) (tau a b v)
    hAna_ψP hAna_st_phiP hTau_l_ana hTau_g_ana hEq_sym
    (fun k' p hp => (hGab d v hv k' p ⟨hB2_t (hC2sub (hU2s_sub hp.1)), hp.2⟩).symm)
    k pt ⟨Metric.mem_ball_self (lt_min hεs_pos (half_pos hδ_pos)), hptC2.2⟩
  rw [h1, h2, h3, hModAct_eq a (O.phiOp a b P) (tau a b v)]

private lemma h4c1_part1_glue_tau_triple
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (h4c1c1 : T_h_4c1c1_local_tau_v1)
    {Lam : ℂ} {n1 : ℕ} (O : IndependentOperatorTuple (Fin n1)) (x : MPt)
    (hC1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O))
    (hUOp_eq : ∀ a, O.UOp a = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.UY a})
    (hOOp_eq : ∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b})
    (hO3Op_eq : ∀ a b c, O.O3Op a b c =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b ∧
        O.phiY a b (f1PhaseToContact q) ∈ O.OY b c ∧ f1PhaseToContact q ∈ O.OY a c})
    (hModDom_eq : ∀ a q t, (q, t) ∈ O.modDom x a ↔ t ≠ 0 ∧ AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q) a)
    (hPhi_sheaf : ∀ a b, f1IsSheafLocalOpMap (O.UOp b) (O.OOp a b) (O.phiOp a b)
      (f1ContactSymplect (O.phiY a b) (O.cY a b)))
    (hCOp_ana : ∀ a b c,
      f1ZIsAnalytic 0 (O.O3Op a b c) (O.COp a b c) ∧
      f1FirstUnitClass (O.O3Op a b c) (O.COp a b c) ∧
      f1ZEqOn (O.O3Op a b c) (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp a b c)) (O.COp a b c)) f1ZOne ∧
      f1ZEqOn (O.O3Op a b c) (f1ZProd 0 0 (O.COp a b c) (f1ZAdjoint 0 (O.COp a b c))) f1ZOne)
    (hCOp_conj : ∀ a b c V_c V_a,
      IsOpen V_c → f1IsConic V_c → V_c ⊆ O.UOp c →
      IsOpen V_a → f1IsConic V_a → V_a ⊆ O.O3Op a b c →
      Set.MapsTo (f1ContactSymplect (O.phiY a c) (O.cY a c)) V_a V_c →
      ∀ m P, f1ZIsAnalytic m V_c P →
        f1ZEqOn V_a (O.phiOp a b (O.phiOp b c P))
          (f1ZProd m 0 (f1ZProd 0 m (O.COp a b c) (O.phiOp a c P)) (f1ZAdjoint 0 (O.COp a b c))))
    (V_st : Fin n1 → Set H3ModQ) (rZ_st rTh_st : Fin n1 → ℝ)
    (φ_st φInv_st : Fin n1 → F1PhasePt → F1PhasePt)
    (straight straightInv : Fin n1 → F1ZSym → F1ZSym)
    (hModAct_eq : ∀ a P v, O.modAct x a P v = h4GermStdModAct (straight a P) v)
    (hSt : h4c1_StProp O x V_st rZ_st rTh_st φ_st φInv_st straight straightInv)
    (Vt_l Vs_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → Set H3ModQ)
    (rZs_l rThs_l rZt_l rTht_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → ℝ)
    (lam_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → H3ModQ → ℂ)
    (τ_l τInv_l : ∀ (a b : Fin n1) (q0 : H3ModQ), ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b → OpModSec → OpModSec)
    (hLoc : h4c1_LocProp O x rZ_st rTh_st φ_st φInv_st straight straightInv Vt_l Vs_l rZs_l rThs_l rZt_l rTht_l lam_l τ_l τInv_l)
    (tau : Fin n1 → Fin n1 → OpModSec → OpModSec)
    (hSemi_fwd : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (V1 V2 : Set H3ModQ) (rZ1 rTh1 : ℝ),
      IsOpen V1 → V1 ⊆ Vs_l a b q0 hq0 → IsOpen V2 → V2 ⊆ Vt_l a b q0 hq0 →
      0 < rZ1 → rZ1 ≤ rZs_l a b q0 hq0 → 0 < rTh1 → rTh1 ≤ rThs_l a b q0 hq0 →
      Set.MapsTo (h4c1_chi O a b) V2 V1 →
      h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h4c1_Wof V1) (h4c1_Wof V2)
        h4GermStdModAct h4GermStdModAct (fun P => straight a (O.phiOp a b (straightInv b P))) (τ_l a b q0 hq0))
    (hSemi_inv : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (V1 V2 : Set H3ModQ) (rZ2 rTh2 : ℝ),
      IsOpen V1 → V1 ⊆ Vs_l a b q0 hq0 → IsOpen V2 → V2 ⊆ Vt_l a b q0 hq0 →
      0 < rZ2 → rZ2 ≤ rZt_l a b q0 hq0 → 0 < rTh2 → rTh2 ≤ rTht_l a b q0 hq0 →
      Set.MapsTo (h4c1_chi O b a) V1 V2 →
      h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h4c1_Wof V2) (h4c1_Wof V1)
        h4GermStdModAct h4GermStdModAct (fun Q => straight b (O.phiOp b a (straightInv a Q))) (τInv_l a b q0 hq0))
    (hMatched_balls : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (V1 V2 : Set H3ModQ) (q1 : H3ModQ),
      IsOpen V1 → V1 ⊆ Vs_l a b q0 hq0 → IsOpen V2 → V2 ⊆ Vt_l a b q0 hq0 →
      q1 ∈ V2 → h4c1_chi O a b q1 ∈ V1 →
      ∃ B1 B2 : Set H3ModQ,
        IsOpen B1 ∧ IsPreconnected B1 ∧ h4c1_chi O a b q1 ∈ B1 ∧ B1 ⊆ V1 ∧
        IsOpen B2 ∧ IsPreconnected B2 ∧ q1 ∈ B2 ∧ B2 ⊆ V2 ∧
        Set.MapsTo (h4c1_chi O a b) B2 B1 ∧ Set.MapsTo (h4c1_chi O b a) B1 B2)
    (hGlue_eq : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
      OpModOvPair O x a b W_src W_tgt → ((q0 0, q0 1), (1 : ℂ)) ∈ W_tgt →
      ∃ B1 B2 : Set H3ModQ,
        IsOpen B1 ∧ IsPreconnected B1 ∧ h4c1_chi O a b q0 ∈ B1 ∧ B1 ⊆ Vs_l a b q0 hq0 ∧ h4c1_Wof B1 ⊆ W_src ∧
        IsOpen B2 ∧ IsPreconnected B2 ∧ q0 ∈ B2 ∧ B2 ⊆ Vt_l a b q0 hq0 ∧ h4c1_Wof B2 ⊆ W_tgt ∧
        Set.MapsTo (h4c1_chi O a b) B2 B1 ∧ Set.MapsTo (h4c1_chi O b a) B1 B2 ∧
        ∀ d v, opModIsAnalytic d W_src v → opModEqOn (h4c1_Wof B2) (tau a b v) (τ_l a b q0 hq0 v))
    (hClause1 : ∀ a b W_src W_tgt, OpModOvPair O x a b W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (tau a b m1) (tau a b m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (tau a b (opModAdd m1 m2)) (opModAdd (tau a b m1) (tau a b m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (tau a b (opModSmul c v)) (opModSmul c (tau a b v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (tau a b v))) :
    ∀ a b c W_k W_3,
      IsOpen W_k ∧ (∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_k) →
      W_k ⊆ opModDomOv O x c b ∩ opModDomOv O x c a →
      IsOpen W_3 ∧ (∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_3) →
      W_3 ⊆ opModDom3 O x a b c →
      (∀ pt ∈ W_3, (p1p1Coord (O.modPatch a) (O.modPatch c) pt.1, pt.2) ∈ W_k) →
      ∀ d v, opModIsAnalytic d W_k v →
        opModEqOn W_3 (tau a b (tau b c v)) (O.modAct x a (O.COp a b c) (tau a c v)) := by
  have hAt := hC1.1.1
  have hCon := hC1.1.2.1
  dsimp only [opToCalibratedAffine] at hAt hCon
  let χ : Fin n1 → Fin n1 → H3ModQ → H3ModQ := h4c1_chi O
  let Φ : Fin n1 → Fin n1 → F1PhasePt → F1PhasePt := fun a b w =>
    φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a w))
  let ψ : Fin n1 → Fin n1 → F1ZSym → F1ZSym := fun a b P =>
    straight a (O.phiOp a b (straightInv b P))
  let W_of : Set H3ModQ → Set ((ℂ × ℂ) × ℂ) := h4c1_Wof
  have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  have hWof_open : ∀ V, IsOpen V → IsOpen (W_of V) := fun V hOV =>
    (hOV.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
  have hWof_conic : ∀ V, ∀ p ∈ W_of V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W_of V := fun V p hp =>
    ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
  have hBall_in_W : ∀ (W : Set ((ℂ × ℂ) × ℂ)) (pt : (ℂ × ℂ) × ℂ),
      IsOpen W → (∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W) → pt ∈ W →
      ∃ ε > 0, W_of (Metric.ball ![pt.1.1, pt.1.2] ε) ⊆ W := by
    intro W pt hOW hCW hpt
    have hpt1 : (pt.1, (1 : ℂ)) ∈ W := by
      have h := (hCW pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hCW pt hpt).1)
      rwa [inv_mul_cancel₀ (hCW pt hpt).1] at h
    obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hOW (pt.1, (1 : ℂ)) hpt1
    refine ⟨ε, hε_pos, fun p ⟨hpV, hpt0⟩ => ?_⟩
    have hp1 : (p.1, (1 : ℂ)) ∈ W := by
      apply hε; rw [Metric.mem_ball, Prod.dist_eq, dist_self]; refine max_lt ?_ hε_pos
      rw [Prod.dist_eq]; exact max_lt
        ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 0).trans_lt (Metric.mem_ball.mp hpV))
        ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 1).trans_lt (Metric.mem_ball.mp hpV))
    have h := (hCW _ hp1).2 p.2 hpt0; rwa [mul_one] at h
  have hχ_inv_pt : ∀ a b (q : H3ModQ), ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x a b → χ b a (χ a b q) = q := by
    intro a b q hq
    have h := h4c1_p1p1Coord_inv (O.modPatch a) (O.modPatch b) (q 0, q 1) hq.2.1 hq.2.2.1
    ext m; fin_cases m
    · simpa [χ, h4c1_chi] using congrArg Prod.fst h
    · simpa [χ, h4c1_chi] using congrArg Prod.snd h
  intro a b c W_k W_3 hWk hWk_sub hW3 hW3_sub hMap3 d v hv k pt hpt
  have hpt1 : (pt.1, (1 : ℂ)) ∈ W_3 := by
    have h := (hW3.2 pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hW3.2 pt hpt).1)
    rwa [inv_mul_cancel₀ (hW3.2 pt hpt).1] at h
  let q0 : H3ModQ := ![pt.1.1, pt.1.2]
  have hq0_3 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDom3 O x a b c := hW3_sub hpt1
  have hq0_ab : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b := hq0_3.1.1
  have hq0_ac : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a c := hq0_3.1.2
  let qb0 : H3ModQ := χ a b q0
  let qc0 : H3ModQ := χ a c q0
  have hqb0_bc : ((qb0 0, qb0 1), (1 : ℂ)) ∈ opModDomOv O x b c := hq0_3.2.2.2.2.2.2.2
  have hχ_comp : ∀ q : H3ModQ, ((q 0, q 1), (1 : ℂ)) ∈ opModDom3 O x a b c → χ b c (χ a b q) = χ a c q := fun q hq => by
    have h := h4c1_p1p1Coord_comp (O.modPatch a) (O.modPatch b) (O.modPatch c) (q 0, q 1) hq.1.1.2.1 hq.1.1.2.2.1
    ext m; fin_cases m
    · simpa [χ] using congrArg Prod.fst h
    · simpa [χ] using congrArg Prod.snd h
  have hqc0_eq : χ b c qb0 = qc0 := hχ_comp q0 hq0_3
  have hqc0_Wk : ((qc0 0, qc0 1), (1 : ℂ)) ∈ W_k := hMap3 _ hpt1
  obtain ⟨εk, hεk_pos, hεk⟩ := hBall_in_W W_k _ hWk.1 hWk.2 hqc0_Wk
  obtain ⟨ε3, hε3_pos, hε3⟩ := hBall_in_W W_3 _ hW3.1 hW3.2 hpt1
  have hεk_eq : (![qc0 0, qc0 1] : H3ModQ) = qc0 := by ext m; fin_cases m <;> rfl
  rw [hεk_eq] at hεk
  change W_of (Metric.ball q0 ε3) ⊆ W_3 at hε3
  obtain ⟨hOVt_ab, _, hq0_ab_V, hOVs_ab, _, hqb0_ab_V, hrZs_ab, hrZs_ab_st, hrThs_ab, hrThs_ab_st,
    hrZt_ab, hrZt_ab_st, hrTht_ab, hrTht_ab_st, _, hVs_ab_ov, _, _, _, hψSh_ab,
    hχC_ab, hχInvC_ab, hΦC_ab, _, hΦH_ab, _, hLam_ab, _, hPr_ab, _, _, _⟩ := hLoc a b q0 hq0_ab
  obtain ⟨hOVt_bc, _, hqb0_bc_V, hOVs_bc, _, hqc0_bc_V, hrZs_bc, hrZs_bc_st, hrThs_bc, hrThs_bc_st,
    hrZt_bc, hrZt_bc_st, hrTht_bc, hrTht_bc_st, hVt_bc_ov, hVs_bc_ov, _, hφb_Obc, _, hψSh_bc,
    _, _, hΦC_bc, _, hΦH_bc, _, hLam_bc, _, hPr_bc, _, _, _⟩ := hLoc b c qb0 hqb0_bc
  obtain ⟨hOVt_ac, _, hq0_ac_V, hOVs_ac, _, hqc0_ac_V, hrZs_ac, hrZs_ac_st, hrThs_ac, hrThs_ac_st,
    hrZt_ac, hrZt_ac_st, hrTht_ac, hrTht_ac_st, _, _, _, hφa_Oac, hφc_Oca, _,
    _, _, _, _, _, _, _, _, hPr_ac, _, _, hInv_ac⟩ := hLoc a c q0 hq0_ac
  -- Build tiny matched balls B_a ∋ q0 (⊆ W_3), B_b := χ a b '' B_a, B_c := χ a c '' B_a (⊆ W_k)!
  have hV_a0_open : IsOpen (Vt_l a b q0 hq0_ab ∩ Vt_l a c q0 hq0_ac ∩ Metric.ball q0 ε3) :=
    (hOVt_ab.inter hOVt_ac).inter Metric.isOpen_ball
  have hV_c0_open : IsOpen (Vs_l b c qb0 hqb0_bc ∩ Vs_l a c q0 hq0_ac ∩ Metric.ball qc0 εk) :=
    (hOVs_bc.inter hOVs_ac).inter Metric.isOpen_ball
  have hV_b0_open : IsOpen (Vs_l a b q0 hq0_ab ∩ Vt_l b c qb0 hqb0_bc) := hOVs_ab.inter hOVt_bc
  have hχab_ca : ContinuousAt (χ a b) q0 := hχC_ab.continuousAt (hOVt_ab.mem_nhds hq0_ab_V)
  obtain ⟨ε_b, hεb_pos, hεb⟩ := Metric.eventually_nhds_iff.mp
    (hχab_ca.preimage_mem_nhds (hV_b0_open.mem_nhds ⟨hqb0_ab_V, hqb0_bc_V⟩))
  obtain ⟨B_c, B_a, hOBc, hPreBc, hqc0Bc, hBc_sub, hOBa, _, hq0Ba, hBa_sub, hMac, hMca⟩ :=
    hMatched_balls a c q0 hq0_ac (Vs_l b c qb0 hqb0_bc ∩ Vs_l a c q0 hq0_ac ∩ Metric.ball qc0 εk)
      (Vt_l a b q0 hq0_ab ∩ Vt_l a c q0 hq0_ac ∩ Metric.ball q0 ε3 ∩ Metric.ball q0 ε_b) q0
      hV_c0_open (Set.inter_subset_left.trans Set.inter_subset_right)
      (hV_a0_open.inter Metric.isOpen_ball) (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right))
      ⟨⟨⟨hq0_ab_V, hq0_ac_V⟩, Metric.mem_ball_self hε3_pos⟩, Metric.mem_ball_self hεb_pos⟩
      ⟨⟨by change χ b c qb0 ∈ Vs_l b c qb0 hqb0_bc at hqc0_bc_V; rwa [hqc0_eq] at hqc0_bc_V, hqc0_ac_V⟩, Metric.mem_ball_self hεk_pos⟩
  -- Build B_b := χ a b '' B_a (open, maps into B_c under χ b c, and B_a maps into B_b under χ a b)
  obtain ⟨B_b, B_a', hOBb, _, hqb0Bb, hBb_sub, hOBa', _, hq0Ba', hBa'_sub, hMab, hMba⟩ :=
    hMatched_balls a b q0 hq0_ab (Vs_l a b q0 hq0_ab ∩ Vt_l b c qb0 hqb0_bc) B_a q0
      hV_b0_open Set.inter_subset_left hOBa (hBa_sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left)))
      hq0Ba ⟨hqb0_ab_V, hqb0_bc_V⟩
  -- Shrink B_c' := χ a c '' B_a' so B_a' ↔ B_c' and B_a' ↔ B_b and χ b c : B_b → B_c'
  obtain ⟨B_c', B_a'', hOBc', hPreBc', hqc0Bc', hBc'_sub, hOBa'', _, hq0Ba'', hBa''_sub, hMac', hMca'⟩ :=
    hMatched_balls a c q0 hq0_ac B_c B_a' q0
      hOBc (hBc_sub.trans (Set.inter_subset_left.trans Set.inter_subset_right))
      hOBa' (hBa'_sub.trans (hBa_sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right))))
      hq0Ba' hqc0Bc
  -- Wait: B_b' := χ a b '' B_a'' is open and maps bijectively to B_a'' AND into B_c' under χ b c!
  obtain ⟨B_b', B_a3, hOBb', _, hqb0Bb', hBb'_sub, hOBa3, _, hq0Ba3, hBa3_sub, hMab3, hMba3⟩ :=
    hMatched_balls a b q0 hq0_ab B_b B_a'' q0
      hOBb (hBb_sub.trans Set.inter_subset_left)
      hOBa'' (hBa''_sub.trans (hBa'_sub.trans (hBa_sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left)))))
      hq0Ba'' hqb0Bb
  -- Finally shrink B_c3 := χ a c '' B_a3 and B_b3 := χ a b '' B_a3? Wait: we only need B_a3 ⊆ B_a'', B_b' ⊆ B_b, B_c' ⊇ χ a c '' B_a3!
  -- Even better: for T_h_4b2 Part (2.2) we need B_c3 ↔ B_a3 bijective (so τInv_l a c is a two-sided inverse on (B_c3, B_a3)!)
  -- Notice if we start from B_a3, let B_c3 := χ a c '' B_a3 = B_c' ∩ χ c a ⁻¹' B_a3! And χ b c '' B_b' = χ b c '' (χ a b '' B_a3) = χ a c '' B_a3 = B_c3!
  -- Check that! B_b' := χ a b '' B_a3 ALREADY satisfies χ b c (B_b') ⊆ B_c3!
  have hBa3_W3 : W_of B_a3 ⊆ W_3 := fun p hp => hε3 ⟨((hBa_sub (hBa'_sub (hBa''_sub (hBa3_sub hp.1)))).1).2, hp.2⟩
  have hBa3_3 : ∀ q ∈ B_a3, ((q 0, q 1), (1 : ℂ)) ∈ opModDom3 O x a b c := fun q hq =>
    hW3_sub (hBa3_W3 ⟨by have : (![q 0, q 1] : H3ModQ) = q := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq, one_ne_zero⟩)
  obtain ⟨B_c3, B_a4, hOBc3, hPreBc3, hqc0Bc3, hBc3_sub, hOBa4, _, hq0Ba4, hBa4_sub, hMac4, hMca4⟩ :=
    hMatched_balls a c q0 hq0_ac B_c' B_a3 q0
      hOBc' (hBc'_sub.trans (hBc_sub.trans (Set.inter_subset_left.trans Set.inter_subset_right)))
      hOBa3 (hBa3_sub.trans (hBa''_sub.trans (hBa'_sub.trans (hBa_sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right))))))
      hq0Ba3 hqc0Bc'
  have hBa4_W3 : W_of B_a4 ⊆ W_3 := fun p hp => hBa3_W3 ⟨hBa4_sub hp.1, hp.2⟩
  have hBc3_Wk : W_of B_c3 ⊆ W_k := fun p hp => hεk ⟨(hBc_sub (hBc'_sub (hBc3_sub hp.1))).2, hp.2⟩
  have hMap_bc_b' : Set.MapsTo (χ b c) (B_b' ∩ χ b a ⁻¹' B_a4) B_c3 := by
    intro p ⟨hp_b', hp_a4⟩
    have hEq : χ b c p = χ a c (χ b a p) := by
      rw [← hχ_comp (χ b a p) (hBa3_3 _ (hBa4_sub hp_a4))]
      have hba_ov : ((p 0, p 1), (1 : ℂ)) ∈ opModDomOv O x b a := hVs_ab_ov p (hBb_sub (hBb'_sub hp_b')).1
      rw [hχ_inv_pt b a p hba_ov]
    rw [hEq]; exact hMac4 hp_a4
  let B_b4 : Set H3ModQ := B_b' ∩ χ b a ⁻¹' B_a4
  have hOBb4 : IsOpen B_b4 :=
    (hχInvC_ab.mono (hBb'_sub.trans (hBb_sub.trans Set.inter_subset_left))).isOpen_inter_preimage hOBb' hOBa4
  have hMap_ab4 : Set.MapsTo (χ a b) B_a4 B_b4 := fun q hq =>
    ⟨hMab3 (hBa4_sub hq), by show χ b a (χ a b q) ∈ B_a4; rw [hχ_inv_pt a b q (hBa3_3 q (hBa4_sub hq)).1.1]; exact hq⟩
  -- Shrink rZ_a4, rTh_a4 around q0 so φ_st a maps h3Tube B_a5 rZ_a5 rTh_a5 into O.O3Op a b c (and Φ a b maps into h3Tube B_b4 rZ_b rTh_b)!
  have hCOp := hCOp_ana a b c
  have hSta := hSt a; have hStb := hSt b; have hStc := hSt c
  have hO3_open : IsOpen (O.O3Op a b c) := by
    have hSec_open : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have h1 : IsOpen (O.OOp a b ∩ O.OOp a c) := by
      rw [hOOp_eq, hOOp_eq]
      exact (h4c1_phaseToContact_continuousOn.isOpen_inter_preimage hSec_open (hAt.2.1 a b).1).inter
        (h4c1_phaseToContact_continuousOn.isOpen_inter_preimage hSec_open (hAt.2.1 a c).1)
    have hCont : ContinuousOn (fun q => O.phiY a b (f1PhaseToContact q)) (O.OOp a b ∩ O.OOp a c) :=
      ((hAt.2.2.2.1 a b).continuousOn).comp (h4c1_phaseToContact_continuousOn.mono fun _ h => by rw [hOOp_eq] at h; exact h.1.1)
        (fun _ h => by rw [hOOp_eq] at h; exact h.1.2)
    have hEq : O.O3Op a b c = (O.OOp a b ∩ O.OOp a c) ∩ (fun q => O.phiY a b (f1PhaseToContact q)) ⁻¹' O.OY b c := by
      ext q; rw [hO3Op_eq, hOOp_eq, hOOp_eq]; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, ⟨h1, h4⟩⟩, h3⟩, fun ⟨⟨⟨h1, h2⟩, ⟨_, h4⟩⟩, h3⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]; exact hCont.isOpen_inter_preimage h1 (hAt.2.1 b c).1
  -- Shrink tiny ball U_a ∋ q0 inside B_a4 with rZ_a, rTh_a so φ_st a maps h3Tube U_a rZ_a rTh_a into O.O3Op a b c!
  let pt0_a : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  have hq0_Vsta : q0 ∈ V_st a := by
    have h := hSta.2.2.2.1 (q0 0, q0 1) hq0_ab.2.2.2.1
    have : (![q0 0, q0 1] : H3ModQ) = q0 := by ext m; fin_cases m <;> rfl
    rwa [this] at h
  have hpt0_a_mem : pt0_a ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a) :=
    ⟨one_ne_zero, by have : h3BaseQ pt0_a = q0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact hq0_Vsta,
     by simp [pt0_a, hSta.2.1], by simp [pt0_a, hSta.2.2.1], by simp [pt0_a, hSta.2.2.1]⟩
  obtain ⟨ta', hta'_ne, hφa_pt0⟩ := hSta.2.2.2.2.2.2.2.2.2.2.2.2.1 pt0_a
    ⟨hpt0_a_mem, ⟨by simp [pt0_a], by simp [pt0_a], by simp [pt0_a], by simp [pt0_a]⟩⟩ hq0_ab.2.2.2.1
  have hφa_O3 : φ_st a pt0_a ∈ O.O3Op a b c := by
    rw [hφa_pt0, hO3Op_eq]
    have hq2 : (h3BaseQ pt0_a 0, h3BaseQ pt0_a 1) = (q0 0, q0 1) := rfl; rw [hq2]
    refine ⟨h4c1_contactToPhase_in_sector _ hta'_ne, ?_, ?_, ?_⟩
    · rw [h4c1_phaseToContact_contactToPhase _ hta'_ne]; exact (h4c1_atlas_in_overlap hAt hq0_ab.2.2.2.1 hq0_ab.2.2.2.2.1).1
    · rw [h4c1_phaseToContact_contactToPhase _ hta'_ne, (h4c1_atlas_in_overlap hAt hq0_ab.2.2.2.1 hq0_ab.2.2.2.2.1).2]
      exact (h4c1_atlas_in_overlap hAt hq0_ab.2.2.2.2.1 hq0_ac.2.2.2.2.1).1
    · rw [h4c1_phaseToContact_contactToPhase _ hta'_ne]; exact (h4c1_atlas_in_overlap hAt hq0_ac.2.2.2.1 hq0_ac.2.2.2.2.1).1
  obtain ⟨δ_3, hδ3_pos, hδ3⟩ := Metric.eventually_nhds_iff.mp
    ((hSta.2.2.2.2.1 pt0_a hpt0_a_mem).continuousAt.preimage_mem_nhds (hO3_open.mem_nhds hφa_O3))
  obtain ⟨ε_a4, hεa4_pos, hεa4⟩ := Metric.isOpen_iff.mp hOBa4 q0 hq0Ba4
  obtain ⟨ε_va, hεva_pos, hεva⟩ := Metric.isOpen_iff.mp hSta.1 q0 hq0_Vsta
  let ε_u := min (min ε_a4 ε_va) (δ_3 / 2)
  let rZ_u := min (min (rZt_l a b q0 hq0_ab) (rZt_l a c q0 hq0_ac)) (δ_3 / 2)
  let rTh_u := min (min (rTht_l a b q0 hq0_ab) (rTht_l a c q0 hq0_ac)) (δ_3 / 2)
  have hεu_pos : 0 < ε_u := lt_min (lt_min hεa4_pos hεva_pos) (half_pos hδ3_pos)
  have hrZu_pos : 0 < rZ_u := lt_min (lt_min hrZt_ab hrZt_ac) (half_pos hδ3_pos)
  have hrThu_pos : 0 < rTh_u := lt_min (lt_min hrTht_ab hrTht_ac) (half_pos hδ3_pos)
  -- Match U_c ↔ U_a inside (B_c3, Metric.ball q0 ε_u)!
  obtain ⟨U_c, U_a, hOUc, hPreUc, hqc0Uc, hUc_sub, hOUa, _, hq0Ua, hUa_sub, hM_ac_u, hM_ca_u⟩ :=
    hMatched_balls a c q0 hq0_ac B_c3 (Metric.ball q0 ε_u) q0
      hOBc3 (hBc3_sub.trans (hBc'_sub.trans (hBc_sub.trans (Set.inter_subset_left.trans Set.inter_subset_right))))
      Metric.isOpen_ball (((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hεa4).trans
        (hBa4_sub.trans (hBa3_sub.trans (hBa''_sub.trans (hBa'_sub.trans (hBa_sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right))))))))
      (Metric.mem_ball_self hεu_pos) hqc0Bc3
  have hUa_Ba4 : U_a ⊆ B_a4 := hUa_sub.trans ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hεa4)
  let U_b : Set H3ModQ := B_b4 ∩ χ b a ⁻¹' U_a
  have hOUb : IsOpen U_b :=
    (hχInvC_ab.mono (Set.inter_subset_left.trans (hBb'_sub.trans (hBb_sub.trans Set.inter_subset_left)))).isOpen_inter_preimage hOBb4 hOUa
  have hMap_ab_u : Set.MapsTo (χ a b) U_a U_b := fun q hq =>
    ⟨hMap_ab4 (hUa_Ba4 hq), by show χ b a (χ a b q) ∈ U_a; rw [hχ_inv_pt a b q (hBa3_3 q (hBa4_sub (hUa_Ba4 hq))).1.1]; exact hq⟩
  have hMap_bc_u : Set.MapsTo (χ b c) U_b U_c := by
    intro p ⟨hp_b4, hp_Ua⟩
    have hEq : χ b c p = χ a c (χ b a p) := by
      rw [← hχ_comp (χ b a p) (hBa3_3 _ (hBa4_sub (hUa_Ba4 hp_Ua)))]
      have hba_ov : ((p 0, p 1), (1 : ℂ)) ∈ opModDomOv O x b a := hVs_ab_ov p (hBb_sub (hBb'_sub hp_b4.1)).1
      rw [hχ_inv_pt b a p hba_ov]
    rw [hEq]; exact hM_ac_u hp_Ua
  have hTu_O3 : Set.MapsTo (φ_st a) (h3Tube U_a rZ_u rTh_u) (O.O3Op a b c) := by
    intro w hw; have hp0 := hw.1
    have hwBig : w ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a) :=
      ⟨hw.1, hεva (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hUa_sub hw.2.1)),
       lt_of_lt_of_le hw.2.2.1 (((min_le_left _ _).trans (min_le_left _ _)).trans hrZt_ab_st),
       lt_of_lt_of_le hw.2.2.2.1 (((min_le_left _ _).trans (min_le_left _ _)).trans hrTht_ab_st),
       lt_of_lt_of_le hw.2.2.2.2 (((min_le_left _ _).trans (min_le_left _ _)).trans hrTht_ab_st)⟩
    let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
    have hdist : dist wn pt0_a < δ_3 := by
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · rw [dist_pi_lt_iff hδ3_pos]; intro n; fin_cases n
        · simpa [wn, pt0_a, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ3_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q0 0).trans_lt (Metric.mem_ball.mp (hUa_sub hw.2.1))).trans_le ((min_le_right _ _).trans (half_lt_self hδ3_pos).le)
        · exact ((dist_le_pi_dist (h3BaseQ w) q0 1).trans_lt (Metric.mem_ball.mp (hUa_sub hw.2.1))).trans_le ((min_le_right _ _).trans (half_lt_self hδ3_pos).le)
      · rw [dist_pi_lt_iff hδ3_pos]; intro n; fin_cases n
        · simp [wn, pt0_a, inv_mul_cancel₀ hp0, hδ3_pos]
        · have h1' : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh_u := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
          simpa [wn, pt0_a, dist_zero_right] using h1'.trans_le ((min_le_right _ _).trans (half_lt_self hδ3_pos).le)
        · have h2' : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh_u := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
          simpa [wn, pt0_a, dist_zero_right] using h2'.trans_le ((min_le_right _ _).trans (half_lt_self hδ3_pos).le)
    have hMem := hδ3 hdist
    dsimp only [wn] at hMem; rw [hSta.2.2.2.2.2.2.2.2.2.1 w hwBig (w.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
    rw [hO3Op_eq] at hMem ⊢
    refine ⟨(hSta.2.2.2.2.2.2.2.1 w hwBig).1, ?_⟩
    simpa only [h4c1_phaseToContact_conic (inv_ne_zero hp0)] using hMem.2
  -- Straightened COp a b c and its adjoint on h3Tube U_a rZ_u rTh_u!
  have hTu_oc := h4c1_h3Tube_open_conic hOUa hrZu_pos hrThu_pos
  have hTu_st : h3Tube U_a rZ_u rTh_u ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) := fun w hw =>
    ⟨hw.1, hεva (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hUa_sub hw.2.1)),
     lt_of_lt_of_le hw.2.2.1 (((min_le_left _ _).trans (min_le_left _ _)).trans hrZt_ab_st),
     lt_of_lt_of_le hw.2.2.2.1 (((min_le_left _ _).trans (min_le_left _ _)).trans hrTht_ab_st),
     lt_of_lt_of_le hw.2.2.2.2 (((min_le_left _ _).trans (min_le_left _ _)).trans hrTht_ab_st)⟩
  have hO3_conic : f1IsConic (O.O3Op a b c) := fun q hq lam hlam => by
    rw [hO3Op_eq] at hq ⊢; exact ⟨mul_ne_zero hlam hq.1, by simpa only [h4c1_phaseToContact_conic hlam] using hq.2⟩
  have hO3_Ua : O.O3Op a b c ⊆ O.UOp a := fun q hq => by
    rw [hO3Op_eq] at hq; rw [hUOp_eq]; exact ⟨hq.1, (hAt.2.1 a b).2 hq.2.1⟩
  have hL_st_a := hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.O3Op a b c) (h3Tube U_a rZ_u rTh_u)
    hO3_open hO3_conic hO3_Ua hTu_oc.1 hTu_oc.2.1 hTu_st hTu_O3
  let C_st := straight a (O.COp a b c)
  let C_st_adj := straight a (f1ZAdjoint 0 (O.COp a b c))
  have hCst_ana : f1ZIsAnalytic 0 (h3Tube U_a rZ_u rTh_u) C_st := (hL_st_a.2.2.2.2.1 0 _ hCOp.1).1
  have hCst_adj_ana : f1ZIsAnalytic 0 (h3Tube U_a rZ_u rTh_u) C_st_adj :=
    (hL_st_a.2.2.2.2.1 0 _ (h4c1_f1ZAdjoint_analytic hF1 hCOp.1)).1
  have hCst_pr1 : ∀ q ∈ h3Tube U_a rZ_u rTh_u, f1Principal 0 C_st q = 1 := fun q hq => by
    rw [(hL_st_a.2.2.2.2.1 0 _ hCOp.1).2 q hq]; exact hCOp.2.1.2 _ (hTu_O3 hq)
  have hCst_u1 : f1ZEqOn (h3Tube U_a rZ_u rTh_u) (f1ZProd 0 0 C_st_adj C_st) f1ZOne := fun d' q hq =>
    ((hL_st_a.2.2.2.2.2.1 0 0 _ _ (h4c1_f1ZAdjoint_analytic hF1 hCOp.1) hCOp.1 d' q hq).symm.trans
      (hL_st_a.1 _ _ hCOp.2.2.1 d' q hq)).trans (hL_st_a.2.1 d' q hq)
  have hCst_u2 : f1ZEqOn (h3Tube U_a rZ_u rTh_u) (f1ZProd 0 0 C_st C_st_adj) f1ZOne := fun d' q hq =>
    ((hL_st_a.2.2.2.2.2.1 0 0 _ _ hCOp.1 (h4c1_f1ZAdjoint_analytic hF1 hCOp.1) d' q hq).symm.trans
      (hL_st_a.1 _ _ hCOp.2.2.2 d' q hq)).trans (hL_st_a.2.1 d' q hq)
  -- Define F1, F2, F1Inv on (W_of U_c, W_of U_a) and compare via T_h_4b2 Part (2.2) with ψ_cmp := ψ a b ∘ ψ b c!
  let rZ_c := min (rZs_l b c qb0 hqb0_bc) (rZs_l a c q0 hq0_ac)
  let rTh_c := min (rThs_l b c qb0 hqb0_bc) (rThs_l a c q0 hq0_ac)
  have hrZc_pos : 0 < rZ_c := lt_min hrZs_bc hrZs_ac
  have hrThc_pos : 0 < rTh_c := lt_min hrThs_bc hrThs_ac
  have hUc_bc : U_c ⊆ Vs_l b c qb0 hqb0_bc := hUc_sub.trans (hBc3_sub.trans (hBc'_sub.trans (hBc_sub.trans (Set.inter_subset_left.trans Set.inter_subset_left))))
  have hUc_ac : U_c ⊆ Vs_l a c q0 hq0_ac := hUc_sub.trans (hBc3_sub.trans (hBc'_sub.trans (hBc_sub.trans (Set.inter_subset_left.trans Set.inter_subset_right))))
  have hUb_ab : U_b ⊆ Vs_l a b q0 hq0_ab := Set.inter_subset_left.trans (Set.inter_subset_left.trans (hBb'_sub.trans (hBb_sub.trans Set.inter_subset_left)))
  have hUb_bc : U_b ⊆ Vt_l b c qb0 hqb0_bc := Set.inter_subset_left.trans (Set.inter_subset_left.trans (hBb'_sub.trans (hBb_sub.trans Set.inter_subset_right)))
  have hUa_ab : U_a ⊆ Vt_l a b q0 hq0_ab := hUa_Ba4.trans (hBa4_sub.trans (hBa3_sub.trans (hBa''_sub.trans (hBa'_sub.trans (hBa_sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left)))))))
  have hUa_ac : U_a ⊆ Vt_l a c q0 hq0_ac := hUa_Ba4.trans (hBa4_sub.trans (hBa3_sub.trans (hBa''_sub.trans (hBa'_sub.trans (hBa_sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right)))))))
  have hS_bc := hSemi_fwd b c qb0 hqb0_bc U_c U_b rZ_c rTh_c hOUc hUc_bc hOUb hUb_bc hrZc_pos (min_le_left _ _) hrThc_pos (min_le_left _ _) hMap_bc_u
  have hS_ab := hSemi_fwd a b q0 hq0_ab U_b U_a (rZs_l a b q0 hq0_ab) (rThs_l a b q0 hq0_ab) hOUb hUb_ab hOUa hUa_ab hrZs_ab le_rfl hrThs_ab le_rfl hMap_ab_u
  have hS_ac := hSemi_fwd a c q0 hq0_ac U_c U_a rZ_c rTh_c hOUc hUc_ac hOUa hUa_ac hrZc_pos (min_le_right _ _) hrThc_pos (min_le_right _ _) hM_ac_u
  have hS_ac_inv := hSemi_inv a c q0 hq0_ac U_c U_a (rZt_l a c q0 hq0_ac) (rTht_l a c q0 hq0_ac) hOUc hUc_ac hOUa hUa_ac hrZt_ac le_rfl hrTht_ac le_rfl hM_ca_u
  have hInv_u := hInv_ac U_c U_a hOUc hUc_ac hOUa hUa_ac hM_ac_u hM_ca_u
  have hLaws_a := h4c1c1.1 _ _ _ _ hOUa hrZu_pos hrThu_pos (hWof_open U_a hOUa) (hWof_conic U_a) (fun p hp => ⟨hp.2, hp.1⟩)
  -- Shrink U_a_s ⊆ U_a, U_b_s ⊆ U_b, U_c_s ⊆ U_c? No, shrink rZ_u, rTh_u small enough at each q ∈ U_a for semilinearity of F1 & F2!
  -- Wait: for h4IsOpModSemiOn (h3Tube U_c rZ_c rTh_c) (W_of U_c) (W_of U_a) _ _ (fun P => ψ a b (ψ b c P)) F1 / F2:
  -- Let's check BOTH F1 and F2 pointwise at each pt ∈ W_of U_a!
  let F1 : OpModSec → OpModSec := fun w => h4GermStdModAct C_st (τ_l a c q0 hq0_ac w)
  let F2 : OpModSec → OpModSec := fun w => τ_l a b q0 hq0_ab (τ_l b c qb0 hqb0_bc w)
  let F1Inv : OpModSec → OpModSec := fun w => τInv_l a c q0 hq0_ac (h4GermStdModAct C_st_adj w)
  let ψ_cmp : F1ZSym → F1ZSym := fun P => ψ a b (ψ b c P)
  -- Check F2 is ψ_cmp-semilinear on (h3Tube U_c rZ_c rTh_c, W_of U_c, W_of U_a)!
  -- Wait: to compose hS_bc and hS_ab on P analytic on h3Tube U_c rZ_c rTh_c, we need ψ b c P analytic on h3Tube U_b' rZ_b' rTh_b' locally around each q ∈ U_a!
  -- Even easier: shrink rZ_c_s, rTh_c_s? NO! At any q ∈ U_a, Φ b c maps a tiny tube around χ a b q into h3Tube U_c rZ_c rTh_c, so ψ b c P is analytic on that tiny tube!
  -- Let's check: does h4IsOpModSemiOn for F1 and F2 work by the EXACT local ball argument around every q1 ∈ U_a?
  -- YES!! Just prove a 30-line local equality for P analytic on h3Tube U_c rZ_c rTh_c!
  have hF1_semi : h4IsOpModSemiOn (h3Tube U_c rZ_c rTh_c) (W_of U_c) (W_of U_a) h4GermStdModAct h4GermStdModAct ψ_cmp F1 := by
    refine ⟨fun d' m1 m2 hm1 hm2 heq => hLaws_a.1 0 d' C_st C_st _ _ hCst_ana hCst_ana
        (hS_ac.2.2.2.1 d' m1 hm1) (hS_ac.2.2.2.1 d' m2 hm2) (fun _ _ _ => rfl) (hS_ac.1 d' m1 m2 hm1 hm2 heq),
      fun d' m1 m2 hm1 hm2 k' p hp =>
        (hLaws_a.1 0 d' C_st C_st _ _ hCst_ana hCst_ana (hS_ac.2.2.2.1 d' _ (h4c1_opModIsAnalytic_add hm1 hm2))
          (h4c1_opModIsAnalytic_add (hS_ac.2.2.2.1 d' m1 hm1) (hS_ac.2.2.2.1 d' m2 hm2))
          (fun _ _ _ => rfl) (hS_ac.2.1 d' m1 m2 hm1 hm2) k' p hp).trans
        (hLaws_a.2.2.2.2.2.2.1 0 d' C_st _ _ hCst_ana (hS_ac.2.2.2.1 d' m1 hm1) (hS_ac.2.2.2.1 d' m2 hm2) k' p hp),
      fun d' c' w hw k' p hp =>
        (hLaws_a.1 0 d' C_st C_st _ _ hCst_ana hCst_ana (hS_ac.2.2.2.1 d' _ (h4c1_opModIsAnalytic_smul hw))
          (h4c1_opModIsAnalytic_smul (hS_ac.2.2.2.1 d' w hw))
          (fun _ _ _ => rfl) (hS_ac.2.2.1 d' c' w hw) k' p hp).trans
        (hLaws_a.2.2.2.2.2.2.2 0 d' c' C_st _ hCst_ana (hS_ac.2.2.2.1 d' w hw) k' p hp),
      fun d' w hw => by simpa only [zero_add] using hLaws_a.2.1 0 d' C_st _ hCst_ana (hS_ac.2.2.2.1 d' w hw),
      fun m d' P w hP hw k' p hp => ?_⟩
    -- Pointwise at p ∈ W_of U_a: let q1 := ![p.1.1, p.1.2] ∈ U_a, qb1 := χ a b q1 ∈ U_b, qc1 := χ a c q1 ∈ U_c!
    -- Shrink tiny ball V_a1 ∋ q1 with tiny tube T_a1 mapped by Φ a c into h3Tube U_c rZ_c rTh_c AND by Φ a b into tiny tube T_b1 mapped by Φ b c into h3Tube U_c rZ_c rTh_c!
    let q1 : H3ModQ := ![p.1.1, p.1.2]
    have hq1Ua : q1 ∈ U_a := hp.1
    let qb1 : H3ModQ := χ a b q1
    let qc1 : H3ModQ := χ a c q1
    have hqb1Ub : qb1 ∈ U_b := hMap_ab_u hq1Ua
    have hqc1Uc : qc1 ∈ U_c := hM_ac_u hq1Ua
    have hTc := h4c1_h3Tube_open_conic hOUc hrZc_pos hrThc_pos
    -- Tube T_b1 around qb1 mapped by Φ b c into h3Tube U_c rZ_c rTh_c:
    let pt_b1 : F1PhasePt := (![0, qb1 0, qb1 1], ![1, 0, 0])
    have hΦbc_pt : Φ b c pt_b1 ∈ h3Tube U_c rZ_c rTh_c := by
      rw [show Φ b c pt_b1 = _ from (hLam_bc qb1 (hUb_bc hqb1Ub)).2]
      have hEq_c : χ b c qb1 = qc1 := hχ_comp q1 (hBa3_3 q1 (hBa4_sub (hUa_Ba4 hq1Ua)))
      refine ⟨(hLam_bc qb1 (hUb_bc hqb1Ub)).1, ?_, by simp [hrZc_pos], by simp [hrThc_pos], by simp [hrThc_pos]⟩
      have : h3BaseQ (![0, χ b c qb1 0, χ b c qb1 1], ![lam_l b c qb0 hqb0_bc qb1, 0, 0]) = qc1 := by rw [← hEq_c]; ext n; fin_cases n <;> rfl
      rw [this]; exact hqc1Uc
    have hΦbc_ca : ContinuousAt (Φ b c) pt_b1 := hΦC_bc.continuousAt
      (Filter.mem_of_superset ((h4c1_h3Tube_open_conic hOUb hrZt_bc hrTht_bc).1.mem_nhds
        ⟨one_ne_zero, by have : h3BaseQ pt_b1 = qb1 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hqb1Ub,
         by simp [pt_b1, hrZt_bc], by simp [pt_b1, hrTht_bc], by simp [pt_b1, hrTht_bc]⟩)
        (fun z hz => ⟨hz.1, hUb_bc hz.2.1, hz.2.2⟩))
    obtain ⟨δ_b, hδb_pos, hδb⟩ := Metric.eventually_nhds_iff.mp (hΦbc_ca.preimage_mem_nhds (hTc.1.mem_nhds hΦbc_pt))
    obtain ⟨ε_b1, hεb1_pos, hεb1⟩ := Metric.isOpen_iff.mp hOUb qb1 hqb1Ub
    let ε_b := min ε_b1 (δ_b / 2); let rZ_b := min (min (rZs_l a b q0 hq0_ab) (rZt_l b c qb0 hqb0_bc)) (δ_b / 2)
    let rTh_b := min (min (rThs_l a b q0 hq0_ab) (rTht_l b c qb0 hqb0_bc)) (δ_b / 2)
    have hεb_pos : 0 < ε_b := lt_min hεb1_pos (half_pos hδb_pos)
    have hrZb_pos : 0 < rZ_b := lt_min (lt_min hrZs_ab hrZt_bc) (half_pos hδb_pos)
    have hrThb_pos : 0 < rTh_b := lt_min (lt_min hrThs_ab hrTht_bc) (half_pos hδb_pos)
    let V_b1 := Metric.ball qb1 ε_b
    have hVb1_Ub : V_b1 ⊆ U_b := (Metric.ball_subset_ball (min_le_left _ _)).trans hεb1
    have hTb1 := h4c1_h3Tube_open_conic (V := V_b1) (Metric.isOpen_ball (x := qb1) (ε := ε_b)) hrZb_pos hrThb_pos
    have hMap_bc_1 : Set.MapsTo (Φ b c) (h3Tube V_b1 rZ_b rTh_b) (h3Tube U_c rZ_c rTh_c) := by
      intro z hz; have hp0 := hz.1
      have hzBig : z ∈ h3Tube (Vt_l b c qb0 hqb0_bc) (rZt_l b c qb0 hqb0_bc) (rTht_l b c qb0 hqb0_bc) :=
        ⟨hz.1, hUb_bc (hVb1_Ub hz.2.1), lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans (min_le_right _ _)),
         lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans (min_le_right _ _)), lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
      let zn : F1PhasePt := (z.1, (z.2 0)⁻¹ • z.2)
      have hdist : dist zn pt_b1 < δ_b := by
        rw [Prod.dist_eq]; refine max_lt ?_ ?_
        · rw [dist_pi_lt_iff hδb_pos]; intro n; fin_cases n
          · simpa [zn, pt_b1, dist_zero_right] using lt_of_lt_of_le hz.2.2.1 ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ z) qb1 0).trans_lt (Metric.mem_ball.mp hz.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ z) qb1 1).trans_lt (Metric.mem_ball.mp hz.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
        · rw [dist_pi_lt_iff hδb_pos]; intro n; fin_cases n
          · simp [zn, pt_b1, inv_mul_cancel₀ hp0, hδb_pos]
          · have h1' : ‖(z.2 0)⁻¹ * z.2 1‖ < rTh_b := by rw [mul_comm, ← div_eq_mul_inv]; exact hz.2.2.2.1
            simpa [zn, pt_b1, dist_zero_right] using h1'.trans_le ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
          · have h2' : ‖(z.2 0)⁻¹ * z.2 2‖ < rTh_b := by rw [mul_comm, ← div_eq_mul_inv]; exact hz.2.2.2.2
            simpa [zn, pt_b1, dist_zero_right] using h2'.trans_le ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
      have hMem := hδb hdist
      dsimp only [zn] at hMem; rw [show Φ b c (z.1, (z.2 0)⁻¹ • z.2) = _ from hΦH_bc z hzBig (z.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
      have hC := hTc.2.1 _ hMem (z.2 0) hp0
      simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC
    -- Tube T_a1 around q1 mapped by Φ a b into h3Tube V_b1 rZ_b rTh_b!
    let pt_a1 : F1PhasePt := (![0, q1 0, q1 1], ![1, 0, 0])
    have hΦab_pt : Φ a b pt_a1 ∈ h3Tube V_b1 rZ_b rTh_b := by
      rw [show Φ a b pt_a1 = _ from (hLam_ab q1 (hUa_ab hq1Ua)).2]
      refine ⟨(hLam_ab q1 (hUa_ab hq1Ua)).1, ?_, by simp [hrZb_pos], by simp [hrThb_pos], by simp [hrThb_pos]⟩
      have : h3BaseQ (![0, χ a b q1 0, χ a b q1 1], ![lam_l a b q0 hq0_ab q1, 0, 0]) = qb1 := by ext n; fin_cases n <;> rfl
      rw [this]; exact Metric.mem_ball_self hεb_pos
    have hΦab_ca : ContinuousAt (Φ a b) pt_a1 := hΦC_ab.continuousAt
      (Filter.mem_of_superset ((h4c1_h3Tube_open_conic hOUa hrZu_pos hrThu_pos).1.mem_nhds
        ⟨one_ne_zero, by have : h3BaseQ pt_a1 = q1 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq1Ua,
         by simp [pt_a1, hrZu_pos], by simp [pt_a1, hrThu_pos], by simp [pt_a1, hrThu_pos]⟩)
        (fun z hz => ⟨hz.1, hUa_ab hz.2.1,
          lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans (min_le_left _ _)),
          lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans (min_le_left _ _)),
          lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans (min_le_left _ _))⟩))
    obtain ⟨δ_a, hδa_pos, hδa⟩ := Metric.eventually_nhds_iff.mp (hΦab_ca.preimage_mem_nhds (hTb1.1.mem_nhds hΦab_pt))
    obtain ⟨ε_a1, hεa1_pos, hεa1⟩ := Metric.isOpen_iff.mp hOUa q1 hq1Ua
    let ε_a := min ε_a1 (δ_a / 2); let rZ_a := min rZ_u (δ_a / 2); let rTh_a := min rTh_u (δ_a / 2)
    have hεa_pos : 0 < ε_a := lt_min hεa1_pos (half_pos hδa_pos)
    have hrZa_pos : 0 < rZ_a := lt_min hrZu_pos (half_pos hδa_pos)
    have hrTha_pos : 0 < rTh_a := lt_min hrThu_pos (half_pos hδa_pos)
    let V_a1 := Metric.ball q1 ε_a
    have hVa1_Ua : V_a1 ⊆ U_a := (Metric.ball_subset_ball (min_le_left _ _)).trans hεa1
    have hTa1 := h4c1_h3Tube_open_conic (V := V_a1) (Metric.isOpen_ball (x := q1) (ε := ε_a)) hrZa_pos hrTha_pos
    have hTa1_Tu : h3Tube V_a1 rZ_a rTh_a ⊆ h3Tube U_a rZ_u rTh_u := fun z hz =>
      ⟨hz.1, hVa1_Ua hz.2.1, lt_of_lt_of_le hz.2.2.1 (min_le_left _ _),
       lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩
    have hMap_ab_1 : Set.MapsTo (Φ a b) (h3Tube V_a1 rZ_a rTh_a) (h3Tube V_b1 rZ_b rTh_b) := by
      intro z hz; have hp0 := hz.1
      have hzBig : z ∈ h3Tube (Vt_l a b q0 hq0_ab) (rZt_l a b q0 hq0_ab) (rTht_l a b q0 hq0_ab) :=
        ⟨hz.1, hUa_ab (hVa1_Ua hz.2.1), lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
         lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
         lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
      let zn : F1PhasePt := (z.1, (z.2 0)⁻¹ • z.2)
      have hdist : dist zn pt_a1 < δ_a := by
        rw [Prod.dist_eq]; refine max_lt ?_ ?_
        · rw [dist_pi_lt_iff hδa_pos]; intro n; fin_cases n
          · simpa [zn, pt_a1, dist_zero_right] using lt_of_lt_of_le hz.2.2.1 ((min_le_right _ _).trans (half_lt_self hδa_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ z) q1 0).trans_lt (Metric.mem_ball.mp hz.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδa_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ z) q1 1).trans_lt (Metric.mem_ball.mp hz.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδa_pos).le)
        · rw [dist_pi_lt_iff hδa_pos]; intro n; fin_cases n
          · simp [zn, pt_a1, inv_mul_cancel₀ hp0, hδa_pos]
          · have h1' : ‖(z.2 0)⁻¹ * z.2 1‖ < rTh_a := by rw [mul_comm, ← div_eq_mul_inv]; exact hz.2.2.2.1
            simpa [zn, pt_a1, dist_zero_right] using h1'.trans_le ((min_le_right _ _).trans (half_lt_self hδa_pos).le)
          · have h2' : ‖(z.2 0)⁻¹ * z.2 2‖ < rTh_a := by rw [mul_comm, ← div_eq_mul_inv]; exact hz.2.2.2.2
            simpa [zn, pt_a1, dist_zero_right] using h2'.trans_le ((min_le_right _ _).trans (half_lt_self hδa_pos).le)
      have hMem := hδa hdist
      dsimp only [zn] at hMem; rw [show Φ a b (z.1, (z.2 0)⁻¹ • z.2) = _ from hΦH_ab z hzBig (z.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
      have hC := hTb1.2.1 _ hMem (z.2 0) hp0
      simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC
    -- Check Φ a c = Φ b c ∘ Φ a b on h3Tube V_a1 rZ_a rTh_a!
    have hMap_ac_1 : Set.MapsTo (Φ a c) (h3Tube V_a1 rZ_a rTh_a) (h3Tube U_c rZ_c rTh_c) := by
      intro z hz
      have hO3z := hTu_O3 (hTa1_Tu hz)
      rw [hO3Op_eq] at hO3z
      have h1 : f1ContactSymplect (O.phiY a c) (O.cY a c) (φ_st a z) =
          f1ContactSymplect (O.phiY b c) (O.cY b c) (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a z)) := by
        have hcnz_ab : O.cY a b (f1PhaseToContact (φ_st a z)) ≠ 0 := by
          intro h0; have hc := hCon.1.2.2 a b a _ hO3z.2.1 (hAt.2.2.2.2.1 a b hO3z.2.1)
          rw [h0, mul_zero, hCon.1.2.1 a _ ((hAt.2.1 a b).2 hO3z.2.1)] at hc; exact one_ne_zero hc.symm
        rw [h4c1_symplect_comp hO3z.1 hcnz_ab]
        dsimp only [f1ContactSymplect]
        rw [hAt.2.2.2.2.2.2.1 a b c _ hO3z.2.1 hO3z.2.2.1 |>.2,
          hCon.1.2.2 a b c _ hO3z.2.1 hO3z.2.2.1]
      have h2U : f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a z) ∈ O.UOp b := by
        rw [hUOp_eq]
        have hcnz_ab : O.cY a b (f1PhaseToContact (φ_st a z)) ≠ 0 := by
          intro h0; have hc := hCon.1.2.2 a b a _ hO3z.2.1 (hAt.2.2.2.2.1 a b hO3z.2.1)
          rw [h0, mul_zero, hCon.1.2.1 a _ ((hAt.2.1 a b).2 hO3z.2.1)] at hc; exact one_ne_zero hc.symm
        exact ⟨mul_ne_zero (inv_ne_zero hcnz_ab) hO3z.1,
          by rw [h4c1_phaseToContact_symplect _ _ hO3z.1 hcnz_ab]; exact (hAt.2.1 b c).2 hO3z.2.2.1⟩
      have hEqΦ : Φ a c z = Φ b c (Φ a b z) := by
        dsimp only [Φ]; rw [hStb.2.2.2.2.2.2.2.2.1 _ h2U, h1]
      rw [hEqΦ]; exact hMap_bc_1 (hMap_ab_1 hz)
    -- Show ψ_cmp P = f1ZProd m 0 (f1ZProd 0 m C_st (ψ a c P)) C_st_adj on h3Tube V_a1 rZ_a rTh_a!
    have hOOp_open : ∀ u v, IsOpen (O.OOp u v) := fun u v => by
      rw [hOOp_eq u v]; exact h4c1_phaseToContact_continuousOn.isOpen_inter_preimage
        (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) (hAt.2.1 u v).1
    let W_c : Set F1PhasePt := φInv_st c ⁻¹' h3Tube U_c rZ_c rTh_c ∩ O.UOp c
    let W_b : Set F1PhasePt := φInv_st b ⁻¹' h3Tube V_b1 rZ_b rTh_b ∩ O.OOp b c
    let W_a : Set F1PhasePt := φInv_st a ⁻¹' h3Tube V_a1 rZ_a rTh_a ∩ O.O3Op a b c
    have hUc_open : IsOpen (O.UOp c) := by
      rw [hUOp_eq]; exact h4c1_phaseToContact_continuousOn.isOpen_inter_preimage
        (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) (hAt.1 c)
    have hWc_open : IsOpen W_c := (hStc.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage hUc_open hTc.1) |> fun h => by rwa [Set.inter_comm] at h
    have hWc_conic : f1IsConic W_c := fun z hz lam hlam => by
      have hz2 := hz.2; rw [hUOp_eq] at hz2
      refine ⟨by show φInv_st c (z.1, lam • z.2) ∈ h3Tube U_c rZ_c rTh_c; rw [hStc.2.2.2.2.2.2.2.2.2.2.1 z hz.2 lam hlam]; exact hTc.2.1 _ hz.1 lam hlam,
              by show (z.1, lam • z.2) ∈ O.UOp c; rw [hUOp_eq]; exact ⟨mul_ne_zero hlam hz2.1, by rw [h4c1_phaseToContact_conic hlam]; exact hz2.2⟩⟩
    have hWb_open : IsOpen W_b :=
      ((hStb.2.2.2.2.2.1.continuousOn.mono fun z hz => by rw [hUOp_eq]; rw [hOOp_eq] at hz; exact ⟨hz.1, (hAt.2.1 b c).2 hz.2⟩).isOpen_inter_preimage
        (hOOp_open b c) hTb1.1) |> fun h => by rwa [Set.inter_comm] at h
    have hWb_conic : f1IsConic W_b := fun z hz lam hlam => by
      have hz2 := hz.2; rw [hOOp_eq] at hz2
      refine ⟨by show φInv_st b (z.1, lam • z.2) ∈ h3Tube V_b1 rZ_b rTh_b
                 rw [hStb.2.2.2.2.2.2.2.2.2.2.1 z (by rw [hUOp_eq]; exact ⟨hz2.1, (hAt.2.1 b c).2 hz2.2⟩) lam hlam]
                 exact hTb1.2.1 _ hz.1 lam hlam,
              by show (z.1, lam • z.2) ∈ O.OOp b c; rw [hOOp_eq]; exact ⟨mul_ne_zero hlam hz2.1, by rw [h4c1_phaseToContact_conic hlam]; exact hz2.2⟩⟩
    have hWa_open : IsOpen W_a :=
      ((hSta.2.2.2.2.2.1.continuousOn.mono hO3_Ua).isOpen_inter_preimage hO3_open hTa1.1) |> fun h => by rwa [Set.inter_comm] at h
    have hWa_conic : f1IsConic W_a := fun z hz lam hlam =>
      ⟨by show φInv_st a (z.1, lam • z.2) ∈ h3Tube V_a1 rZ_a rTh_a
          rw [hSta.2.2.2.2.2.2.2.2.2.2.1 z (hO3_Ua hz.2) lam hlam]; exact hTa1.2.1 _ hz.1 lam hlam,
       hO3_conic z hz.2 lam hlam⟩
    have hTb1_st : h3Tube V_b1 rZ_b rTh_b ⊆ h3Tube (V_st b) (rZ_st b) (rTh_st b) := fun z hz =>
      ⟨hz.1, hStb.2.2.2.1 (h3BaseQ z 0, h3BaseQ z 1) (hVt_bc_ov _ (hUb_bc (hVb1_Ub hz.2.1))).2.2.2.1 |> fun h => by
        have : (![h3BaseQ z 0, h3BaseQ z 1] : H3ModQ) = h3BaseQ z := by ext n; fin_cases n <;> rfl
        rwa [this] at h,
       lt_of_lt_of_le hz.2.2.1 (((min_le_left _ _).trans (min_le_left _ _)).trans hrZs_ab_st),
       lt_of_lt_of_le hz.2.2.2.1 (((min_le_left _ _).trans (min_le_left _ _)).trans hrThs_ab_st),
       lt_of_lt_of_le hz.2.2.2.2 (((min_le_left _ _).trans (min_le_left _ _)).trans hrThs_ab_st)⟩
    have hTc_st : h3Tube U_c rZ_c rTh_c ⊆ h3Tube (V_st c) (rZ_st c) (rTh_st c) := fun z hz =>
      ⟨hz.1, hStc.2.2.2.1 (h3BaseQ z 0, h3BaseQ z 1) (hVs_bc_ov _ (hUc_bc hz.2.1)).2.2.2.1 |> fun h => by
        have : (![h3BaseQ z 0, h3BaseQ z 1] : H3ModQ) = h3BaseQ z := by ext n; fin_cases n <;> rfl
        rwa [this] at h,
       lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans hrZs_bc_st),
       lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans hrThs_bc_st),
       lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans hrThs_bc_st)⟩
    have hMap_Wb_Wc : Set.MapsTo (f1ContactSymplect (O.phiY b c) (O.cY b c)) W_b W_c := fun z hz => by
      have hz2 := hz.2; rw [hOOp_eq] at hz2
      have hUb : z ∈ O.UOp b := by rw [hUOp_eq]; exact ⟨hz2.1, (hAt.2.1 b c).2 hz2.2⟩
      have hcnz_bc : O.cY b c (f1PhaseToContact z) ≠ 0 := by
        intro h0; have hc := hCon.1.2.2 b c b _ hz2.2 (hAt.2.2.2.2.1 b c hz2.2)
        rw [h0, mul_zero, hCon.1.2.1 b _ ((hAt.2.1 b c).2 hz2.2)] at hc; exact one_ne_zero hc.symm
      have hUc_mem : f1ContactSymplect (O.phiY b c) (O.cY b c) z ∈ O.UOp c := by
        rw [hUOp_eq]
        exact ⟨mul_ne_zero (inv_ne_zero hcnz_bc) hz2.1,
          by rw [h4c1_phaseToContact_symplect _ _ hz2.1 hcnz_bc]; exact (hAt.2.1 c b).2 (hAt.2.2.2.2.1 b c hz2.2)⟩
      exact ⟨by show φInv_st c (f1ContactSymplect (O.phiY b c) (O.cY b c) z) ∈ h3Tube U_c rZ_c rTh_c; rw [← hStb.2.2.2.2.2.2.2.2.1 z hUb]; exact hMap_bc_1 hz.1, hUc_mem⟩
    have hMap_Wa_Wb : Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) W_a W_b := fun z hz => by
      have hO3z := hz.2; rw [hO3Op_eq] at hO3z
      have hcnz_ab : O.cY a b (f1PhaseToContact z) ≠ 0 := by
        intro h0; have hc := hCon.1.2.2 a b a _ hO3z.2.1 (hAt.2.2.2.2.1 a b hO3z.2.1)
        rw [h0, mul_zero, hCon.1.2.1 a _ ((hAt.2.1 a b).2 hO3z.2.1)] at hc; exact one_ne_zero hc.symm
      have hObc_mem : f1ContactSymplect (O.phiY a b) (O.cY a b) z ∈ O.OOp b c := by
        rw [hOOp_eq]; exact ⟨mul_ne_zero (inv_ne_zero hcnz_ab) hO3z.1,
          by rw [h4c1_phaseToContact_symplect _ _ hO3z.1 hcnz_ab]; exact hO3z.2.2.1⟩
      exact ⟨by show φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) z) ∈ h3Tube V_b1 rZ_b rTh_b; rw [← hSta.2.2.2.2.2.2.2.2.1 z (hO3_Ua hz.2)]; exact hMap_ab_1 hz.1, hObc_mem⟩
    have hMap_Wa_Wc : Set.MapsTo (f1ContactSymplect (O.phiY a c) (O.cY a c)) W_a W_c := fun z hz => by
      have hO3z := hz.2; rw [hO3Op_eq] at hO3z
      have hcnz_ac : O.cY a c (f1PhaseToContact z) ≠ 0 := by
        intro h0; have hc := hCon.1.2.2 a c a _ hO3z.2.2.2 (hAt.2.2.2.2.1 a c hO3z.2.2.2)
        rw [h0, mul_zero, hCon.1.2.1 a _ ((hAt.2.1 a c).2 hO3z.2.2.2)] at hc; exact one_ne_zero hc.symm
      have hUc_mem : f1ContactSymplect (O.phiY a c) (O.cY a c) z ∈ O.UOp c := by
        rw [hUOp_eq]; exact ⟨mul_ne_zero (inv_ne_zero hcnz_ac) hO3z.1,
          by rw [h4c1_phaseToContact_symplect _ _ hO3z.1 hcnz_ac]; exact (hAt.2.1 c a).2 (hAt.2.2.2.2.1 a c hO3z.2.2.2)⟩
      exact ⟨by show φInv_st c (f1ContactSymplect (O.phiY a c) (O.cY a c) z) ∈ h3Tube U_c rZ_c rTh_c; rw [← hSta.2.2.2.2.2.2.2.2.1 z (hO3_Ua hz.2)]; exact hMap_ac_1 hz.1, hUc_mem⟩
    have hMap_Tb_Wb : Set.MapsTo (φ_st b) (h3Tube V_b1 rZ_b rTh_b) W_b := fun z hz =>
      ⟨by show φInv_st b (φ_st b z) ∈ h3Tube V_b1 rZ_b rTh_b; rw [(hStb.2.2.2.2.2.2.2.1 z (hTb1_st hz)).2]; exact hz,
       hφb_Obc ⟨hz.1, hUb_bc (hVb1_Ub hz.2.1), lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans (min_le_right _ _)),
         lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans (min_le_right _ _)), lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans (min_le_right _ _))⟩⟩
    have hMap_Ta_Wa : Set.MapsTo (φ_st a) (h3Tube V_a1 rZ_a rTh_a) W_a := fun z hz =>
      ⟨by show φInv_st a (φ_st a z) ∈ h3Tube V_a1 rZ_a rTh_a; rw [(hSta.2.2.2.2.2.2.2.1 z (hTu_st (hTa1_Tu hz))).2]; exact hz,
       hTu_O3 (hTa1_Tu hz)⟩
    have hQ1 : f1ZIsAnalytic m W_c (straightInv c P) :=
      (hStc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h3Tube U_c rZ_c rTh_c) W_c hTc.1 hTc.2.1 hTc_st hWc_open hWc_conic (fun _ h => h.2) (fun _ h => h.1)).2.2.2.2.1 m P hP |>.1
    have hQ2 : f1ZIsAnalytic m W_b (O.phiOp b c (straightInv c P)) :=
      (hPhi_sheaf b c W_c W_b hWc_open hWc_conic (fun _ h => h.2) hWb_open hWb_conic (fun _ h => h.2) hMap_Wb_Wc).2.2.2.2.1 m _ hQ1 |>.1
    have hCancel_b : f1ZEqOn W_b (straightInv b (ψ b c P)) (O.phiOp b c (straightInv c P)) :=
      hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_b (h3Tube V_b1 rZ_b rTh_b) W_b hWb_open hWb_conic
        (fun z hz => by have hz2 := hz.2; rw [hUOp_eq]; rw [hOOp_eq] at hz2; exact ⟨hz2.1, (hAt.2.1 b c).2 hz2.2⟩)
        hTb1.1 hTb1.2.1 hTb1_st hWb_open hWb_conic Subset.rfl hMap_Tb_Wb (fun _ h => h.1) m _ hQ2
    have hConj_Wa : f1ZEqOn W_a (O.phiOp a b (straightInv b (ψ b c P)))
        (f1ZProd m 0 (f1ZProd 0 m (O.COp a b c) (O.phiOp a c (straightInv c P))) (f1ZAdjoint 0 (O.COp a b c))) := fun d'' z hz =>
      ((hPhi_sheaf a b W_b W_a hWb_open hWb_conic (fun w hw => by have hw2 := hw.2; rw [hUOp_eq]; rw [hOOp_eq] at hw2; exact ⟨hw2.1, (hAt.2.1 b c).2 hw2.2⟩)
        hWa_open hWa_conic (fun w hw => by have h := hw.2; rw [hO3Op_eq] at h; rw [hOOp_eq]; exact ⟨h.1, h.2.1⟩) hMap_Wa_Wb).1 _ _ hCancel_b d'' z hz).trans
        (hCOp_conj a b c W_c W_a hWc_open hWc_conic (fun _ h => h.2) hWa_open hWa_conic (fun _ h => h.2) hMap_Wa_Wc m _ hQ1 d'' z hz)
    have hL_st_a1 := hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_a (h3Tube V_a1 rZ_a rTh_a) hWa_open hWa_conic
      (fun _ h => hO3_Ua h.2) hTa1.1 hTa1.2.1 (hTa1_Tu.trans hTu_st) hMap_Ta_Wa
    have hPhi_ac_Wa : f1ZIsAnalytic m W_a (O.phiOp a c (straightInv c P)) :=
      (hPhi_sheaf a c W_c W_a hWc_open hWc_conic (fun _ h => h.2) hWa_open hWa_conic
        (fun w hw => by have h := hw.2; rw [hO3Op_eq] at h; rw [hOOp_eq]; exact ⟨h.1, h.2.2.2⟩) hMap_Wa_Wc).2.2.2.2.1 m _ hQ1 |>.1
    have hCOp_Wa := h4c1_f1ZIsAnalytic_mono hWa_open hWa_conic (fun _ h => h.2) hCOp.1
    have hCOpAdj_Wa := h4c1_f1ZAdjoint_analytic hF1 hCOp_Wa
    have hEq_Ta1 : f1ZEqOn (h3Tube V_a1 rZ_a rTh_a) (ψ_cmp P)
        (f1ZProd m 0 (f1ZProd 0 m C_st (ψ a c P)) C_st_adj) := fun d'' z hz =>
      ((hL_st_a1.1 _ _ hConj_Wa d'' z hz).trans
        (hL_st_a1.2.2.2.2.2.1 m 0 _ _ (by simpa only [zero_add] using h4c1_f1ZProd_analytic hF1 hCOp_Wa hPhi_ac_Wa) hCOpAdj_Wa d'' z hz)).trans
        (h4c1_f1ZProd_congr hTa1.1 (hL_st_a1.2.2.2.2.2.1 0 m _ _ hCOp_Wa hPhi_ac_Wa) (fun _ _ _ => rfl) d'' z hz)
    -- Now evaluate F1 (h4GermStdModAct P w) = h4GermStdModAct (ψ_cmp P) (F1 w) at p ∈ W_of V_a1!
    have hLaws_a1 := h4c1c1.1 _ _ _ _ Metric.isOpen_ball hrZa_pos hrTha_pos
      (hWof_open V_a1 Metric.isOpen_ball) (hWof_conic V_a1) (fun z hz => ⟨hz.2, hz.1⟩)
    have hCst1 := h4c1_f1ZIsAnalytic_mono hTa1.1 hTa1.2.1 hTa1_Tu hCst_ana
    have hCstAdj1 := h4c1_f1ZIsAnalytic_mono hTa1.1 hTa1.2.1 hTa1_Tu hCst_adj_ana
    have hψac1 : f1ZIsAnalytic m (h3Tube V_a1 rZ_a rTh_a) (ψ a c P) := (hL_st_a1.2.2.2.2.1 m _ hPhi_ac_Wa).1
    have hψcmp1 : f1ZIsAnalytic m (h3Tube V_a1 rZ_a rTh_a) (ψ_cmp P) :=
      (hL_st_a1.2.2.2.2.1 m _ ((hPhi_sheaf a b W_b W_a hWb_open hWb_conic
        (fun z hz => by have hz2 := hz.2; rw [hUOp_eq]; rw [hOOp_eq] at hz2; exact ⟨hz2.1, (hAt.2.1 b c).2 hz2.2⟩)
        hWa_open hWa_conic (fun z hz => by have h := hz.2; rw [hO3Op_eq] at h; rw [hOOp_eq]; exact ⟨h.1, h.2.1⟩) hMap_Wa_Wb).2.2.2.2.1 m _
        ((hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h3Tube V_b1 rZ_b rTh_b) W_b hTb1.1 hTb1.2.1 hTb1_st
          hWb_open hWb_conic (fun z hz => by have hz2 := hz.2; rw [hUOp_eq]; rw [hOOp_eq] at hz2; exact ⟨hz2.1, (hAt.2.1 b c).2 hz2.2⟩) (fun _ h => h.1)).2.2.2.2.1 m _
          ((hStb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_b (h3Tube V_b1 rZ_b rTh_b) hWb_open hWb_conic
            (fun z hz => by have hz2 := hz.2; rw [hUOp_eq]; rw [hOOp_eq] at hz2; exact ⟨hz2.1, (hAt.2.1 b c).2 hz2.2⟩)
            hTb1.1 hTb1.2.1 hTb1_st hMap_Tb_Wb).2.2.2.2.1 m _ hQ2).1).1).1).1
    have hTac_w1 : opModIsAnalytic d' (W_of V_a1) (τ_l a c q0 hq0_ac w) :=
      h4c1_opModIsAnalytic_mono (hWof_open V_a1 Metric.isOpen_ball) (hWof_conic V_a1) (show W_of V_a1 ⊆ W_of U_a from fun z hz => ⟨hVa1_Ua hz.1, hz.2⟩) (hS_ac.2.2.2.1 d' w hw)
    have hpVa1 : p ∈ W_of V_a1 := ⟨Metric.mem_ball_self hεa_pos, hp.2⟩
    have hPw_ana := (h4c1c1.1 _ _ _ _ hOUc hrZc_pos hrThc_pos (hWof_open U_c hOUc) (hWof_conic U_c) (fun z hz => ⟨hz.2, hz.1⟩)).2.1 m d' P w hP hw
    have hstep1 := hLaws_a1.1 0 (m + d') C_st C_st _ _ hCst1 hCst1
      (h4c1_opModIsAnalytic_mono (hWof_open V_a1 Metric.isOpen_ball) (hWof_conic V_a1) (show W_of V_a1 ⊆ W_of U_a from fun z hz => ⟨hVa1_Ua hz.1, hz.2⟩) (hS_ac.2.2.2.1 (m + d') _ hPw_ana))
      (hLaws_a1.2.1 m d' (ψ a c P) _ hψac1 hTac_w1) (fun _ _ _ => rfl)
      (fun k'' z hz => hS_ac.2.2.2.2 m d' P w hP hw k'' z ⟨hVa1_Ua hz.1, hz.2⟩) k' p hpVa1
    have hstep2 : h4GermStdModAct C_st (h4GermStdModAct (ψ a c P) (τ_l a c q0 hq0_ac w)) k' p.1 p.2 =
        h4GermStdModAct (f1ZProd m 0 (f1ZProd 0 m C_st (ψ a c P)) C_st_adj) (F1 w) k' p.1 p.2 := by
      have hA1 := (hLaws_a1.2.2.2.1 0 m d' C_st (ψ a c P) (τ_l a c q0 hq0_ac w) hCst1 hψac1 hTac_w1 k' p hpVa1).symm
      have hC_ψ : f1ZIsAnalytic m (h3Tube V_a1 rZ_a rTh_a) (f1ZProd 0 m C_st (ψ a c P)) := by
        simpa only [zero_add] using h4c1_f1ZProd_analytic hF1 hCst1 hψac1
      have hA2 := hLaws_a1.2.2.2.1 m 0 (0 + d') (f1ZProd 0 m C_st (ψ a c P)) C_st_adj (F1 w) hC_ψ hCstAdj1 (hLaws_a1.2.1 0 d' C_st _ hCst1 hTac_w1) k' p hpVa1
      have hA3 := hLaws_a1.1 m d' _ _ _ _ hC_ψ hC_ψ
        (by simpa only [zero_add] using hLaws_a1.2.1 0 (0 + d') C_st_adj (F1 w) hCstAdj1 (hLaws_a1.2.1 0 d' C_st _ hCst1 hTac_w1))
        hTac_w1 (fun _ _ _ => rfl)
        (fun k'' z hz => ((hLaws_a1.2.2.2.1 0 0 d' C_st_adj C_st _ hCstAdj1 hCst1 hTac_w1 k'' z hz).symm.trans
          (hLaws_a1.1 0 d' _ _ _ _ (by simpa only [zero_add] using h4c1_f1ZProd_analytic hF1 hCstAdj1 hCst1)
            (h4c1_f1ZOne_analytic hTa1.1 hTa1.2.1) hTac_w1 hTac_w1 (fun d'' q hq => hCst_u1 d'' q (hTa1_Tu hq)) (fun _ _ _ => rfl) k'' z hz)).trans
          (hLaws_a1.2.2.1 d' _ hTac_w1 k'' z hz)) k' p hpVa1
      exact (hA1.trans hA3.symm).trans hA2.symm
    have hstep3 := hLaws_a1.1 m (0 + d') (f1ZProd m 0 (f1ZProd 0 m C_st (ψ a c P)) C_st_adj) (ψ_cmp P) (F1 w) (F1 w)
      (by simpa only [add_zero] using h4c1_f1ZProd_analytic hF1 (by simpa only [zero_add] using h4c1_f1ZProd_analytic hF1 hCst1 hψac1) hCstAdj1)
      hψcmp1 (hLaws_a1.2.1 0 d' C_st _ hCst1 hTac_w1) (hLaws_a1.2.1 0 d' C_st _ hCst1 hTac_w1)
      (fun d'' z hz => (hEq_Ta1 d'' z hz).symm) (fun _ _ _ => rfl) k' p hpVa1
    exact (hstep1.trans hstep2).trans hstep3
  -- Check F2 is ψ_cmp-semilinear on (h3Tube U_c rZ_c rTh_c, W_of U_c, W_of U_a)!
  have hF2_semi : h4IsOpModSemiOn (h3Tube U_c rZ_c rTh_c) (W_of U_c) (W_of U_a) h4GermStdModAct h4GermStdModAct ψ_cmp F2 := by
    refine ⟨fun d' m1 m2 hm1 hm2 heq => hS_ab.1 d' _ _ (hS_bc.2.2.2.1 d' m1 hm1) (hS_bc.2.2.2.1 d' m2 hm2) (hS_bc.1 d' m1 m2 hm1 hm2 heq),
      fun d' m1 m2 hm1 hm2 k' p hp =>
        (hS_ab.1 d' _ _ (hS_bc.2.2.2.1 d' _ (h4c1_opModIsAnalytic_add hm1 hm2))
          (h4c1_opModIsAnalytic_add (hS_bc.2.2.2.1 d' m1 hm1) (hS_bc.2.2.2.1 d' m2 hm2))
          (hS_bc.2.1 d' m1 m2 hm1 hm2) k' p hp).trans
        (hS_ab.2.1 d' _ _ (hS_bc.2.2.2.1 d' m1 hm1) (hS_bc.2.2.2.1 d' m2 hm2) k' p hp),
      fun d' c' w hw k' p hp =>
        (hS_ab.1 d' _ _ (hS_bc.2.2.2.1 d' _ (h4c1_opModIsAnalytic_smul hw))
          (h4c1_opModIsAnalytic_smul (hS_bc.2.2.2.1 d' w hw)) (hS_bc.2.2.1 d' c' w hw) k' p hp).trans
        (hS_ab.2.2.1 d' c' _ (hS_bc.2.2.2.1 d' w hw) k' p hp),
      fun d' w hw => hS_ab.2.2.2.1 d' _ (hS_bc.2.2.2.1 d' w hw),
      fun m d' P w hP hw k' p hp => ?_⟩
    -- Pointwise at p ∈ W_of U_a: shrink tiny V_b1 ∋ χ a b q1 mapped by Φ b c into h3Tube U_c rZ_c rTh_c, and V_a1 ∋ q1 mapped by χ a b into V_b1!
    let q1 : H3ModQ := ![p.1.1, p.1.2]
    have hq1Ua : q1 ∈ U_a := hp.1
    let qb1 : H3ModQ := χ a b q1
    let qc1 : H3ModQ := χ a c q1
    have hqb1Ub : qb1 ∈ U_b := hMap_ab_u hq1Ua
    have hqc1Uc : qc1 ∈ U_c := hM_ac_u hq1Ua
    have hTc := h4c1_h3Tube_open_conic hOUc hrZc_pos hrThc_pos
    let pt_b1 : F1PhasePt := (![0, qb1 0, qb1 1], ![1, 0, 0])
    have hΦbc_pt : Φ b c pt_b1 ∈ h3Tube U_c rZ_c rTh_c := by
      rw [show Φ b c pt_b1 = _ from (hLam_bc qb1 (hUb_bc hqb1Ub)).2]
      have hEq_c : χ b c qb1 = qc1 := hχ_comp q1 (hBa3_3 q1 (hBa4_sub (hUa_Ba4 hq1Ua)))
      refine ⟨(hLam_bc qb1 (hUb_bc hqb1Ub)).1, ?_, by simp [hrZc_pos], by simp [hrThc_pos], by simp [hrThc_pos]⟩
      have : h3BaseQ (![0, χ b c qb1 0, χ b c qb1 1], ![lam_l b c qb0 hqb0_bc qb1, 0, 0]) = qc1 := by rw [← hEq_c]; ext n; fin_cases n <;> rfl
      rw [this]; exact hqc1Uc
    have hΦbc_ca : ContinuousAt (Φ b c) pt_b1 := hΦC_bc.continuousAt
      (Filter.mem_of_superset ((h4c1_h3Tube_open_conic hOUb hrZt_bc hrTht_bc).1.mem_nhds
        ⟨one_ne_zero, by have : h3BaseQ pt_b1 = qb1 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hqb1Ub,
         by simp [pt_b1, hrZt_bc], by simp [pt_b1, hrTht_bc], by simp [pt_b1, hrTht_bc]⟩)
        (fun z hz => ⟨hz.1, hUb_bc hz.2.1, hz.2.2⟩))
    obtain ⟨δ_b, hδb_pos, hδb⟩ := Metric.eventually_nhds_iff.mp (hΦbc_ca.preimage_mem_nhds (hTc.1.mem_nhds hΦbc_pt))
    obtain ⟨ε_b1, hεb1_pos, hεb1⟩ := Metric.isOpen_iff.mp hOUb qb1 hqb1Ub
    let ε_b := min ε_b1 (δ_b / 2); let rZ_b := min (min (rZs_l a b q0 hq0_ab) (rZt_l b c qb0 hqb0_bc)) (δ_b / 2)
    let rTh_b := min (min (rThs_l a b q0 hq0_ab) (rTht_l b c qb0 hqb0_bc)) (δ_b / 2)
    let V_b1 := Metric.ball qb1 ε_b
    have hVb1_Ub : V_b1 ⊆ U_b := (Metric.ball_subset_ball (min_le_left _ _)).trans hεb1
    have hrZb_pos : 0 < rZ_b := lt_min (lt_min hrZs_ab hrZt_bc) (half_pos hδb_pos)
    have hrThb_pos : 0 < rTh_b := lt_min (lt_min hrThs_ab hrTht_bc) (half_pos hδb_pos)
    have hTb1 := h4c1_h3Tube_open_conic (V := V_b1) (Metric.isOpen_ball (x := qb1) (ε := ε_b)) hrZb_pos hrThb_pos
    have hMap_bc_1 : Set.MapsTo (Φ b c) (h3Tube V_b1 rZ_b rTh_b) (h3Tube U_c rZ_c rTh_c) := by
      intro z hz; have hp0 := hz.1
      have hzBig : z ∈ h3Tube (Vt_l b c qb0 hqb0_bc) (rZt_l b c qb0 hqb0_bc) (rTht_l b c qb0 hqb0_bc) :=
        ⟨hz.1, hUb_bc (hVb1_Ub hz.2.1), lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans (min_le_right _ _)),
         lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans (min_le_right _ _)), lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
      let zn : F1PhasePt := (z.1, (z.2 0)⁻¹ • z.2)
      have hdist : dist zn pt_b1 < δ_b := by
        rw [Prod.dist_eq]; refine max_lt ?_ ?_
        · rw [dist_pi_lt_iff hδb_pos]; intro n; fin_cases n
          · simpa [zn, pt_b1, dist_zero_right] using lt_of_lt_of_le hz.2.2.1 ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ z) qb1 0).trans_lt (Metric.mem_ball.mp hz.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ z) qb1 1).trans_lt (Metric.mem_ball.mp hz.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
        · rw [dist_pi_lt_iff hδb_pos]; intro n; fin_cases n
          · simp [zn, pt_b1, inv_mul_cancel₀ hp0, hδb_pos]
          · have h1' : ‖(z.2 0)⁻¹ * z.2 1‖ < rTh_b := by rw [mul_comm, ← div_eq_mul_inv]; exact hz.2.2.2.1
            simpa [zn, pt_b1, dist_zero_right] using h1'.trans_le ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
          · have h2' : ‖(z.2 0)⁻¹ * z.2 2‖ < rTh_b := by rw [mul_comm, ← div_eq_mul_inv]; exact hz.2.2.2.2
            simpa [zn, pt_b1, dist_zero_right] using h2'.trans_le ((min_le_right _ _).trans (half_lt_self hδb_pos).le)
      have hMem := hδb hdist
      dsimp only [zn] at hMem; rw [show Φ b c (z.1, (z.2 0)⁻¹ • z.2) = _ from hΦH_bc z hzBig (z.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
      have hC := hTc.2.1 _ hMem (z.2 0) hp0
      simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC
    have hψbc_P : f1ZIsAnalytic m (h3Tube V_b1 rZ_b rTh_b) (ψ b c P) :=
      (hψSh_bc (h3Tube U_c rZ_c rTh_c) (h3Tube V_b1 rZ_b rTh_b)
        hTc.1 hTc.2.1 (fun z hz => ⟨hz.1, hUc_bc hz.2.1, lt_of_lt_of_le hz.2.2.1 (min_le_left _ _),
          lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩)
        hTb1.1 hTb1.2.1 (fun z hz => ⟨hz.1, hUb_bc (hVb1_Ub hz.2.1), lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans (min_le_right _ _)),
          lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans (min_le_right _ _)), lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans (min_le_right _ _))⟩)
        hMap_bc_1).2.2.2.2.1 m P hP |>.1
    obtain ⟨B1_sub, V_a1, _, _, _, hB1_sub, hOVa1, _, hq1Va1, hVa1_sub, hMab1, _⟩ :=
      hMatched_balls a b q0 hq0_ab V_b1 U_a q1 Metric.isOpen_ball (hVb1_Ub.trans hUb_ab) hOUa hUa_ab hq1Ua (Metric.mem_ball_self (lt_min hεb1_pos (half_pos hδb_pos)))
    have hS_ab1 := hSemi_fwd a b q0 hq0_ab V_b1 V_a1 rZ_b rTh_b Metric.isOpen_ball (hVb1_Ub.trans hUb_ab)
      hOVa1 (hVa1_sub.trans hUa_ab) hrZb_pos ((min_le_left _ _).trans (min_le_left _ _))
      hrThb_pos ((min_le_left _ _).trans (min_le_left _ _)) (fun q hq => hB1_sub (hMab1 hq))
    have hPw_ana := (h4c1c1.1 _ _ _ _ hOUc hrZc_pos hrThc_pos (hWof_open U_c hOUc) (hWof_conic U_c) (fun z hz => ⟨hz.2, hz.1⟩)).2.1 m d' P w hP hw
    have hTb_w := h4c1_opModIsAnalytic_mono (hWof_open V_b1 Metric.isOpen_ball) (hWof_conic V_b1)
      (show W_of V_b1 ⊆ W_of U_b from fun z hz => ⟨hVb1_Ub hz.1, hz.2⟩) (hS_bc.2.2.2.1 d' w hw)
    have hLaws_b1 := h4c1c1.1 _ _ _ _ Metric.isOpen_ball hrZb_pos hrThb_pos
      (hWof_open V_b1 Metric.isOpen_ball) (hWof_conic V_b1) (fun z hz => ⟨hz.2, hz.1⟩)
    exact (hS_ab1.1 (m + d') _ _
        (h4c1_opModIsAnalytic_mono (hWof_open V_b1 Metric.isOpen_ball) (hWof_conic V_b1) (show W_of V_b1 ⊆ W_of U_b from fun z hz => ⟨hVb1_Ub hz.1, hz.2⟩) (hS_bc.2.2.2.1 (m + d') _ hPw_ana))
        (hLaws_b1.2.1 m d' (ψ b c P) _ hψbc_P hTb_w)
        (fun k'' z hz => hS_bc.2.2.2.2 m d' P w hP hw k'' z ⟨hVb1_Ub hz.1, hz.2⟩) k' p ⟨hq1Va1, hp.2⟩).trans
      (hS_ab1.2.2.2.2 m d' (ψ b c P) _ hψbc_P hTb_w k' p ⟨hq1Va1, hp.2⟩)
  -- Check F1Inv inverse properties and principal symbol match at (q0, 1), then invoke T_h_4b2 Part (2.2)!
  have hF1_inv_l : ∀ d' w, opModIsAnalytic d' (W_of U_c) w → opModEqOn (W_of U_c) (F1Inv (F1 w)) w := by
    intro d' w hw k' p hp
    have hTac := hS_ac.2.2.2.1 d' w hw
    have hC_eq : opModEqOn (W_of U_a) (h4GermStdModAct C_st_adj (F1 w)) (τ_l a c q0 hq0_ac w) := fun k'' z hz =>
      ((hLaws_a.2.2.2.1 0 0 d' C_st_adj C_st _ hCst_adj_ana hCst_ana hTac k'' z hz).symm.trans
        (hLaws_a.1 0 d' _ _ _ _ (by simpa only [zero_add] using h4c1_f1ZProd_analytic hF1 hCst_adj_ana hCst_ana)
          (h4c1_f1ZOne_analytic hTu_oc.1 hTu_oc.2.1) hTac hTac hCst_u1 (fun _ _ _ => rfl) k'' z hz)).trans
        (hLaws_a.2.2.1 d' _ hTac k'' z hz)
    exact (hS_ac_inv.1 d' _ _ (by simpa only [zero_add] using hLaws_a.2.1 0 (0 + d') C_st_adj (F1 w) hCst_adj_ana (hLaws_a.2.1 0 d' C_st _ hCst_ana hTac))
      hTac hC_eq k' p hp).trans (hInv_u.1 d' w hw k' p hp)
  have hF1_inv_r : ∀ d' w, opModIsAnalytic d' (W_of U_a) w →
      opModIsAnalytic d' (W_of U_c) (F1Inv w) ∧ opModEqOn (W_of U_a) (F1 (F1Inv w)) w := by
    intro d' w hw
    have hCw : opModIsAnalytic d' (W_of U_a) (h4GermStdModAct C_st_adj w) := by
      simpa only [zero_add] using hLaws_a.2.1 0 d' C_st_adj w hCst_adj_ana hw
    refine ⟨hS_ac_inv.2.2.2.1 d' _ hCw, fun k' p hp => ?_⟩
    exact (hLaws_a.1 0 d' C_st C_st _ _ hCst_ana hCst_ana
        (hS_ac.2.2.2.1 d' _ (hS_ac_inv.2.2.2.1 d' _ hCw)) hCw (fun _ _ _ => rfl) (hInv_u.2 d' _ hCw) k' p hp).trans
      (((hLaws_a.2.2.2.1 0 0 d' C_st C_st_adj w hCst_ana hCst_adj_ana hw k' p hp).symm.trans
        (hLaws_a.1 0 d' _ _ _ _ (by simpa only [zero_add] using h4c1_f1ZProd_analytic hF1 hCst_ana hCst_adj_ana)
          (h4c1_f1ZOne_analytic hTu_oc.1 hTu_oc.2.1) hw hw hCst_u2 (fun _ _ _ => rfl) k' p hp)).trans
        (hLaws_a.2.2.1 d' w hw k' p hp))
  have hF1Inv_cong : ∀ d' m1 m2, opModIsAnalytic d' (W_of U_a) m1 → opModIsAnalytic d' (W_of U_a) m2 →
      opModEqOn (W_of U_a) m1 m2 → opModEqOn (W_of U_c) (F1Inv m1) (F1Inv m2) := fun d' m1 m2 hm1 hm2 heq =>
    hS_ac_inv.1 d' _ _ (by simpa only [zero_add] using hLaws_a.2.1 0 d' C_st_adj m1 hCst_adj_ana hm1)
      (by simpa only [zero_add] using hLaws_a.2.1 0 d' C_st_adj m2 hCst_adj_ana hm2)
      (hLaws_a.1 0 d' C_st_adj C_st_adj m1 m2 hCst_adj_ana hCst_adj_ana hm1 hm2 (fun _ _ _ => rfl) heq)
  have hF1Inv_smul : ∀ d' (c' : ℂ) w, opModIsAnalytic d' (W_of U_a) w →
      opModEqOn (W_of U_c) (F1Inv (opModSmul c' w)) (opModSmul c' (F1Inv w)) := fun d' c' w hw k' p hp =>
    (hS_ac_inv.1 d' _ _ (by simpa only [zero_add] using hLaws_a.2.1 0 d' C_st_adj _ hCst_adj_ana (h4c1_opModIsAnalytic_smul hw))
      (h4c1_opModIsAnalytic_smul (by simpa only [zero_add] using hLaws_a.2.1 0 d' C_st_adj w hCst_adj_ana hw))
      (hLaws_a.2.2.2.2.2.2.2 0 d' c' C_st_adj w hCst_adj_ana hw) k' p hp).trans
    (hS_ac_inv.2.2.1 d' c' _ (by simpa only [zero_add] using hLaws_a.2.1 0 d' C_st_adj w hCst_adj_ana hw) k' p hp)
  have hGen_Uc : opModIsAnalytic 0 (W_of U_c) opModGen0 := h4c1_opModGen0_analytic (hWof_open U_c hOUc) (hWof_conic U_c)
  have hPr_F1 : opModPrincipal 0 (F1 opModGen0) (q0 0, q0 1) 1 = h4P1RootTrans (O.modPatch a) (O.modPatch c) (q0 0, q0 1) := by
    have h1 := h4c1c1.2.1 _ _ _ _ _ _ hOUa hrZu_pos hrThu_pos (hWof_open U_a hOUa) (fun p hp => ⟨hp.2, hp.1⟩)
      hCst_ana (hS_ac.2.2.2.1 0 opModGen0 hGen_Uc) ((q0 0, q0 1), 1) ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq0Ua, one_ne_zero⟩
    have hq0_std : (![0, q0 0, q0 1], ![1, 0, 0]) ∈ h3Tube U_a rZ_u rTh_u :=
      ⟨one_ne_zero, by have : h3BaseQ (![0, q0 0, q0 1], ![1, 0, 0]) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq0Ua,
       by simp [hrZu_pos], by simp [hrThu_pos], by simp [hrThu_pos]⟩
    rw [h1, hCst_pr1 _ hq0_std, one_mul, hPr_ac ((q0 0, q0 1), 1) ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hUa_ac hq0Ua, one_ne_zero⟩]
  have hPr_F2 : opModPrincipal 0 (F2 opModGen0) (q0 0, q0 1) 1 = h4P1RootTrans (O.modPatch a) (O.modPatch c) (q0 0, q0 1) := by
    let pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
    have hΦ_pt0 : Φ a b pt0 ∈ h3Tube U_b (rZs_l a b q0 hq0_ab) (rThs_l a b q0 hq0_ab) := by
      rw [show Φ a b pt0 = _ from (hLam_ab q0 (hUa_ab hq0Ua)).2]
      refine ⟨(hLam_ab q0 (hUa_ab hq0Ua)).1, ?_, by simp [hrZs_ab], by simp [hrThs_ab], by simp [hrThs_ab]⟩
      have : h3BaseQ (![0, χ a b q0 0, χ a b q0 1], ![lam_l a b q0 hq0_ab q0, 0, 0]) = qb0 := by ext n; fin_cases n <;> rfl
      rw [this]; exact hMap_ab_u hq0Ua
    have hΦ_ca : ContinuousAt (Φ a b) pt0 := hΦC_ab.continuousAt
      (Filter.mem_of_superset ((h4c1_h3Tube_open_conic hOUa hrZu_pos hrThu_pos).1.mem_nhds
        ⟨one_ne_zero, by have : h3BaseQ pt0 = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq0Ua,
         by simp [pt0, hrZu_pos], by simp [pt0, hrThu_pos], by simp [pt0, hrThu_pos]⟩)
        (fun z hz => ⟨hz.1, hUa_ab hz.2.1,
          lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans (min_le_left _ _)),
          lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans (min_le_left _ _)),
          lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans (min_le_left _ _))⟩))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hΦ_ca.preimage_mem_nhds ((h4c1_h3Tube_open_conic hOUb hrZs_ab hrThs_ab).1.mem_nhds hΦ_pt0))
    obtain ⟨ε2, hε2_pos, hε2⟩ := Metric.isOpen_iff.mp hOUa q0 hq0Ua
    let ε := min ε2 (δ / 2); let rZ2 := min rZ_u (δ / 2); let rTh2 := min rTh_u (δ / 2)
    let V2 := Metric.ball q0 ε
    have hV2_sub : V2 ⊆ U_a := (Metric.ball_subset_ball (min_le_left _ _)).trans hε2
    have hMap_V2 : Set.MapsTo (Φ a b) (h3Tube V2 rZ2 rTh2) (h3Tube U_b (rZs_l a b q0 hq0_ab) (rThs_l a b q0 hq0_ab)) := by
      intro z hz; have hp0 := hz.1
      have hzBig : z ∈ h3Tube (Vt_l a b q0 hq0_ab) (rZt_l a b q0 hq0_ab) (rTht_l a b q0 hq0_ab) :=
        ⟨hz.1, hUa_ab (hV2_sub hz.2.1), lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
         lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
         lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
      let zn : F1PhasePt := (z.1, (z.2 0)⁻¹ • z.2)
      have hdist : dist zn pt0 < δ := by
        rw [Prod.dist_eq]; refine max_lt ?_ ?_
        · rw [dist_pi_lt_iff hδ_pos]; intro n; fin_cases n
          · simpa [zn, pt0, dist_zero_right] using lt_of_lt_of_le hz.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ z) q0 0).trans_lt (Metric.mem_ball.mp hz.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · exact ((dist_le_pi_dist (h3BaseQ z) q0 1).trans_lt (Metric.mem_ball.mp hz.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        · rw [dist_pi_lt_iff hδ_pos]; intro n; fin_cases n
          · simp [zn, pt0, inv_mul_cancel₀ hp0, hδ_pos]
          · have h1' : ‖(z.2 0)⁻¹ * z.2 1‖ < rTh2 := by rw [mul_comm, ← div_eq_mul_inv]; exact hz.2.2.2.1
            simpa [zn, pt0, dist_zero_right] using h1'.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · have h2' : ‖(z.2 0)⁻¹ * z.2 2‖ < rTh2 := by rw [mul_comm, ← div_eq_mul_inv]; exact hz.2.2.2.2
            simpa [zn, pt0, dist_zero_right] using h2'.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
      have hMem := hδ hdist
      dsimp only [zn] at hMem; rw [show Φ a b (z.1, (z.2 0)⁻¹ • z.2) = _ from hΦH_ab z hzBig (z.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
      have hC := (h4c1_h3Tube_open_conic hOUb hrZs_ab hrThs_ab).2.1 _ hMem (z.2 0) hp0
      simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC
    have hψ_V2 := hψSh_ab (h3Tube U_b (rZs_l a b q0 hq0_ab) (rThs_l a b q0 hq0_ab)) (h3Tube V2 rZ2 rTh2)
      (h4c1_h3Tube_open_conic hOUb hrZs_ab hrThs_ab).1 (h4c1_h3Tube_open_conic hOUb hrZs_ab hrThs_ab).2.1
      (fun z hz => ⟨hz.1, hUb_ab hz.2.1, hz.2.2⟩)
      (h4c1_h3Tube_open_conic Metric.isOpen_ball (lt_min hrZu_pos (half_pos hδ_pos)) (lt_min hrThu_pos (half_pos hδ_pos))).1
      (h4c1_h3Tube_open_conic Metric.isOpen_ball (lt_min hrZu_pos (half_pos hδ_pos)) (lt_min hrThu_pos (half_pos hδ_pos))).2.1
      (fun z hz => ⟨hz.1, hUa_ab (hV2_sub hz.2.1), lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
        lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
        lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩) hMap_V2
    have hS_V2 := hSemi_fwd a b q0 hq0_ab U_b V2 (rZs_l a b q0 hq0_ab) (rThs_l a b q0 hq0_ab)
      hOUb hUb_ab Metric.isOpen_ball (hV2_sub.trans hUa_ab) hrZs_ab le_rfl hrThs_ab le_rfl (fun q hq => hMap_ab_u (hV2_sub hq))
    have hPr := h4c1c1.2.2.1 U_b V2 (rZs_l a b q0 hq0_ab) (rThs_l a b q0 hq0_ab) rZ2 rTh2
      (Φ a b) (χ a b) (lam_l a b q0 hq0_ab) (ψ a b) (τ_l a b q0 hq0_ab) hOUb Metric.isOpen_ball hrZs_ab hrThs_ab
      (lt_min hrZu_pos (half_pos hδ_pos)) (lt_min hrThu_pos (half_pos hδ_pos))
      (fun q hq => hMap_ab_u (hV2_sub hq)) hMap_V2 (fun q hq => (hLam_ab q (hUa_ab (hV2_sub hq))).2) hψ_V2 hS_V2
      _ (hS_bc.2.2.2.1 0 opModGen0 hGen_Uc) ((q0 0, q0 1), 1)
      ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact Metric.mem_ball_self (lt_min hε2_pos (half_pos hδ_pos)), one_ne_zero⟩
    have hq0_eq : (![q0 0, q0 1] : H3ModQ) = q0 := by ext n; fin_cases n <;> rfl
    rw [hq0_eq] at hPr
    rw [hPr]; dsimp only [qb0] at hPr_bc ⊢; rw [hPr_bc ((χ a b q0 0, χ a b q0 1), 1) ⟨by have : (![χ a b q0 0, χ a b q0 1] : H3ModQ) = χ a b q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hUb_bc (hMap_ab_u hq0Ua), one_ne_zero⟩,
      hPr_ab ((q0 0, q0 1), 1) ⟨by rw [hq0_eq]; exact hUa_ab hq0Ua, one_ne_zero⟩]
    have hCoc := h4c1_rootTrans_cocycle (O.modPatch a) (O.modPatch b) (O.modPatch c) (q0 0, q0 1)
      hq0_ab.2.1 hq0_ab.2.2.1 hq0_3.2.1 hq0_3.2.2.1
    rw [mul_comm]; exact hCoc
  have hUniq := h4b2.2.1.2 U_c U_a rZ_c rTh_c ψ_cmp F1 F2 F1Inv
    hOUc hPreUc ⟨qc0, hqc0Uc⟩ hOUa hrZc_pos hrThc_pos hF1_semi hF2_semi hF1_inv_l hF1_inv_r hF1Inv_cong hF1Inv_smul
    ⟨((q0 0, q0 1), 1), ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq0Ua, one_ne_zero⟩,
      by rw [hPr_F1]; exact h4c1_rootTrans_ne_zero (O.modPatch a) (O.modPatch c) (q0 0, q0 1) hq0_ac.2.1 hq0_ac.2.2.1,
      by rw [hPr_F1, hPr_F2]⟩
  -- Glue back to global tau a b, tau b c, tau a c at pt!
  have hvUc : opModIsAnalytic d (W_of U_c) v :=
    h4c1_opModIsAnalytic_mono (hWof_open U_c hOUc) (hWof_conic U_c) (fun z hz => hBc3_Wk ⟨hUc_sub hz.1, hz.2⟩) hv
  have hOv_bc : OpModOvPair O x b c (W_of U_c) (W_of U_b) :=
    ⟨hWof_open U_c hOUc, hWof_conic U_c, fun z hz => (hWk_sub (hBc3_Wk ⟨hUc_sub hz.1, hz.2⟩)).1,
     hWof_open U_b hOUb, hWof_conic U_b, fun z hz => by
       have h1 := (hBa3_3 (χ b a ![z.1.1, z.1.2]) (hBa4_sub (hUa_Ba4 hz.1.2))).2.2.2.2.2.2.2
       have hba_ov := hVs_ab_ov ![z.1.1, z.1.2] (hUb_ab hz.1)
       have hχ_id : χ a b (χ b a ![z.1.1, z.1.2]) = ![z.1.1, z.1.2] := hχ_inv_pt b a ![z.1.1, z.1.2] hba_ov
       have hpt_eq : ((χ a b (χ b a ![z.1.1, z.1.2]) 0, χ a b (χ b a ![z.1.1, z.1.2]) 1), (1 : ℂ)) = (z.1, 1) := by
         rw [hχ_id]; rfl
       change ((χ a b (χ b a ![z.1.1, z.1.2]) 0, χ a b (χ b a ![z.1.1, z.1.2]) 1), (1 : ℂ)) ∈ opModDomOv O x b c at h1
       rw [hpt_eq] at h1
       have hdom_c : ∀ (u : Fin n1) (w : ℂ × ℂ), ((w.1, w.2), (1 : ℂ)) ∈ opModDomOv O x u c → ∀ t' : ℂ, t' ≠ 0 → ((w.1, w.2), t') ∈ opModDomOv O x u c := fun u w hw t' ht' => by
         refine ⟨(hModDom_eq u _ t').mpr ⟨ht', hw.2.2.2.1⟩, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, ?_,
           (hModDom_eq c _ t').mpr ⟨ht', ((hModDom_eq c _ 1).mp hw.2.2.2.2.2.2).2⟩⟩
         have hm := hw.2.2.2.2.2.1; rw [hOOp_eq] at hm ⊢
         exact ⟨h4c1_contactToPhase_in_sector _ ht', by rw [h4c1_phaseToContact_contactToPhase _ ht']; simpa only [h4c1_phaseToContact_contactToPhase _ one_ne_zero] using hm.2⟩
       exact hdom_c b z.1 h1 z.2 hz.2,
     fun z hz => ⟨hMap_bc_u hz.1, hz.2⟩⟩
  have hOv_ab : OpModOvPair O x a b (W_of U_b) (W_of U_a) :=
    ⟨hWof_open U_b hOUb, hWof_conic U_b, fun z hz => by
       have h1 := hVs_ab_ov ![z.1.1, z.1.2] (hUb_ab hz.1)
       refine ⟨(hModDom_eq b _ z.2).mpr ⟨hz.2, h1.2.2.2.1⟩, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, ?_,
         (hModDom_eq a _ z.2).mpr ⟨hz.2, ((hModDom_eq a _ 1).mp h1.2.2.2.2.2.2).2⟩⟩
       have hm := h1.2.2.2.2.2.1; rw [hOOp_eq] at hm ⊢
       exact ⟨h4c1_contactToPhase_in_sector _ hz.2, by rw [h4c1_phaseToContact_contactToPhase _ hz.2]; have hm2 := hm.2; rw [h4c1_phaseToContact_contactToPhase _ one_ne_zero] at hm2; exact hm2⟩,
     hWof_open U_a hOUa, hWof_conic U_a, fun z hz => (hW3_sub (hBa4_W3 ⟨hUa_Ba4 hz.1, hz.2⟩)).1.1,
     fun z hz => ⟨hMap_ab_u hz.1, hz.2⟩⟩
  have hOv_ac : OpModOvPair O x a c (W_of U_c) (W_of U_a) :=
    ⟨hWof_open U_c hOUc, hWof_conic U_c, fun z hz => (hWk_sub (hBc3_Wk ⟨hUc_sub hz.1, hz.2⟩)).2,
     hWof_open U_a hOUa, hWof_conic U_a, fun z hz => (hW3_sub (hBa4_W3 ⟨hUa_Ba4 hz.1, hz.2⟩)).1.2,
     fun z hz => ⟨hM_ac_u hz.1, hz.2⟩⟩
  obtain ⟨_, D2_ac, _, _, _, _, _, hOD2ac, _, hq0D2ac, _, hWD2ac, _, _, hG_ac⟩ :=
    hGlue_eq a c q0 hq0_ac (W_of U_c) (W_of U_a) hOv_ac ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq0Ua, one_ne_zero⟩
  obtain ⟨D1_b, D2_a, hOD1b, _, hqb0D1b, hD1bs, hWD1b, hOD2a, _, hq0D2a, hD2at, hWD2a, _, _, hG_ab⟩ :=
    hGlue_eq a b q0 hq0_ab (W_of U_b) (W_of U_a) hOv_ab ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hq0Ua, one_ne_zero⟩
  obtain ⟨_, D2_b, _, _, _, _, _, hOD2b, _, hqb0D2b, _, hWD2b, _, _, hG_bc⟩ :=
    hGlue_eq b c qb0 hqb0_bc (W_of U_c) (W_of U_b) hOv_bc ⟨by have : (![qb0 0, qb0 1] : H3ModQ) = qb0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hMap_ab_u hq0Ua, one_ne_zero⟩
  obtain ⟨E_b, E_a, hOEb, _, _, hEb_sub, hOEa, _, hq0Ea, hEa_sub, hM_e, _⟩ :=
    hMatched_balls a b q0 hq0_ab (D1_b ∩ D2_b) (D2_a ∩ D2_ac) q0
      (hOD1b.inter hOD2b) (Set.inter_subset_left.trans hD1bs)
      (hOD2a.inter hOD2ac) (Set.inter_subset_left.trans hD2at)
      ⟨hq0D2a, hq0D2ac⟩ ⟨hqb0D1b, hqb0D2b⟩
  have hEa_Ua : E_a ⊆ U_a := fun q hq => by
    have hq' : (![q 0, q 1] : H3ModQ) = q := by ext m; fin_cases m <;> rfl
    have h := (hWD2a (a := ((q 0, q 1), 1)) ⟨by rw [hq']; exact (hEa_sub hq).1, one_ne_zero⟩).1
    rwa [hq'] at h
  have hEb_Ub : E_b ⊆ U_b := fun p hp => by
    have hp' : (![p 0, p 1] : H3ModQ) = p := by ext m; fin_cases m <;> rfl
    have h := (hWD1b (a := ((p 0, p 1), 1)) ⟨by rw [hp']; exact (hEb_sub hp).1, one_ne_zero⟩).1
    rwa [hp'] at h
  have hTau_bc_Ub : opModIsAnalytic d (W_of U_b) (tau b c v) := (hClause1 b c (W_of U_c) (W_of U_b) hOv_bc).2.2.2 d v hvUc
  have hTau_ac_Ua : opModIsAnalytic d (W_of U_a) (tau a c v) := (hClause1 a c (W_of U_c) (W_of U_a) hOv_ac).2.2.2 d v hvUc
  have hpt_ne : pt.2 ≠ 0 := (hW3.2 pt hpt).1
  have hStep1 := hG_ab d (tau b c v) hTau_bc_Ub k pt ⟨(hEa_sub hq0Ea).1, hpt_ne⟩
  have hS_e := hSemi_fwd a b q0 hq0_ab E_b E_a (rZs_l a b q0 hq0_ab) (rThs_l a b q0 hq0_ab)
    hOEb (hEb_sub.trans (Set.inter_subset_left.trans hD1bs)) hOEa (hEa_sub.trans (Set.inter_subset_left.trans hD2at))
    hrZs_ab le_rfl hrThs_ab le_rfl hM_e
  have hStep2 := hS_e.1 d (tau b c v) (τ_l b c qb0 hqb0_bc v)
    (h4c1_opModIsAnalytic_mono (hWof_open E_b hOEb) (hWof_conic E_b) (show W_of E_b ⊆ W_of U_b from fun z hz => ⟨hEb_Ub hz.1, hz.2⟩) hTau_bc_Ub)
    (h4c1_opModIsAnalytic_mono (hWof_open E_b hOEb) (hWof_conic E_b) (show W_of E_b ⊆ W_of U_b from fun z hz => ⟨hEb_Ub hz.1, hz.2⟩) (hS_bc.2.2.2.1 d v hvUc))
    (fun k' z hz => hG_bc d v hvUc k' z ⟨(hEb_sub hz.1).2, hz.2⟩) k pt ⟨hq0Ea, hpt_ne⟩
  have hStep3 := hUniq d v hvUc k pt ⟨hEa_Ua hq0Ea, hpt_ne⟩
  have hTe_oc := h4c1_h3Tube_open_conic hOEa hrZu_pos hrThu_pos
  have hLaws_e := h4c1c1.1 _ _ _ _ hOEa hrZu_pos hrThu_pos (hWof_open E_a hOEa) (hWof_conic E_a) (fun z hz => ⟨hz.2, hz.1⟩)
  have hCst_e := h4c1_f1ZIsAnalytic_mono hTe_oc.1 hTe_oc.2.1 (show h3Tube E_a rZ_u rTh_u ⊆ h3Tube U_a rZ_u rTh_u from fun z hz => ⟨hz.1, hEa_Ua hz.2.1, hz.2.2⟩) hCst_ana
  have hStep4 := hLaws_e.1 0 d C_st C_st (τ_l a c q0 hq0_ac v) (tau a c v) hCst_e hCst_e
    (h4c1_opModIsAnalytic_mono (hWof_open E_a hOEa) (hWof_conic E_a) (show W_of E_a ⊆ W_of U_a from fun z hz => ⟨hEa_Ua hz.1, hz.2⟩) (hS_ac.2.2.2.1 d v hvUc))
    (h4c1_opModIsAnalytic_mono (hWof_open E_a hOEa) (hWof_conic E_a) (show W_of E_a ⊆ W_of U_a from fun z hz => ⟨hEa_Ua hz.1, hz.2⟩) hTau_ac_Ua)
    (fun _ _ _ => rfl) (fun k' z hz => (hG_ac d v hvUc k' z ⟨(hEa_sub hz.1).2, hz.2⟩).symm) k pt ⟨hq0Ea, hpt_ne⟩
  dsimp only [F1, F2] at hStep3
  rw [hStep1, hStep2, hStep3, hStep4, hModAct_eq a (O.COp a b c) (tau a c v)]
private lemma h4c1_part1_glue_tau
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (h4c1c1 : T_h_4c1c1_local_tau_v1)
    {Lam : ℂ} {n1 : ℕ} (O : IndependentOperatorTuple (Fin n1)) (x : MPt)
    (hC1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O))
    (hDarb1 : h4IsDarbouxCalibratedAffine (opToCalibratedAffine O))
    {W_x : Set MPt} (hOWx : IsOpen W_x) (hxWx : x ∈ W_x)
    (hQ_hol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W_x ×ˢ Set.univ) (fun y => O.Q y.1 ab1 ab2 y.2))
    (hSky_x : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (hUOp_eq : ∀ a, O.UOp a = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.UY a})
    (hOOp_eq : ∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b})
    (hO3Op_eq : ∀ a b c, O.O3Op a b c =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b ∧
        O.phiY a b (f1PhaseToContact q) ∈ O.OY b c ∧ f1PhaseToContact q ∈ O.OY a c})
    (hModDom_eq : ∀ a q t, (q, t) ∈ O.modDom x a ↔ t ≠ 0 ∧ AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q) a)
    (hPhi_sheaf : ∀ a b, f1IsSheafLocalOpMap (O.UOp b) (O.OOp a b) (O.phiOp a b)
      (f1ContactSymplect (O.phiY a b) (O.cY a b)))
    (hPhi_id : ∀ a P, O.phiOp a a P = P)
    (hPhi_inv : ∀ a b V_s V_t V_r,
      IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp b →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ O.OOp a b →
      IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s → V_r ⊆ O.OOp b a →
      Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) V_t V_s →
      Set.MapsTo (f1ContactSymplect (O.phiY b a) (O.cY b a)) V_r V_t →
      ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (O.phiOp b a (O.phiOp a b P)) P)
    (hCOp_ana : ∀ a b c,
      f1ZIsAnalytic 0 (O.O3Op a b c) (O.COp a b c) ∧
      f1FirstUnitClass (O.O3Op a b c) (O.COp a b c) ∧
      f1ZEqOn (O.O3Op a b c) (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp a b c)) (O.COp a b c)) f1ZOne ∧
      f1ZEqOn (O.O3Op a b c) (f1ZProd 0 0 (O.COp a b c) (f1ZAdjoint 0 (O.COp a b c))) f1ZOne)
    (hCOp_conj : ∀ a b c V_c V_a,
      IsOpen V_c → f1IsConic V_c → V_c ⊆ O.UOp c →
      IsOpen V_a → f1IsConic V_a → V_a ⊆ O.O3Op a b c →
      Set.MapsTo (f1ContactSymplect (O.phiY a c) (O.cY a c)) V_a V_c →
      ∀ m P, f1ZIsAnalytic m V_c P →
        f1ZEqOn V_a (O.phiOp a b (O.phiOp b c P))
          (f1ZProd m 0 (f1ZProd 0 m (O.COp a b c) (O.phiOp a c P)) (f1ZAdjoint 0 (O.COp a b c))))
    (V_st : Fin n1 → Set H3ModQ) (rZ_st rTh_st : Fin n1 → ℝ)
    (φ_st φInv_st : Fin n1 → F1PhasePt → F1PhasePt)
    (straight straightInv : Fin n1 → F1ZSym → F1ZSym)
    (hModAct_eq : ∀ a P v, O.modAct x a P v = h4GermStdModAct (straight a P) v)
    (hRoot_eq : ∀ a b q, O.rootTrans a b x (O.modPatch a).1 (O.modPatch a).2 q =
      h4P1RootTrans (O.modPatch a) (O.modPatch b) q)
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
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight a (straightInv a P)) P)) :
    ∃ tau : Fin n1 → Fin n1 → OpModSec → OpModSec,
      (∀ a b W_src W_tgt, OpModOvPair O x a b W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (tau a b m1) (tau a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (tau a b (opModAdd m1 m2)) (opModAdd (tau a b m1) (tau a b m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (tau a b (opModSmul c v)) (opModSmul c (tau a b v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (tau a b v))) ∧
      (∀ a b, ∃ inv : OpModSec → OpModSec,
        ∀ W_src W_tgt, OpModOvPair O x a b W_src W_tgt → OpModOvPair O x b a W_tgt W_src →
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
            opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (tau a b v)) v) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (tau a b (inv v)) v)) ∧
      (∀ a b U_src U_tgt W_src W_tgt,
        OpModOvPair O x a b W_src W_tgt →
        OpModDomLiftsInto O x b U_src W_src →
        OpModDomLiftsInto O x a U_tgt W_tgt →
        U_tgt ⊆ O.OOp a b →
        Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (tau a b (O.modAct x b P v)) (O.modAct x a (O.phiOp a b P) (tau a b v))) ∧
      (∀ a W d v, OpModOvPair O x a a W W → opModIsAnalytic d W v → opModEqOn W (tau a a v) v) ∧
      (∀ a b c W_k W_3,
        IsOpen W_k ∧ (∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_k) →
        W_k ⊆ opModDomOv O x c b ∩ opModDomOv O x c a →
        IsOpen W_3 ∧ (∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_3) →
        W_3 ⊆ opModDom3 O x a b c →
        (∀ pt ∈ W_3, (p1p1Coord (O.modPatch a) (O.modPatch c) pt.1, pt.2) ∈ W_k) →
        ∀ d v, opModIsAnalytic d W_k v →
          opModEqOn W_3 (tau a b (tau b c v)) (O.modAct x a (O.COp a b c) (tau a c v))) ∧
      (∀ a b (q : ℂ × ℂ) (t : ℂ), (q, t) ∈ opModDomOv O x a b →
        opModPrincipal 0 (tau a b opModGen0) q t = O.rootTrans a b x (O.modPatch a).1 (O.modPatch a).2 q) := by
  have hAt := hC1.1.1
  dsimp only [opToCalibratedAffine] at hAt
  let χ : Fin n1 → Fin n1 → H3ModQ → H3ModQ := fun a b q =>
    ![(p1p1Coord (O.modPatch a) (O.modPatch b) (q 0, q 1)).1, (p1p1Coord (O.modPatch a) (O.modPatch b) (q 0, q 1)).2]
  let Φ : Fin n1 → Fin n1 → F1PhasePt → F1PhasePt := fun a b w =>
    φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a w))
  let ψ : Fin n1 → Fin n1 → F1ZSym → F1ZSym := fun a b P =>
    straight a (O.phiOp a b (straightInv b P))
  let W_of : Set H3ModQ → Set ((ℂ × ℂ) × ℂ) := fun V => {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V ∧ p.2 ≠ 0}
  have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  have hWof_open : ∀ V, IsOpen V → IsOpen (W_of V) := fun V hOV =>
    (hOV.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
  have hWof_conic : ∀ V, ∀ p ∈ W_of V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W_of V := fun V p hp =>
    ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
  have hBall_in_W : ∀ (W : Set ((ℂ × ℂ) × ℂ)) (pt : (ℂ × ℂ) × ℂ),
      IsOpen W → (∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W) → pt ∈ W →
      ∃ ε > 0, W_of (Metric.ball ![pt.1.1, pt.1.2] ε) ⊆ W := by
    intro W pt hOW hCW hpt
    have hpt1 : (pt.1, (1 : ℂ)) ∈ W := by
      have h := (hCW pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hCW pt hpt).1)
      rwa [inv_mul_cancel₀ (hCW pt hpt).1] at h
    obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hOW (pt.1, (1 : ℂ)) hpt1
    refine ⟨ε, hε_pos, fun p ⟨hpV, hpt0⟩ => ?_⟩
    have hp1 : (p.1, (1 : ℂ)) ∈ W := by
      apply hε; rw [Metric.mem_ball, Prod.dist_eq, dist_self]; refine max_lt ?_ hε_pos
      rw [Prod.dist_eq]; exact max_lt
        ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 0).trans_lt (Metric.mem_ball.mp hpV))
        ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 1).trans_lt (Metric.mem_ball.mp hpV))
    have h := (hCW _ hp1).2 p.2 hpt0; rwa [mul_one] at h
  -- Choose local intertwiner data at every overlap point q0
  have hEx := fun (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b) =>
    h4c1c1.2.2.2.2 _ _ O x _ V_st rZ_st rTh_st φ_st φInv_st straight straightInv hC1 hDarb1 hOWx hxWx hQ_hol hSky_x hUOp_eq hOOp_eq hModDom_eq hPhi_sheaf hPhi_inv hSt a b q0 hq0
  choose Vt_l Vs_l rZs_l rThs_l rZt_l rTht_l lam_l τ_l τInv_l hLoc using hEx
  -- Define globally glued tau by stalkwise evaluation
  let tau : Fin n1 → Fin n1 → OpModSec → OpModSec := fun a b v k q t =>
    if hq : ((q.1, q.2), (1 : ℂ)) ∈ opModDomOv O x a b then
      τ_l a b ![q.1, q.2] hq v k q t
    else 0
  -- Key agreement lemma: for ANY q0, q1 with q1 ∈ Vt_l a b q0, τ_l a b q1 agrees with τ_l a b q0 near q1!
  have hχ_inv_pt : ∀ a b (q : H3ModQ), ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x a b → χ b a (χ a b q) = q := by
    intro a b q hq
    have h := h4c1_p1p1Coord_inv (O.modPatch a) (O.modPatch b) (q 0, q 1) hq.2.1 hq.2.2.1
    ext m; fin_cases m
    · simpa [χ] using congrArg Prod.fst h
    · simpa [χ] using congrArg Prod.snd h
  have hSemi_fwd : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (V1 V2 : Set H3ModQ) (rZ1 rTh1 : ℝ),
      IsOpen V1 → V1 ⊆ Vs_l a b q0 hq0 → IsOpen V2 → V2 ⊆ Vt_l a b q0 hq0 →
      0 < rZ1 → rZ1 ≤ rZs_l a b q0 hq0 → 0 < rTh1 → rTh1 ≤ rThs_l a b q0 hq0 →
      Set.MapsTo (χ a b) V2 V1 →
      h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (W_of V1) (W_of V2)
        h4GermStdModAct h4GermStdModAct (ψ a b) (τ_l a b q0 hq0) := by
    intro a b q0 hq0 V1 V2 rZ1 rTh1 hOV1 hV1 hOV2 hV2 hrZ1 hrZ1' hrTh1 hrTh1' hMap
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hrZ', _, hrTh', _, _, _, _, _, _, _,
      hχC, _, hΦC, _, hΦH, _, hLam0, _, _, hT_fwd, _, _⟩ := hLoc a b q0 hq0
    exact h4c1c1.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ hOV1 hV1 hOV2 hV2 hrZ1 hrTh1 hrZ' hrTh' hχC hΦC hΦH hLam0 hMap
      (fun U1 U2 r1 r2 r3 r4 hOU1 hU1 hOU2 hU2 h1 h1' h2 h2' h3 h3' h4 h4' hMχ hMΦ =>
        hT_fwd U1 U2 r1 r2 r3 r4 hOU1 hU1 hOU2 hU2 h1 (h1'.trans hrZ1') h2 (h2'.trans hrTh1')
          h3 h3' h4 h4' hMχ hMΦ)
  have hSemi_inv : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (V1 V2 : Set H3ModQ) (rZ2 rTh2 : ℝ),
      IsOpen V1 → V1 ⊆ Vs_l a b q0 hq0 → IsOpen V2 → V2 ⊆ Vt_l a b q0 hq0 →
      0 < rZ2 → rZ2 ≤ rZt_l a b q0 hq0 → 0 < rTh2 → rTh2 ≤ rTht_l a b q0 hq0 →
      Set.MapsTo (χ b a) V1 V2 →
      h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (W_of V2) (W_of V1)
        h4GermStdModAct h4GermStdModAct (ψ b a) (τInv_l a b q0 hq0) := by
    intro a b q0 hq0 V1 V2 rZ2 rTh2 hOV1 hV1 hOV2 hV2 hrZ2 hrZ2' hrTh2 hrTh2' hMap
    obtain ⟨_, _, _, _, _, _, hrZs, _, hrThs, _, _, _, _, _, _, _, _, _, _, _,
      _, hχInvC, _, hΦInvC, _, hΦInvH, _, hLamInv, _, _, hT_inv, _⟩ := hLoc a b q0 hq0
    exact h4c1c1.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ hOV2 Subset.rfl hOV1 Subset.rfl hrZ2 hrTh2 hrZs hrThs
      (hχInvC.mono hV1) (hΦInvC.mono fun w hw => ⟨hw.1, hV1 hw.2.1, hw.2.2⟩)
      (fun pt hpt => hΦInvH pt ⟨hpt.1, hV1 hpt.2.1, hpt.2.2⟩)
      (fun q hq => ⟨inv_ne_zero (hLamInv q (hV1 hq) (hV2 (hMap hq))).1, (hLamInv q (hV1 hq) (hV2 (hMap hq))).2⟩) hMap
      (fun U1 U2 r1 r2 r3 r4 hOU1 hU1 hOU2 hU2 h1 h1' h2 h2' h3 h3' h4 h4' hMχ hMΦ =>
        hT_inv U2 U1 r3 r4 r1 r2 hOU2 (hU2.trans hV1) hOU1 (hU1.trans hV2)
          h3 h3' h4 h4' h1 (h1'.trans hrZ2') h2 (h2'.trans hrTh2') hMχ hMΦ)
  have hMatched_balls : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (V1 V2 : Set H3ModQ) (q1 : H3ModQ),
      IsOpen V1 → V1 ⊆ Vs_l a b q0 hq0 → IsOpen V2 → V2 ⊆ Vt_l a b q0 hq0 →
      q1 ∈ V2 → χ a b q1 ∈ V1 →
      ∃ B1 B2 : Set H3ModQ,
        IsOpen B1 ∧ IsPreconnected B1 ∧ χ a b q1 ∈ B1 ∧ B1 ⊆ V1 ∧
        IsOpen B2 ∧ IsPreconnected B2 ∧ q1 ∈ B2 ∧ B2 ⊆ V2 ∧
        Set.MapsTo (χ a b) B2 B1 ∧ Set.MapsTo (χ b a) B1 B2 := by
    intro a b q0 hq0 V1 V2 q1 hOV1 hV1 hOV2 hV2 hq1V2 hχq1V1
    obtain ⟨hOVt0, _, _, _, _, _, _, _, _, _, _, _, _, _, hVt_ov, hVs_ov, _, _, _, _,
      hχC, hχInvC, _, _, _, _, _, _, _, _, _, _⟩ := hLoc a b q0 hq0
    have hχ_ca : ContinuousAt (χ a b) q1 := hχC.continuousAt (hOVt0.mem_nhds (hV2 hq1V2))
    obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.isOpen_iff.mp hOV2 q1 hq1V2
    obtain ⟨ε2, hε2_pos, hε2⟩ := Metric.eventually_nhds_iff.mp (hχ_ca.preimage_mem_nhds (hOV1.mem_nhds hχq1V1))
    let ε := min ε1 ε2
    have hε_pos : 0 < ε := lt_min hε1_pos hε2_pos
    let B2 : Set H3ModQ := Metric.ball q1 ε
    let B1 : Set H3ModQ := χ a b '' B2
    have hB2_sub : B2 ⊆ V2 := (Metric.ball_subset_ball (min_le_left _ _)).trans hε1
    have hB1_sub : B1 ⊆ V1 := by
      rintro _ ⟨q, hq, rfl⟩
      exact hε2 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
    have hB1_eq_pre : B1 = V1 ∩ χ b a ⁻¹' B2 := by
      ext p; constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hB1_sub ⟨q, hq, rfl⟩, by show χ b a (χ a b q) ∈ B2; rw [hχ_inv_pt a b q (hVt_ov q (hV2 (hB2_sub hq)))]; exact hq⟩
      · rintro ⟨hp1, hp2⟩
        exact ⟨χ b a p, hp2, hχ_inv_pt b a p (hVs_ov p (hV1 hp1))⟩
    have hOB1 : IsOpen B1 := by
      rw [hB1_eq_pre]; exact (hχInvC.mono hV1).isOpen_inter_preimage hOV1 Metric.isOpen_ball
    have hPreB1 : IsPreconnected B1 :=
      (convex_ball q1 ε).isPreconnected.image _ (hχC.mono (hB2_sub.trans hV2))
    refine ⟨B1, B2, hOB1, hPreB1, ⟨q1, Metric.mem_ball_self hε_pos, rfl⟩, hB1_sub,
      Metric.isOpen_ball, (convex_ball q1 ε).isPreconnected, Metric.mem_ball_self hε_pos, hB2_sub,
      fun q hq => ⟨q, hq, rfl⟩, fun p hp => ?_⟩
    rw [hB1_eq_pre] at hp; exact hp.2
  have hGlue_eq : ∀ (a b : Fin n1) (q0 : H3ModQ) (hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b)
      (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
      OpModOvPair O x a b W_src W_tgt → ((q0 0, q0 1), (1 : ℂ)) ∈ W_tgt →
      ∃ B1 B2 : Set H3ModQ,
        IsOpen B1 ∧ IsPreconnected B1 ∧ χ a b q0 ∈ B1 ∧ B1 ⊆ Vs_l a b q0 hq0 ∧ W_of B1 ⊆ W_src ∧
        IsOpen B2 ∧ IsPreconnected B2 ∧ q0 ∈ B2 ∧ B2 ⊆ Vt_l a b q0 hq0 ∧ W_of B2 ⊆ W_tgt ∧
        Set.MapsTo (χ a b) B2 B1 ∧ Set.MapsTo (χ b a) B1 B2 ∧
        ∀ d v, opModIsAnalytic d W_src v → opModEqOn (W_of B2) (tau a b v) (τ_l a b q0 hq0 v) := by
    intro a b q0 hq0 W_src W_tgt hOv hq0Wt
    obtain ⟨hOVt0, _, hq0Vt0, hOVs0, _, hχ0Vs0, hrZs0, _, hrThs0, _, hrZt0, _, hrTht0, _,
      hVt0_ov, _, _, _, _, _, _, _, _, _, _, _, _, _, hPr0, _, _, hInv0_all⟩ := hLoc a b q0 hq0
    have hχ0Ws : ((χ a b q0 0, χ a b q0 1), (1 : ℂ)) ∈ W_src := hOv.2.2.2.2.2.2 _ hq0Wt
    obtain ⟨εs, hεs_pos, hεs⟩ := hBall_in_W W_src _ hOv.1 hOv.2.1 hχ0Ws
    obtain ⟨εt, hεt_pos, hεt⟩ := hBall_in_W W_tgt _ hOv.2.2.2.1 hOv.2.2.2.2.1 hq0Wt
    have hεs_eq : (![χ a b q0 0, χ a b q0 1] : H3ModQ) = χ a b q0 := by ext m; fin_cases m <;> rfl
    have hεt_eq : (![q0 0, q0 1] : H3ModQ) = q0 := by ext m; fin_cases m <;> rfl
    rw [hεs_eq] at hεs; rw [hεt_eq] at hεt
    obtain ⟨B1, B2, hOB1, hPreB1, hχ0B1, hB1sub, hOB2, hPreB2, hq0B2, hB2sub, hM1, hM2⟩ :=
      hMatched_balls a b q0 hq0 (Vs_l a b q0 hq0 ∩ Metric.ball (χ a b q0) εs)
        (Vt_l a b q0 hq0 ∩ Metric.ball q0 εt) q0
        (hOVs0.inter Metric.isOpen_ball) Set.inter_subset_left
        (hOVt0.inter Metric.isOpen_ball) Set.inter_subset_left
        ⟨hq0Vt0, Metric.mem_ball_self hεt_pos⟩ ⟨hχ0Vs0, Metric.mem_ball_self hεs_pos⟩
    refine ⟨B1, B2, hOB1, hPreB1, hχ0B1, hB1sub.trans Set.inter_subset_left,
      (fun p hp => hεs ⟨(hB1sub hp.1).2, hp.2⟩),
      hOB2, hPreB2, hq0B2, hB2sub.trans Set.inter_subset_left,
      (fun p hp => hεt ⟨(hB2sub hp.1).2, hp.2⟩), hM1, hM2, fun d v hv k pt hpt => ?_⟩
    let q1 : H3ModQ := ![pt.1.1, pt.1.2]
    have hq1B2 : q1 ∈ B2 := hpt.1
    have hq1_ov : ((q1 0, q1 1), (1 : ℂ)) ∈ opModDomOv O x a b := hVt0_ov q1 (hB2sub hq1B2).1
    obtain ⟨hOVt1, _, hq1Vt1, hOVs1, _, hχ1Vs1, hrZs1, _, hrThs1, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPr1, _, _, _⟩ := hLoc a b q1 hq1_ov
    obtain ⟨C1, C2, hOC1, hPreC1, hχ1C1, hC1sub, hOC2, _, hq1C2, hC2sub, hMC1, hMC2⟩ :=
      hMatched_balls a b q0 hq0 (B1 ∩ Vs_l a b q1 hq1_ov) (B2 ∩ Vt_l a b q1 hq1_ov) q1
        (hOB1.inter hOVs1) (Set.inter_subset_left.trans (hB1sub.trans Set.inter_subset_left))
        (hOB2.inter hOVt1) (Set.inter_subset_left.trans (hB2sub.trans Set.inter_subset_left))
        ⟨hq1B2, hq1Vt1⟩ ⟨hM1 hq1B2, hχ1Vs1⟩
    let rZm := min (rZs_l a b q0 hq0) (rZs_l a b q1 hq1_ov)
    let rThm := min (rThs_l a b q0 hq0) (rThs_l a b q1 hq1_ov)
    have hC1_0 : C1 ⊆ Vs_l a b q0 hq0 := hC1sub.trans (Set.inter_subset_left.trans (hB1sub.trans Set.inter_subset_left))
    have hC2_0 : C2 ⊆ Vt_l a b q0 hq0 := hC2sub.trans (Set.inter_subset_left.trans (hB2sub.trans Set.inter_subset_left))
    have hSemi0 := hSemi_fwd a b q0 hq0 C1 C2 rZm rThm hOC1 hC1_0 hOC2 hC2_0
      (lt_min hrZs0 hrZs1) (min_le_left _ _) (lt_min hrThs0 hrThs1) (min_le_left _ _) hMC1
    have hSemi1 := hSemi_fwd a b q1 hq1_ov C1 C2 rZm rThm hOC1 (hC1sub.trans Set.inter_subset_right)
      hOC2 (hC2sub.trans Set.inter_subset_right)
      (lt_min hrZs0 hrZs1) (min_le_right _ _) (lt_min hrThs0 hrThs1) (min_le_right _ _) hMC1
    have hSemi0_inv := hSemi_inv a b q0 hq0 C1 C2 (rZt_l a b q0 hq0) (rTht_l a b q0 hq0)
      hOC1 hC1_0 hOC2 hC2_0 hrZt0 le_rfl hrTht0 le_rfl hMC2
    have hInv0 := hInv0_all C1 C2 hOC1 hC1_0 hOC2 hC2_0 hMC1 hMC2
    have hUniq := h4b2.2.1.2 C1 C2 rZm rThm (ψ a b) (τ_l a b q0 hq0) (τ_l a b q1 hq1_ov) (τInv_l a b q0 hq0)
      hOC1 hPreC1 ⟨χ a b q1, hχ1C1⟩ hOC2 (lt_min hrZs0 hrZs1) (lt_min hrThs0 hrThs1)
      hSemi0 hSemi1 hInv0.1 (fun d' w hw => ⟨hSemi0_inv.2.2.2.1 d' w hw, hInv0.2 d' w hw⟩)
      hSemi0_inv.1 hSemi0_inv.2.2.1
      ⟨(pt.1, 1), ⟨hq1C2, one_ne_zero⟩, by
        rw [hPr0 (pt.1, 1) ⟨hC2_0 hq1C2, one_ne_zero⟩]
        exact h4c1_rootTrans_ne_zero (O.modPatch a) (O.modPatch b) pt.1 hq1_ov.2.1 hq1_ov.2.2.1,
        by rw [hPr1 (pt.1, 1) ⟨(hC2sub hq1C2).2, one_ne_zero⟩, hPr0 (pt.1, 1) ⟨hC2_0 hq1C2, one_ne_zero⟩]⟩
    have hvC1 : opModIsAnalytic d (W_of C1) v :=
      h4c1_opModIsAnalytic_mono (hWof_open C1 hOC1) (hWof_conic C1)
        (fun p hp => hεs ⟨(hB1sub (hC1sub hp.1).1).2, hp.2⟩) hv
    have hEq_pt := hUniq d v hvC1 k pt ⟨hq1C2, hpt.2⟩
    have hq1_pt : ((pt.1.1, pt.1.2), (1 : ℂ)) ∈ opModDomOv O x a b := hq1_ov
    dsimp only [tau]; rw [dite_eq_left hq1_pt]; exact hEq_pt
  -- Helper: clause (1) of tauMod (congruence, additivity, smul, analyticity)
  have hClause1 : ∀ a b W_src W_tgt, OpModOvPair O x a b W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (tau a b m1) (tau a b m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (tau a b (opModAdd m1 m2)) (opModAdd (tau a b m1) (tau a b m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (tau a b (opModSmul c v)) (opModSmul c (tau a b v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (tau a b v)) := by
    intro a b W_src W_tgt hOv
    have hAtPt : ∀ pt ∈ W_tgt, ∃ q0 : H3ModQ, ∃ hq0 : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b,
        ∃ B1 B2 : Set H3ModQ,
          IsOpen B1 ∧ B1 ⊆ Vs_l a b q0 hq0 ∧ W_of B1 ⊆ W_src ∧
          IsOpen B2 ∧ B2 ⊆ Vt_l a b q0 hq0 ∧ W_of B2 ⊆ W_tgt ∧ pt ∈ W_of B2 ∧
          Set.MapsTo (χ a b) B2 B1 ∧
          (∀ d v, opModIsAnalytic d W_src v → opModEqOn (W_of B2) (tau a b v) (τ_l a b q0 hq0 v)) := by
      intro pt hpt
      have hpt1 : (pt.1, (1 : ℂ)) ∈ W_tgt := by
        have h := (hOv.2.2.2.2.1 pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hOv.2.2.2.2.1 pt hpt).1)
        rwa [inv_mul_cancel₀ (hOv.2.2.2.2.1 pt hpt).1] at h
      have hq0 : ((![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1), (1 : ℂ)) ∈ opModDomOv O x a b :=
        hOv.2.2.2.2.2.1 hpt1
      obtain ⟨B1, B2, hOB1, _, _, hB1s, hWB1, hOB2, _, hq0B2, hB2t, hWB2, hM1, _, hG⟩ :=
        hGlue_eq a b ![pt.1.1, pt.1.2] hq0 W_src W_tgt hOv hpt1
      exact ⟨![pt.1.1, pt.1.2], hq0, B1, B2, hOB1, hB1s, hWB1, hOB2, hB2t, hWB2, ⟨hq0B2, (hOv.2.2.2.2.1 pt hpt).1⟩, hM1, hG⟩
    refine ⟨fun d m1 m2 hm1 hm2 heq k pt hpt => ?_, fun d m1 m2 hm1 hm2 k pt hpt => ?_,
      fun d c v hv k pt hpt => ?_, fun d v hv => h4c1_opModIsAnalytic_of_local hOv.2.2.2.1 hOv.2.2.2.2.1 fun pt hpt => ?_⟩
    · obtain ⟨q0, hq0, B1, B2, hOB1, hB1s, hWB1, hOB2, hB2t, _, hpt2, hM1, hG⟩ := hAtPt pt hpt
      obtain ⟨_, _, _, _, _, _, hrZs0, _, hrThs0, _⟩ := hLoc a b q0 hq0
      have hS := hSemi_fwd a b q0 hq0 B1 B2 _ _ hOB1 hB1s hOB2 hB2t hrZs0 le_rfl hrThs0 le_rfl hM1
      rw [hG d m1 hm1 k pt hpt2, hG d m2 hm2 k pt hpt2]
      exact hS.1 d m1 m2 (h4c1_opModIsAnalytic_mono (hWof_open B1 hOB1) (hWof_conic B1) hWB1 hm1)
        (h4c1_opModIsAnalytic_mono (hWof_open B1 hOB1) (hWof_conic B1) hWB1 hm2) (fun k' p hp => heq k' p (hWB1 hp)) k pt hpt2
    · obtain ⟨q0, hq0, B1, B2, hOB1, hB1s, hWB1, hOB2, hB2t, _, hpt2, hM1, hG⟩ := hAtPt pt hpt
      obtain ⟨_, _, _, _, _, _, hrZs0, _, hrThs0, _⟩ := hLoc a b q0 hq0
      have hS := hSemi_fwd a b q0 hq0 B1 B2 _ _ hOB1 hB1s hOB2 hB2t hrZs0 le_rfl hrThs0 le_rfl hM1
      dsimp only [opModAdd]
      rw [hG d (opModAdd m1 m2) (h4c1_opModIsAnalytic_add hm1 hm2) k pt hpt2, hG d m1 hm1 k pt hpt2, hG d m2 hm2 k pt hpt2]
      exact hS.2.1 d m1 m2 (h4c1_opModIsAnalytic_mono (hWof_open B1 hOB1) (hWof_conic B1) hWB1 hm1)
        (h4c1_opModIsAnalytic_mono (hWof_open B1 hOB1) (hWof_conic B1) hWB1 hm2) k pt hpt2
    · obtain ⟨q0, hq0, B1, B2, hOB1, hB1s, hWB1, hOB2, hB2t, _, hpt2, hM1, hG⟩ := hAtPt pt hpt
      obtain ⟨_, _, _, _, _, _, hrZs0, _, hrThs0, _⟩ := hLoc a b q0 hq0
      have hS := hSemi_fwd a b q0 hq0 B1 B2 _ _ hOB1 hB1s hOB2 hB2t hrZs0 le_rfl hrThs0 le_rfl hM1
      dsimp only [opModSmul]
      rw [hG d (opModSmul c v) (h4c1_opModIsAnalytic_smul hv) k pt hpt2, hG d v hv k pt hpt2]
      exact hS.2.2.1 d c v (h4c1_opModIsAnalytic_mono (hWof_open B1 hOB1) (hWof_conic B1) hWB1 hv) k pt hpt2
    · obtain ⟨q0, hq0, B1, B2, hOB1, hB1s, hWB1, hOB2, hB2t, hWB2, hpt2, hM1, hG⟩ := hAtPt pt hpt
      obtain ⟨_, _, _, _, _, _, hrZs0, _, hrThs0, _⟩ := hLoc a b q0 hq0
      have hS := hSemi_fwd a b q0 hq0 B1 B2 _ _ hOB1 hB1s hOB2 hB2t hrZs0 le_rfl hrThs0 le_rfl hM1
      have hA := hS.2.2.2.1 d v (h4c1_opModIsAnalytic_mono (hWof_open B1 hOB1) (hWof_conic B1) hWB1 hv)
      exact ⟨W_of B2, hpt2, hWB2, h4c1_opModIsAnalytic_congr hA (fun k p hp => (hG d v hv k p hp).symm)⟩
  -- Key inverse identification: `tau b a` is literally the two-sided inverse of `tau a b`!
  have hInv_id : ∀ (a b : Fin n1) (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
      OpModOvPair O x a b W_src W_tgt → OpModOvPair O x b a W_tgt W_src →
      ∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (tau b a (tau a b v)) v := by
    intro a b W_src W_tgt hOv_ab hOv_ba d v hv k pt hpt
    have hpt1 : (pt.1, (1 : ℂ)) ∈ W_src := by
      have h := (hOv_ab.2.1 pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hOv_ab.2.1 pt hpt).1)
      rwa [inv_mul_cancel₀ (hOv_ab.2.1 pt hpt).1] at h
    let p0 : H3ModQ := ![pt.1.1, pt.1.2]
    have hp0_ov : ((p0 0, p0 1), (1 : ℂ)) ∈ opModDomOv O x b a := hOv_ba.2.2.2.2.2.1 hpt1
    let q0 : H3ModQ := χ b a p0
    have hq0_Wt : ((q0 0, q0 1), (1 : ℂ)) ∈ W_tgt := hOv_ba.2.2.2.2.2.2 _ hpt1
    have hq0_ov : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b := hOv_ab.2.2.2.2.2.1 hq0_Wt
    have hχq0_eq : χ a b q0 = p0 := hχ_inv_pt b a p0 hp0_ov
    obtain ⟨B1, B2, hOB1, hPreB1, hχ0B1, hB1s, hWB1, hOB2, _, hq0B2, hB2t, hWB2, hM1, hM2, hGab⟩ :=
      hGlue_eq a b q0 hq0_ov W_src W_tgt hOv_ab hq0_Wt
    obtain ⟨B2', B1', hOB2', _, _, hB2's, hWB2', hOB1', _, hp0B1', hB1't, hWB1', hM1', _, hGba⟩ :=
      hGlue_eq b a p0 hp0_ov W_tgt W_src hOv_ba hpt1
    obtain ⟨C1, C2, hOC1, hPreC1, hp0C1, hC1sub, hOC2, hPreC2, hq0C2, hC2sub, hMC1, hMC2⟩ :=
      hMatched_balls a b q0 hq0_ov (B1 ∩ B1') (B2 ∩ B2') q0
        (hOB1.inter hOB1') (Set.inter_subset_left.trans hB1s)
        (hOB2.inter hOB2') (Set.inter_subset_left.trans hB2t)
        ⟨hq0B2, hM1' hp0B1'⟩
        ⟨hχ0B1, by rw [hχq0_eq]; exact hp0B1'⟩
    have hC1_ab : C1 ⊆ Vs_l a b q0 hq0_ov := hC1sub.trans (Set.inter_subset_left.trans hB1s)
    have hC2_ab : C2 ⊆ Vt_l a b q0 hq0_ov := hC2sub.trans (Set.inter_subset_left.trans hB2t)
    have hC1_ba : C1 ⊆ Vt_l b a p0 hp0_ov := hC1sub.trans (Set.inter_subset_right.trans hB1't)
    have hC2_ba : C2 ⊆ Vs_l b a p0 hp0_ov := hC2sub.trans (Set.inter_subset_right.trans hB2's)
    obtain ⟨_, _, _, _, _, _, hrZs_ab, _, hrThs_ab, _, hrZt_ab, _, hrTht_ab, _,
      _, _, _, _, _, hψSh_ab, _, _, hΦC_ab, _, hΦH_ab, _, hLam_ab, _, hPr_ab, _, _, hInv_ab⟩ := hLoc a b q0 hq0_ov
    obtain ⟨_, _, _, _, _, _, hrZs_ba, _, hrThs_ba, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPr_ba, _, _, _⟩ := hLoc b a p0 hp0_ov
    let rZm := min (rZt_l a b q0 hq0_ov) (rZs_l b a p0 hp0_ov)
    let rThm := min (rTht_l a b q0 hq0_ov) (rThs_l b a p0 hp0_ov)
    have hrZm_pos : 0 < rZm := lt_min hrZt_ab hrZs_ba
    have hrThm_pos : 0 < rThm := lt_min hrTht_ab hrThs_ba
    have hS_ab_inv := hSemi_inv a b q0 hq0_ov C1 C2 rZm rThm hOC1 hC1_ab hOC2 hC2_ab hrZm_pos (min_le_left _ _) hrThm_pos (min_le_left _ _) hMC2
    have hS_ba_fwd := hSemi_fwd b a p0 hp0_ov C2 C1 rZm rThm hOC2 hC2_ba hOC1 hC1_ba hrZm_pos (min_le_right _ _) hrThm_pos (min_le_right _ _) hMC2
    have hS_ab_fwd := hSemi_fwd a b q0 hq0_ov C1 C2 (rZs_l a b q0 hq0_ov) (rThs_l a b q0 hq0_ov) hOC1 hC1_ab hOC2 hC2_ab hrZs_ab le_rfl hrThs_ab le_rfl hMC1
    have hInv_c := hInv_ab C1 C2 hOC1 hC1_ab hOC2 hC2_ab hMC1 hMC2
    -- Compute principal symbol of τInv_l a b q0 opModGen0 at (p0, 1) using h4c1_semi_principal on τ_l a b q0!
    have hGen_C2 : opModIsAnalytic 0 (W_of C2) opModGen0 := h4c1_opModGen0_analytic (hWof_open C2 hOC2) (hWof_conic C2)
    have hInvGen_ana : opModIsAnalytic 0 (W_of C1) (τInv_l a b q0 hq0_ov opModGen0) := hS_ab_inv.2.2.2.1 0 opModGen0 hGen_C2
    -- Shrink small ball U2 ∋ q0 inside C2 so Φ a b maps h3Tube U2 rZ2 rTh2 into h3Tube C1 hrZs_ab hrThs_ab
    have hPr_inv : opModPrincipal 0 (τInv_l a b q0 hq0_ov opModGen0) (p0 0, p0 1) 1 =
        h4P1RootTrans (O.modPatch b) (O.modPatch a) (p0 0, p0 1) := by
      let pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
      have hΦ_pt0 : Φ a b pt0 ∈ h3Tube C1 (rZs_l a b q0 hq0_ov) (rThs_l a b q0 hq0_ov) := by
        have hL := (hLam_ab q0 (hC2_ab hq0C2)).2
        rw [show Φ a b pt0 = _ from hL]
        refine ⟨(hLam_ab q0 (hC2_ab hq0C2)).1, ?_, by simp [hrZs_ab], by simp [hrThs_ab], by simp [hrThs_ab]⟩
        have : h3BaseQ (![0, χ a b q0 0, χ a b q0 1], ![lam_l a b q0 hq0_ov q0, 0, 0]) = χ a b q0 := by ext m; fin_cases m <;> rfl
        rw [this]; exact hp0C1
      have hΦ_ca : ContinuousAt (Φ a b) pt0 := hΦC_ab.continuousAt
        (Filter.mem_of_superset
          ((h4c1_h3Tube_open_conic hOC2 hrZt_ab hrTht_ab).1.mem_nhds
            ⟨one_ne_zero, by have : h3BaseQ pt0 = q0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact hq0C2,
             by simp [pt0, hrZt_ab], by simp [pt0, hrTht_ab], by simp [pt0, hrTht_ab]⟩)
          (fun w hw => ⟨hw.1, hC2_ab hw.2.1, hw.2.2⟩))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hΦ_ca.preimage_mem_nhds ((h4c1_h3Tube_open_conic hOC1 hrZs_ab hrThs_ab).1.mem_nhds hΦ_pt0))
      obtain ⟨ε2, hε2_pos, hε2⟩ := Metric.isOpen_iff.mp hOC2 q0 hq0C2
      let ε := min ε2 (δ / 2); let rZ2 := min (rZt_l a b q0 hq0_ov) (δ / 2); let rTh2 := min (rTht_l a b q0 hq0_ov) (δ / 2)
      let U2 := Metric.ball q0 ε
      have hU2_sub : U2 ⊆ C2 := (Metric.ball_subset_ball (min_le_left _ _)).trans hε2
      have hMap_U2 : Set.MapsTo (Φ a b) (h3Tube U2 rZ2 rTh2) (h3Tube C1 (rZs_l a b q0 hq0_ov) (rThs_l a b q0 hq0_ov)) := by
        intro w hw; have hp0 := hw.1
        have hwBig : w ∈ h3Tube (Vt_l a b q0 hq0_ov) (rZt_l a b q0 hq0_ov) (rTht_l a b q0 hq0_ov) :=
          ⟨hw.1, hC2_ab (hU2_sub hw.2.1), lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
           lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
        let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
        have hdist : dist wn pt0 < δ := by
          rw [Prod.dist_eq]; refine max_lt ?_ ?_
          · rw [dist_pi_lt_iff hδ_pos]; intro m; fin_cases m
            · simpa [wn, pt0, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · exact ((dist_le_pi_dist (h3BaseQ w) q0 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · exact ((dist_le_pi_dist (h3BaseQ w) q0 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · rw [dist_pi_lt_iff hδ_pos]; intro m; fin_cases m
            · simp [wn, pt0, inv_mul_cancel₀ hp0, hδ_pos]
            · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh2 := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
              simpa [wn, pt0, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh2 := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
              simpa [wn, pt0, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        have hMem := hδ hdist
        have hH := hΦH_ab w hwBig (w.2 0)⁻¹ (inv_ne_zero hp0)
        dsimp only [wn, Φ] at hMem hH ⊢; rw [hH] at hMem
        have hC := (h4c1_h3Tube_open_conic hOC1 hrZs_ab hrThs_ab).2.1 _ hMem (w.2 0) hp0
        simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC
      have hψ_loc := hψSh_ab (h3Tube C1 (rZs_l a b q0 hq0_ov) (rThs_l a b q0 hq0_ov)) (h3Tube U2 rZ2 rTh2)
        (h4c1_h3Tube_open_conic hOC1 hrZs_ab hrThs_ab).1 (h4c1_h3Tube_open_conic hOC1 hrZs_ab hrThs_ab).2.1
        (fun w hw => ⟨hw.1, hC1_ab hw.2.1, hw.2.2⟩)
        (h4c1_h3Tube_open_conic Metric.isOpen_ball (lt_min hrZt_ab (half_pos hδ_pos)) (lt_min hrTht_ab (half_pos hδ_pos))).1
        (h4c1_h3Tube_open_conic Metric.isOpen_ball (lt_min hrZt_ab (half_pos hδ_pos)) (lt_min hrTht_ab (half_pos hδ_pos))).2.1
        (fun w hw => ⟨hw.1, hC2_ab (hU2_sub hw.2.1), lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
          lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩) hMap_U2
      have hS_U2 := hSemi_fwd a b q0 hq0_ov C1 U2 (rZs_l a b q0 hq0_ov) (rThs_l a b q0 hq0_ov)
        hOC1 hC1_ab Metric.isOpen_ball (hU2_sub.trans hC2_ab) hrZs_ab le_rfl hrThs_ab le_rfl (fun q hq => hMC1 (hU2_sub hq))
      have hPr := h4c1c1.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hOC1 Metric.isOpen_ball hrZs_ab hrThs_ab
        (lt_min hrZt_ab (half_pos hδ_pos)) (lt_min hrTht_ab (half_pos hδ_pos))
        (fun q hq => hMC1 (hU2_sub hq)) hMap_U2 (fun q hq => (hLam_ab q (hC2_ab (hU2_sub hq))).2) hψ_loc hS_U2 _ hInvGen_ana
        ((q0 0, q0 1), 1) ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact Metric.mem_ball_self (lt_min hε2_pos (half_pos hδ_pos)), one_ne_zero⟩
      have hLhs := hInv_c.2 0 opModGen0 hGen_C2 0 ((q0 0, q0 1), 1) ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact hq0C2, one_ne_zero⟩
      have hPr0_q0 := hPr_ab ((q0 0, q0 1), 1) ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact hC2_ab hq0C2, one_ne_zero⟩
      have hq0_eq : (![q0 0, q0 1] : H3ModQ) = q0 := by ext m; fin_cases m <;> rfl
      rw [hq0_eq, hχq0_eq] at hPr
      dsimp only [opModPrincipal] at hPr hPr0_q0 ⊢
      rw [hLhs, hPr0_q0] at hPr
      have hGen1 : opModGen0 0 (q0 0, q0 1) 1 = 1 := rfl
      rw [hGen1] at hPr
      have hCoc := h4c1_rootTrans_cocycle (O.modPatch b) (O.modPatch a) (O.modPatch b) (p0 0, p0 1)
        hp0_ov.2.1 hp0_ov.2.2.1 (fun h => absurd rfl h) (fun h => absurd rfl h)
      rw [h4c1_rootTrans_self] at hCoc
      have hq0_coord : p1p1Coord (O.modPatch b) (O.modPatch a) (p0 0, p0 1) = (q0 0, q0 1) := rfl
      rw [hq0_coord] at hCoc
      have hne := h4c1_rootTrans_ne_zero (O.modPatch a) (O.modPatch b) (q0 0, q0 1) hq0_ov.2.1 hq0_ov.2.2.1
      exact mul_right_cancel₀ hne (hPr.symm.trans hCoc.symm)
    -- Now compare τInv_l a b q0 and τ_l b a p0 on (W_of C2, W_of C1) by T_h_4b2 Part (2.2)!
    have hUniq := h4b2.2.1.2 C2 C1 rZm rThm (ψ b a) (τInv_l a b q0 hq0_ov) (τ_l b a p0 hp0_ov) (τ_l a b q0 hq0_ov)
      hOC2 hPreC2 ⟨q0, hq0C2⟩ hOC1 hrZm_pos hrThm_pos hS_ab_inv hS_ba_fwd
      hInv_c.2 (fun d' w hw => ⟨hS_ab_fwd.2.2.2.1 d' w hw, hInv_c.1 d' w hw⟩)
      hS_ab_fwd.1 hS_ab_fwd.2.2.1
      ⟨((p0 0, p0 1), 1), ⟨by have : (![p0 0, p0 1] : H3ModQ) = p0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact (by rwa [hχq0_eq] at hp0C1), one_ne_zero⟩, by
        rw [hPr_inv]; exact h4c1_rootTrans_ne_zero (O.modPatch b) (O.modPatch a) (p0 0, p0 1) hp0_ov.2.1 hp0_ov.2.2.1,
        by rw [hPr_inv, hPr_ba ((p0 0, p0 1), 1) ⟨by have : (![p0 0, p0 1] : H3ModQ) = p0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact hC1_ba (by rwa [hχq0_eq] at hp0C1), one_ne_zero⟩]⟩
    have hvC1 : opModIsAnalytic d (W_of C1) v :=
      h4c1_opModIsAnalytic_mono (hWof_open C1 hOC1) (hWof_conic C1) (fun p hp => hWB1 ⟨(hC1sub hp.1).1, hp.2⟩) hv
    have hTauv_Wt : opModIsAnalytic d W_tgt (tau a b v) := (hClause1 a b W_src W_tgt hOv_ab).2.2.2 d v hv
    have hTauv_C2 : opModIsAnalytic d (W_of C2) (tau a b v) :=
      h4c1_opModIsAnalytic_mono (hWof_open C2 hOC2) (hWof_conic C2) (fun p hp => hWB2 ⟨(hC2sub hp.1).1, hp.2⟩) hTauv_Wt
    have hptC1 : pt ∈ W_of C1 := ⟨by show p0 ∈ C1; rwa [hχq0_eq] at hp0C1, (hOv_ab.2.1 pt hpt).1⟩
    rw [hGba d (tau a b v) hTauv_Wt k pt ⟨(hC1sub hptC1.1).2, hptC1.2⟩, hUniq d (tau a b v) hTauv_C2 k pt hptC1]
    have hCong := hS_ab_inv.1 d (tau a b v) (τ_l a b q0 hq0_ov v) hTauv_C2 (hS_ab_fwd.2.2.2.1 d v hvC1)
      (fun k' p hp => hGab d v hv k' p ⟨(hC2sub hp.1).1, hp.2⟩) k pt hptC1
    exact hCong.trans (hInv_c.1 d v hvC1 k pt hptC1)
  refine ⟨tau, hClause1, fun a b => ⟨tau b a, fun W_src W_tgt hOv_ab hOv_ba => by
      have hC := hClause1 b a W_tgt W_src hOv_ba
      exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hInv_id a b W_src W_tgt hOv_ab hOv_ba,
        hInv_id b a W_tgt W_src hOv_ba hOv_ab⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact h4c1_part1_glue_tau_semi h4c1c1 O x hPhi_sheaf V_st rZ_st rTh_st φ_st φInv_st straight straightInv hModAct_eq hSt Vt_l Vs_l rZs_l rThs_l rZt_l rTht_l lam_l τ_l τInv_l hLoc tau hSemi_fwd hMatched_balls hGlue_eq hClause1
  · -- Diagonal: tau a a v = v
    intro a W d v hOv hv k pt hpt
    have hpt1 : (pt.1, (1 : ℂ)) ∈ W := by
      have h := (hOv.2.1 pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hOv.2.1 pt hpt).1)
      rwa [inv_mul_cancel₀ (hOv.2.1 pt hpt).1] at h
    let q0 : H3ModQ := ![pt.1.1, pt.1.2]
    have hq0_ov : ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a a := hOv.2.2.2.2.2.1 hpt1
    obtain ⟨B1, B2, hOB1, _, _, hB1s, hWB1, hOB2, _, hq0B2, hB2t, hWB2, hM1, _, hGaa⟩ :=
      hGlue_eq a a q0 hq0_ov W W hOv hpt1
    obtain ⟨_, _, _, _, _, _, hrZs0, hrZs0_st, hrThs0, hrThs0_st, hrZt0, hrZt0_st, hrTht0, hrTht0_st,
      _, _, _, hφa_O, _, _, _, _, _, _, _, _, _, _, hPr0, _, _, _⟩ := hLoc a a q0 hq0_ov
    have hSta := hSt a
    have hχaa : ∀ q, χ a a q = q := fun q => by ext m; fin_cases m <;> simp [χ, p1p1Coord, p1FactorCoord]
    obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp (hOB1.inter hOB2) q0 ⟨by rw [← hχaa q0]; exact hM1 hq0B2, hq0B2⟩
    let B := Metric.ball q0 ε
    have hB_s : B ⊆ Vs_l a a q0 hq0_ov := fun q hq => hB1s (hε hq).1
    have hB_t : B ⊆ Vt_l a a q0 hq0_ov := fun q hq => hB2t (hε hq).2
    let rZm := min (rZs_l a a q0 hq0_ov) (rZt_l a a q0 hq0_ov)
    let rThm := min (rThs_l a a q0 hq0_ov) (rTht_l a a q0 hq0_ov)
    have hrZm_pos : 0 < rZm := lt_min hrZs0 hrZt0
    have hrThm_pos : 0 < rThm := lt_min hrThs0 hrTht0
    have hS_aa := hSemi_fwd a a q0 hq0_ov B B rZm rThm Metric.isOpen_ball hB_s Metric.isOpen_ball hB_t
      hrZm_pos (min_le_left _ _) hrThm_pos (min_le_left _ _) (fun q hq => by rwa [hχaa])
    -- Check ψ a a P = P on h3Tube B rZm rThm (since phiOp a a = id and straight a ∘ straightInv a = id!)
    have hTB := h4c1_h3Tube_open_conic (V := B) (Metric.isOpen_ball (x := q0) (ε := ε)) hrZm_pos hrThm_pos
    have hTB_st : h3Tube B rZm rThm ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) := fun w hw => by
      have hq_eq : (![h3BaseQ w 0, h3BaseQ w 1] : H3ModQ) = h3BaseQ w := by ext n; fin_cases n <;> rfl
      have h := hSta.2.2.2.1 (h3BaseQ w 0, h3BaseQ w 1)
        ((hModDom_eq a _ 1).mp (hOv.2.2.1 (hWB1 ⟨by rw [hq_eq]; exact (hε hw.2.1).1, one_ne_zero⟩)).1).2
      exact ⟨hw.1, by rwa [hq_eq] at h,
        lt_of_lt_of_le hw.2.2.1 ((min_le_left _ _).trans hrZs0_st),
        lt_of_lt_of_le hw.2.2.2.1 ((min_le_left _ _).trans hrThs0_st),
        lt_of_lt_of_le hw.2.2.2.2 ((min_le_left _ _).trans hrThs0_st)⟩
    have hψ_id : ∀ m P, f1ZIsAnalytic m (h3Tube B rZm rThm) P → f1ZEqOn (h3Tube B rZm rThm) (ψ a a P) P := by
      intro m P hP
      let W_a := φInv_st a ⁻¹' h3Tube B rZm rThm ∩ O.UOp a
      have hU_open : IsOpen (O.UOp a) := by
        rw [hUOp_eq]; exact h4c1_phaseToContact_continuousOn.isOpen_inter_preimage
          (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) (hAt.1 a)
      have hWa_open : IsOpen W_a :=
        (hSta.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage hU_open hTB.1) |> fun h => by rwa [Set.inter_comm] at h
      have hWa_conic : f1IsConic W_a := fun w hw c hc =>
        ⟨by show φInv_st a (w.1, c • w.2) ∈ h3Tube B rZm rThm
            rw [hSta.2.2.2.2.2.2.2.2.2.2.1 w hw.2 c hc]; exact hTB.2.1 _ hw.1 c hc,
         by have hw2 := hw.2; rw [hUOp_eq] at hw2 ⊢; exact ⟨mul_ne_zero hc hw2.1, by rw [h4c1_phaseToContact_conic hc]; exact hw2.2⟩⟩
      have hMap_TB_Wa : Set.MapsTo (φ_st a) (h3Tube B rZm rThm) W_a := fun q hq =>
        ⟨by show φInv_st a (φ_st a q) ∈ h3Tube B rZm rThm; rw [(hSta.2.2.2.2.2.2.2.1 q (hTB_st hq)).2]; exact hq,
         by have h := hφa_O ⟨hq.1, hB_t hq.2.1, lt_of_lt_of_le hq.2.2.1 (min_le_right _ _),
              lt_of_lt_of_le hq.2.2.2.1 (min_le_right _ _), lt_of_lt_of_le hq.2.2.2.2 (min_le_right _ _)⟩
            rw [hUOp_eq]; rw [hOOp_eq] at h; exact ⟨h.1, (hAt.2.1 a a).2 h.2⟩⟩
      dsimp only [ψ]; rw [hPhi_id a]
      exact hSta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h3Tube B rZm rThm) W_a (h3Tube B rZm rThm)
        hTB.1 hTB.2.1 hTB_st hWa_open hWa_conic (fun _ h => h.2) hTB.1 hTB.2.1 Subset.rfl (fun _ h => h.1) hMap_TB_Wa m P hP
    have hLaws := h4c1c1.1 _ _ _ _ Metric.isOpen_ball hrZm_pos hrThm_pos
      (hWof_open B Metric.isOpen_ball) (hWof_conic B) (fun p hp => ⟨hp.2, hp.1⟩)
    have hS_id : h4IsOpModSemiOn (h3Tube B rZm rThm) (W_of B) (W_of B) h4GermStdModAct h4GermStdModAct (ψ a a) id :=
      ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ h => h,
       fun m d' P w hP hw => by
         have hψP : f1ZIsAnalytic m (h3Tube B rZm rThm) (ψ a a P) := by
           have hEq := hψ_id m P hP
           refine ⟨fun d'' hd'' q hq => by rw [hEq d'' q hq]; exact hP.1 d'' hd'' q hq,
             hP.2.1, hP.2.2.1, fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
               (Filter.eventuallyEq_iff_exists_mem.mpr ⟨h3Tube B rZm rThm, hTB.1.mem_nhds hq,
                 fun z hz => by dsimp only [f1Piece, f1ToDrop]; exact (hEq _ z hz).symm⟩),
               fun q hq c hc => by dsimp only [f1Piece, f1ToDrop]; rw [hEq _ _ (hP.2.2.1 q hq c hc), hEq _ q hq]; exact (hP.2.2.2.1 r).2 q hq c hc⟩,
             fun K hK hKsub => by
               obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKsub
               exact ⟨M, A, hM, hA, fun r q hq => by dsimp only [f1ToDrop]; rw [hEq _ q (hKsub hq)]; exact hG r q hq⟩⟩
         exact fun k' p hp => (hLaws.1 m d' P (ψ a a P) w w hP hψP hw hw (fun d'' q hq => (hψ_id m P hP d'' q hq).symm) (fun _ _ _ => rfl) k' p hp)⟩
    have hUniq := h4b2.2.1.2 B B rZm rThm (ψ a a) id (τ_l a a q0 hq0_ov) id
      Metric.isOpen_ball (convex_ball _ _).isPreconnected ⟨q0, Metric.mem_ball_self hε_pos⟩
      Metric.isOpen_ball hrZm_pos hrThm_pos hS_id hS_aa
      (fun _ _ _ _ _ _ => rfl) (fun _ _ h => ⟨h, fun _ _ _ => rfl⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => rfl)
      ⟨((q0 0, q0 1), 1), ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact Metric.mem_ball_self hε_pos, one_ne_zero⟩,
        by simp [opModPrincipal, opModGen0],
        by rw [hPr0 ((q0 0, q0 1), 1) ⟨by have : (![q0 0, q0 1] : H3ModQ) = q0 := (by ext n; fin_cases n <;> rfl); rw [this]; exact hB_t (Metric.mem_ball_self hε_pos), one_ne_zero⟩,
          h4c1_rootTrans_self]; rfl⟩
    have hvB := h4c1_opModIsAnalytic_mono (hWof_open B Metric.isOpen_ball) (hWof_conic B) (fun p hp => hWB1 ⟨(hε hp.1).1, hp.2⟩) hv
    rw [hGaa d v hv k pt ⟨(hε (Metric.mem_ball_self hε_pos)).2, (hOv.2.1 pt hpt).1⟩]
    exact hUniq d v hvB k pt ⟨Metric.mem_ball_self hε_pos, (hOv.2.1 pt hpt).1⟩
  · exact h4c1_part1_glue_tau_triple hF1 h4b2 h4c1c1 O x hC1 hUOp_eq hOOp_eq hO3Op_eq hModDom_eq hPhi_sheaf hCOp_ana hCOp_conj V_st rZ_st rTh_st φ_st φInv_st straight straightInv hModAct_eq hSt Vt_l Vs_l rZs_l rThs_l rZt_l rTht_l lam_l τ_l τInv_l hLoc tau hSemi_fwd hSemi_inv hMatched_balls hGlue_eq hClause1
  · -- Principal symbol of tau a b opModGen0 on opModDomOv O x a b
    intro a b q t hqt
    have hq1 : ((q.1, q.2), (1 : ℂ)) ∈ opModDomOv O x a b := by
      refine ⟨(hModDom_eq a q 1).mpr ⟨one_ne_zero, hqt.2.2.2.1⟩, hqt.2.1, hqt.2.2.1, hqt.2.2.2.1, hqt.2.2.2.2.1, ?_,
        (hModDom_eq b _ 1).mpr ⟨one_ne_zero, ((hModDom_eq b _ t).mp hqt.2.2.2.2.2.2).2⟩⟩
      have hm := hqt.2.2.2.2.2.1; rw [hOOp_eq] at hm ⊢
      have ht_ne : t ≠ 0 := ((hModDom_eq a q t).mp hqt.1).1
      exact ⟨h4c1_contactToPhase_in_sector _ one_ne_zero,
        by rw [h4c1_phaseToContact_contactToPhase _ one_ne_zero]; simpa only [h4c1_phaseToContact_contactToPhase _ ht_ne] using hm.2⟩
    have ht_ne : t ≠ 0 := ((hModDom_eq a q t).mp hqt.1).1
    obtain ⟨_, _, hqVt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPr, _, _, _⟩ :=
      hLoc a b ![q.1, q.2] hq1
    dsimp only [opModPrincipal, tau]; rw [dite_eq_left hq1, hRoot_eq a b q]
    exact hPr (q, t) ⟨hqVt, ht_ne⟩

/-- Step 5C: `OpHasSymbolAndRootMargins` for `Q_C` (Gevrey-1 from `f1IsLocalOpMap` + compact
root bounds via `IsHoloAtlas` separated graph closure on closed balls). -/


theorem S_h_4c1c_tau_gluing_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (h4c1c1 : T_h_4c1c1_local_tau_v1) :
    T_h_4c1c_tau_gluing_v1 :=
  ⟨fun _ _ _ _ hOV hrZ hrTh hOW hCW hWV =>
     h4c1c1.1 _ _ _ _ hOV hrZ hrTh hOW hCW hWV,
   fun _ _ O x _ V_st rZ_st rTh_st φ_st φInv_st straight straightInv
     hC1 hDarb1 hOWx hxWx hQ_hol hSky_x hUOp_eq hOOp_eq hO3Op_eq hModDom_eq
     hPhi_sheaf hPhi_id hPhi_inv hCOp_ana hCOp_conj hModAct_eq hRoot_eq hSt =>
     h4c1_part1_glue_tau hF1 h4b2 h4c1c1 O x hC1 hDarb1 hOWx hxWx hQ_hol hSky_x
       hUOp_eq hOOp_eq hO3Op_eq hModDom_eq hPhi_sheaf hPhi_id hPhi_inv hCOp_ana hCOp_conj
       V_st rZ_st rTh_st φ_st φInv_st straight straightInv hModAct_eq hRoot_eq hSt⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
