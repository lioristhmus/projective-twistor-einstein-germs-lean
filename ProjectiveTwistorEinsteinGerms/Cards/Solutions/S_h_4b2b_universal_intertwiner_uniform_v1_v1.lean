module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b1_norm_gen_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b1_norm_gen_v1
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solution Card: Appendix H.4 Block B2b (`S_h_4b2b_universal_intertwiner_uniform_v1_v1`)

Proves `T_h_4b2b_universal_intertwiner_uniform_v1` (verbatim `T_h_4b2` Part (2a)) by thin assembly
from `T_h_4b2a_linear_and_sheaf_mod_v1` and `T_h_4b2b1_norm_gen_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Analytic, Tube, Matrix, and Translation Primitives -/

private lemma h4b2b_analyticAt_prod {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have heq : (fun y => (f y, g y)) =
      fun y => ContinuousLinearMap.inl ℂ F G (f y) + ContinuousLinearMap.inr ℂ F G (g y) :=
    funext fun y => Prod.ext (add_zero _).symm (zero_add _).symm
  rw [heq]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma h4b2b_analyticAt_fin2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 : E → ℂ} {x : E} (h0 : AnalyticAt ℂ f0 x) (h1 : AnalyticAt ℂ f1 x) :
    AnalyticAt ℂ (fun y => (![f0 y, f1 y] : H3ModQ)) x := by
  have heq : (fun y => (![f0 y, f1 y] : H3ModQ)) =
      fun y => (ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) (0 : Fin 2)) (f0 y) +
        (ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) (1 : Fin 2)) (f1 y) := by
    funext y; ext i; fin_cases i <;> simp
  rw [heq]
  exact (((ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt _).comp h0).add
    (((ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt _).comp h1)

private lemma h4b2b_analyticAt_fin3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 : E → ℂ} {x : E}
    (h0 : AnalyticAt ℂ f0 x) (h1 : AnalyticAt ℂ f1 x) (h2 : AnalyticAt ℂ f2 x) :
    AnalyticAt ℂ (fun y => (![f0 y, f1 y, f2 y] : F1Coord)) x := by
  have heq : (fun y => (![f0 y, f1 y, f2 y] : F1Coord)) =
      fun y => (ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) (0 : Fin 3)) (f0 y) +
        ((ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) (1 : Fin 3)) (f1 y) +
         (ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) (2 : Fin 3)) (f2 y)) := by
    funext y; ext i; fin_cases i <;> simp
  rw [heq]
  exact (((ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) (0 : Fin 3)).analyticAt _).comp h0).add
    ((((ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) (1 : Fin 3)).analyticAt _).comp h1).add
      (((ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) (2 : Fin 3)).analyticAt _).comp h2))

private lemma h4b2b_fderiv_mk_right {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {a : E} {b : F} (hf : DifferentiableAt ℂ f (a, b)) (v : F) :
    fderiv ℂ (fun y => f (a, y)) b v = fderiv ℂ f (a, b) (0, v) := by
  have h1 := (hasFDerivAt_const (𝕜 := ℂ) a b).prodMk (hasFDerivAt_id (𝕜 := ℂ) b)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    _root_.zero_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun L : F →L[ℂ] G => L v) (hf.hasFDerivAt.comp b h1).fderiv

private lemma h4b2b_isOpen_h3Tube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hc0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply 0).comp continuous_snd
  have hcQ : Continuous (fun pt : F1PhasePt => h3BaseQ pt) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hcZ : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) := ((continuous_apply 0).comp continuous_fst).norm
  have hS1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hc0
  have hS2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hOV.preimage hcQ
  have hS3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_lt hcZ continuous_const
  have hBase : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) :=
    (hS1.inter hS2).inter hS3
  have hDiv : ∀ k : Fin 3, ContinuousOn (fun pt : F1PhasePt => ‖pt.2 k / pt.2 0‖) {pt | pt.2 0 ≠ 0} := fun k =>
    (((continuous_apply k).comp continuous_snd).continuousOn.div hc0.continuousOn fun _ h => h).norm
  have h4 := (hDiv 1).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have h5 := (hDiv 2).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have heq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Set.Iio rTh) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Set.Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [heq]; exact (hBase.inter h4).inter h5

private lemma h4b2b_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h4b2b_h2ConicTube_eq_h3Tube {r : ℝ} (hr : 0 < r) :
    h2ConicTube 0 r = h3Tube (Metric.ball (0 : H3ModQ) r) r r := by
  ext pt
  simp only [h2ConicTube, f1ConicSector, h3Tube, Set.mem_ofPred_eq, sub_zero, Metric.mem_ball, dist_zero_right]
  rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  have hq : ‖![pt.1 1, pt.1 2]‖ < r ↔ ‖h3BaseQ pt‖ < r := Iff.rfl
  have hp : ‖(![pt.2 1 / pt.2 0, pt.2 2 / pt.2 0] : Fin 2 → ℂ)‖ < r ↔
      ‖pt.2 1 / pt.2 0‖ < r ∧ ‖pt.2 2 / pt.2 0‖ < r := by
    rw [pi_norm_lt_iff hr, Fin.forall_fin_two]; rfl
  simp only [p9ToH2Pt, f1PhaseToContact, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hq, hp]
  tauto

private lemma h4b2b_isOpen_opModDom {V : Set H3ModQ} (hOV : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hOV.preimage (continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h4b2b_isConic_opModDom (V : Set H3ModQ) :
    ∀ pt ∈ {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0},
      pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈
        {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩

private lemma h4b2b_opModToH3Set_eq (V : Set H3ModQ) :
    opModToH3Set {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} = h3ConeDom V := by
  ext ⟨q, t⟩
  simp [opModToH3Set, h3ConeDom,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModToH3Form_ofH3Form (d : ℤ) (f : H3ModForm) :
    opModToH3Form d (opModOfH3Form d f) = f := by
  funext r q t
  simp [opModToH3Form, opModOfH3Form, show d - (r : ℤ) ≤ d by omega,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModOfH3Form_analytic (d : ℤ) (V : Set H3ModQ) (f : H3ModForm)
    (hf : h3ModIsAnalytic d (h3ConeDom V) f) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
      (opModOfH3Form d f) := by
  refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ d by omega], ?_⟩
  rw [h4b2b_opModToH3Set_eq, h4b2b_opModToH3Form_ofH3Form]; exact hf

private lemma h4b2b_opModEqOn_of_h3ModEqOn (d : ℤ) (V : Set H3ModQ)
    (m1 m2 : OpModSec) (h1 : opModInFiltration d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} m1)
    (h2 : opModInFiltration d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} m2)
    (heq : h3ModEqOn (h3ConeDom V) (opModToH3Form d m1) (opModToH3Form d m2)) :
    opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} m1 m2 := by
  intro k pt hpt
  by_cases hle : k ≤ d
  · have h := heq (d - k).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hpt.1, hpt.2⟩
    have hk : d - ((d - k).toNat : ℤ) = k := by omega
    simp only [opModToH3Form] at h
    rwa [hk] at h
  · rw [h1 k (by omega) pt hpt, h2 k (by omega) pt hpt]

private lemma h4b2b_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hLoc : ∀ pt ∈ W, ∃ U : Set ((ℂ × ℂ) × ℂ), IsOpen U ∧ pt ∈ U ∧ U ⊆ W ∧ opModIsAnalytic d U v) :
    opModIsAnalytic d W v := by
  refine ⟨fun k hk pt hpt => by
      obtain ⟨U, _, hptU, _, hUa⟩ := hLoc pt hpt; exact hUa.1 k hk pt hptU, ?_⟩
  have hOS : IsOpen (opModToH3Set W) :=
    hOW.preimage (((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd)
  have hCS : h3ModIsConic (opModToH3Set W) := fun qt hqt c hc => (hCW _ hqt).2 c hc
  have hNe : ∀ qt ∈ opModToH3Set W, qt.2 ≠ 0 := fun qt hqt => (hCW _ hqt).1
  refine ⟨hOS, hCS, hNe, fun r => ⟨fun qt hqt => ?_, fun qt hqt c hc => ?_⟩, fun K hK hKs => ?_⟩
  · obtain ⟨U, hOU, hptU, _, hUa⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hUa.2.2.2.2.1 r).1 qt hptU
  · obtain ⟨U, hOU, hptU, _, hUa⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    have h1 : ∀ z ∈ opModToH3Set U, ∀ c' : ℂ, c' ≠ 0 → (z.1, c' * z.2) ∈ opModToH3Set U →
        h3ModPiece (opModToH3Form d v) r (z.1, c' * z.2) = c' ^ (d - (r : ℤ)) * h3ModPiece (opModToH3Form d v) r z :=
      fun z hz c' hc' _ => (hUa.2.2.2.2.1 r).2 z hz c' hc'
    -- Use analyticity on connected ray or direct homogeneity from U: since U is opModIsAnalytic, opModToH3Set U is conic!
    exact (hUa.2.2.2.2.1 r).2 qt hptU c hc
  · -- Compact Gevrey bound via finite closed-ball cover of K!
    have hex : ∀ qt ∈ K, ∃ ρ > 0, Metric.closedBall qt ρ ⊆ opModToH3Set W ∧
        ∃ M A : ℝ, h3ModHasGevrey (Metric.closedBall qt ρ) (opModToH3Form d v) M A := fun qt hqt => by
      obtain ⟨U, hOU, hptU, hUW, hUa⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) (hKs hqt)
      have hOU' : IsOpen (opModToH3Set U) :=
        hOU.preimage (((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOU' qt hptU
      have hcb_sub : Metric.closedBall qt (ε / 2) ⊆ opModToH3Set U :=
        Metric.closedBall_subset_ball (by linarith) |>.trans hball
      obtain ⟨M, A, hG⟩ := hUa.2.2.2.2.2 (Metric.closedBall qt (ε / 2)) (isCompact_closedBall qt _) hcb_sub
      exact ⟨ε / 2, by positivity, hcb_sub.trans fun z hz => hUW hz, M, A, hG⟩
    choose ρ hρ_p hρ_sub M A hG using hex
    have hcov : K ⊆ ⋃ (qt : K), Metric.ball qt.1 (ρ qt.1 qt.2) := fun qt hqt =>
      Set.mem_iUnion.mpr ⟨⟨qt, hqt⟩, Metric.mem_ball_self (hρ_p qt hqt)⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun qt : K => Metric.ball qt.1 (ρ qt.1 qt.2))
      (fun _ => Metric.isOpen_ball) hcov
    refine ⟨∑ a ∈ s, M a.1 a.2, 1 + ∑ a ∈ s, A a.1 a.2,
      Finset.sum_nonneg fun a _ => (hG a.1 a.2).1,
      by linarith [Finset.sum_nonneg fun a (_ : a ∈ s) => le_of_lt (hG a.1 a.2).2.1], fun r qt hqt => ?_⟩
    have hm := hs hqt; simp only [Set.mem_iUnion] at hm
    obtain ⟨a, has, hqta⟩ := hm
    have h1 := (hG a.1 a.2).2.2 r qt (Metric.ball_subset_closedBall hqta)
    have hM_le : M a.1 a.2 ≤ ∑ b ∈ s, M b.1 b.2 :=
      Finset.single_le_sum (fun b _ => (hG b.1 b.2).1) has
    have hA_le : A a.1 a.2 ≤ 1 + ∑ b ∈ s, A b.1 b.2 := by
      have := Finset.single_le_sum (fun b _ => le_of_lt (hG b.1 b.2).2.1) has; linarith
    calc ‖opModToH3Form d v r qt.1 qt.2‖
        ≤ M a.1 a.2 * (A a.1 a.2) ^ r * (r.factorial : ℝ) := h1
      _ ≤ (∑ b ∈ s, M b.1 b.2) * (1 + ∑ b ∈ s, A b.1 b.2) ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hM_le (pow_le_pow_left₀ (le_of_lt (hG a.1 a.2).2.1) hA_le r)
              (pow_nonneg (le_of_lt (hG a.1 a.2).2.1) r) (Finset.sum_nonneg fun b _ => (hG b.1 b.2).1))
            (Nat.cast_nonneg _)

private lemma h4b2b_piSingle_fin2 :
    (Pi.single (0 : Fin 2) (1 : ℂ) = ![1, 0]) ∧ (Pi.single (1 : Fin 2) (1 : ℂ) = ![0, 1]) :=
  ⟨funext fun i => by fin_cases i <;> simp, funext fun i => by fin_cases i <;> simp⟩

private def h4b2bBlockMat (lam0 : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]]

private lemma h4b2b_inv_fin2 {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det ≠ 0) :
    A⁻¹ = (A.det)⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hdet
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]; field_simp [hdet']; ring
  · simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
    rw [show -(A 1 0 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * A 0 1)) +
        A 1 1 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * A 0 0) =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ by ring]
    exact mul_inv_cancel₀ hdet'

private lemma h4b2b_inv_fin2_det {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det ≠ 0) :
    (A⁻¹).det ≠ 0 := by
  have h1 : (A⁻¹ * A).det = 1 := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.det_one]
  rw [Matrix.det_mul] at h1
  intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1

private lemma h4b2b_blockMat_inv {lam0 : ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hlam : lam0 ≠ 0) (hdet : A.det ≠ 0) :
    (h4b2bBlockMat lam0 A)⁻¹ = h4b2bBlockMat lam0⁻¹ A⁻¹ ∧
    (h4b2bBlockMat lam0⁻¹ A⁻¹)⁻¹ = h4b2bBlockMat lam0 A := by
  have hA1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hA2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hM1 : h4b2bBlockMat lam0 A * h4b2bBlockMat lam0⁻¹ A⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, hlam]
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using congrFun (congrFun hA1 0) 0
    · simpa [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using congrFun (congrFun hA1 0) 1
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using congrFun (congrFun hA1 1) 0
    · simpa [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using congrFun (congrFun hA1 1) 1
  have hM2 : h4b2bBlockMat lam0⁻¹ A⁻¹ * h4b2bBlockMat lam0 A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, hlam]
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using congrFun (congrFun hA2 0) 0
    · simpa [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using congrFun (congrFun hA2 0) 1
    · simp [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using congrFun (congrFun hA2 1) 0
    · simpa [h4b2bBlockMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] using congrFun (congrFun hA2 1) 1
  exact ⟨Matrix.inv_eq_right_inv hM1, Matrix.inv_eq_right_inv hM2⟩

private lemma h4b2b_linearBasePhase_inv {lam0 : ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hlam : lam0 ≠ 0) (hdet : A.det ≠ 0) (pt : F1PhasePt) :
    h4LinearBasePhase (h4b2bBlockMat lam0 A) (h4LinearBasePhase (h4b2bBlockMat lam0⁻¹ A⁻¹) pt) = pt ∧
    h4LinearBasePhase (h4b2bBlockMat lam0⁻¹ A⁻¹) (h4LinearBasePhase (h4b2bBlockMat lam0 A) pt) = pt := by
  have hinv := h4b2b_blockMat_inv hlam hdet
  have hM1 : h4b2bBlockMat lam0 A * h4b2bBlockMat lam0⁻¹ A⁻¹ = 1 := by
    have hdetM : (h4b2bBlockMat lam0 A).det ≠ 0 := by
      have : (h4b2bBlockMat lam0 A).det = lam0⁻¹ * A.det := by
        simp [h4b2bBlockMat, Matrix.det_fin_three, Matrix.det_fin_two]; ring
      rw [this]; exact mul_ne_zero (inv_ne_zero hlam) hdet
    rw [← hinv.1]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetM)
  have hM2 : h4b2bBlockMat lam0⁻¹ A⁻¹ * h4b2bBlockMat lam0 A = 1 := by
    have hdetM : (h4b2bBlockMat lam0 A).det ≠ 0 := by
      have : (h4b2bBlockMat lam0 A).det = lam0⁻¹ * A.det := by
        simp [h4b2bBlockMat, Matrix.det_fin_three, Matrix.det_fin_two]; ring
      rw [this]; exact mul_ne_zero (inv_ne_zero hlam) hdet
    rw [← hinv.1]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM)
  constructor
  · refine Prod.ext ?_ ?_
    · simp only [h4LinearBasePhase, Matrix.mulVec_mulVec, hM1, Matrix.one_mulVec]
    · simp only [h4LinearBasePhase, hinv.1, hinv.2, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM1,
        Matrix.transpose_one, Matrix.one_mulVec]
  · refine Prod.ext ?_ ?_
    · simp only [h4LinearBasePhase, Matrix.mulVec_mulVec, hM2, Matrix.one_mulVec]
    · simp only [h4LinearBasePhase, hinv.1, hinv.2, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM2,
        Matrix.transpose_one, Matrix.one_mulVec]

private lemma h4b2b_linearBasePhase_L0 {lam0 : ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hlam : lam0 ≠ 0) (hdet : A.det ≠ 0) (q : H3ModQ) (t : ℂ) :
    h4LinearBasePhase (h4b2bBlockMat lam0 A) (![0, q 0, q 1], ![t, 0, 0]) =
      (![0, (A.mulVec q) 0, (A.mulVec q) 1], ![lam0 * t, 0, 0]) := by
  have hinv := (h4b2b_blockMat_inv hlam hdet).1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · simp [h4LinearBasePhase, h4b2bBlockMat, Matrix.mulVec, dotProduct]
    · simp [h4LinearBasePhase, h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [h4LinearBasePhase, h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp only [h4LinearBasePhase, hinv]
    fin_cases i <;> simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma h4b2b_contactTransPhase_zero_comp (q1 q2 : H3ModQ) (pt : F1PhasePt) :
    h2ContactTransPhase (0, q1, 0) (h2ContactTransPhase (0, q2, 0) pt) =
      h2ContactTransPhase (0, q1 + q2, 0) pt := by
  refine Prod.ext (funext fun i => by fin_cases i <;> (simp [h2ContactTransPhase, h2ContactTransBase]; try ring))
    (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])

private lemma h4b2b_contactTransPhase_zero_id (pt : F1PhasePt) :
    h2ContactTransPhase (0, (0 : H3ModQ), 0) pt = pt :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
    (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])

private lemma h4b2b_contactTransPhase_zero_L0 (q0 q : H3ModQ) (t : ℂ) :
    h2ContactTransPhase (0, q0, 0) (![0, q 0, q 1], ![t, 0, 0]) =
      (![0, (q + q0) 0, (q + q0) 1], ![t, 0, 0]) :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
    (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])

private lemma h4b2b_contactTransPhase_zero_homog (q0 : H3ModQ) (pt : F1PhasePt) (c : ℂ) :
    h2ContactTransPhase (0, q0, 0) (pt.1, c • pt.2) =
      ((h2ContactTransPhase (0, q0, 0) pt).1, c • (h2ContactTransPhase (0, q0, 0) pt).2) :=
  Prod.ext rfl (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])

private lemma h4b2b_linearBasePhase_homog (M : Matrix (Fin 3) (Fin 3) ℂ) (pt : F1PhasePt) (c : ℂ) :
    h4LinearBasePhase M (pt.1, c • pt.2) =
      ((h4LinearBasePhase M pt).1, c • (h4LinearBasePhase M pt).2) :=
  Prod.ext rfl (by simp [h4LinearBasePhase, Matrix.mulVec_smul])

private lemma h4b2b_contactTransOpLift_zero_defs (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1) (q0 : H3ModQ) :
    f1ZEqOn f1ConicSector (h2ContactTransOpLift (0, q0, 0) g1OpP0) g1OpP0 ∧
    (∀ i : Fin 2, h2ContactTransOpLift (0, q0, 0) (g1OpDq i) = g1OpDq i) := by
  have hOpen : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hConic : f1IsConic f1ConicSector := fun _ h _ hc => mul_ne_zero hc h
  have hLoc := hB1.2.2.2.2 (0, q0, 0) f1ConicSector f1ConicSector hOpen hConic Set.Subset.rfl
    hOpen hConic Set.Subset.rfl (fun _ h => by simpa [h2ContactTransPhase, f1ConicSector] using h)
  have hY0 : h2ContactTransOpLift (0, q0, 0) (f1ZCoordY 0) = f1ZCoordY 0 := by
    funext d y p; simp [h2ContactTransOpLift, h2ContactTransPhase, h2ContactTransBase, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hP0 : h2ContactTransOpLift (0, q0, 0) (f1ZCoordP 0) = f1ZCoordP 0 := by
    funext d y p; simp [h2ContactTransOpLift, h2ContactTransPhase, f1ZCoordP, f1OfDrop, f1DropQ0]
  have hOne : h2ContactTransOpLift (0, q0, 0) f1ZOne = f1ZOne := by
    funext d y p; rfl
  have hBase := hA.2.2.2.2.2.2.2.2.2.2.2.2.1 f1ConicSector hOpen hConic
  constructor
  · intro d q hq
    have h1 := hLoc.2.2.1 (f1ZProd 0 1 (f1ZCoordY 0) (f1ZCoordP 0)) (f1ZSmul (1 / 2 : ℂ) f1ZOne) d q hq
    have h2 := hLoc.2.2.2.2.2.1 0 1 (f1ZCoordY 0) (f1ZCoordP 0) (hBase.2.1 0) (hBase.2.2 0) d q hq
    have h3 := hLoc.2.2.2.1 (1 / 2 : ℂ) f1ZOne d q hq
    simp only [g1OpP0, g1OpZ, g1OpDz, f1ZAdd] at h1 ⊢
    rw [h1, h2, h3, hY0, hP0, hOne]
  · intro i; funext d y p
    fin_cases i <;> simp [h2ContactTransOpLift, h2ContactTransPhase, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]

private lemma h4b2b_linearBaseOp_defs (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {lam0 : ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ} (hlam : lam0 ≠ 0) (hdet : A.det ≠ 0) :
    let M := h4b2bBlockMat lam0 A
    f1ZEqOn f1ConicSector (h4LinearBaseOp M g1OpP0) g1OpP0 ∧
    (∀ i : Fin 2, h4LinearBaseOp M (g1OpDq i) =
      f1ZAdd (f1ZSmul (A⁻¹ 0 i) (g1OpDq 0)) (f1ZSmul (A⁻¹ 1 i) (g1OpDq 1))) := by
  intro M
  have hOpen : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hConic : f1IsConic f1ConicSector := fun _ h _ hc => mul_ne_zero hc h
  have hinv := (h4b2b_blockMat_inv hlam hdet).1
  have hLoc := (hA.1.1 A lam0 1 hdet hlam one_ne_zero).1 f1ConicSector f1ConicSector
    hOpen hConic Set.Subset.rfl hOpen hConic Set.Subset.rfl (fun pt hpt => by
      change (M⁻¹.transpose.mulVec pt.2) 0 ≠ 0
      dsimp only [M]; rw [hinv]
      have h0 : ((h4b2bBlockMat lam0⁻¹ A⁻¹).transpose.mulVec pt.2) 0 = lam0 * pt.2 0 := by
        simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [h0]; exact mul_ne_zero hlam hpt)
  have hY0 : h4LinearBaseOp M (f1ZCoordY 0) = f1ZSmul lam0⁻¹ (f1ZCoordY 0) := by
    funext d y p
    simp [h4LinearBaseOp, M, h4b2bBlockMat, f1ZCoordY, f1ZSmul, f1OfDrop, f1DropQ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hP0 : h4LinearBaseOp M (f1ZCoordP 0) = f1ZSmul lam0 (f1ZCoordP 0) := by
    funext d y p
    simp only [h4LinearBaseOp, M]; rw [hinv]
    simp [h4b2bBlockMat, f1ZCoordP, f1ZSmul, f1OfDrop, f1DropQ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hOne : h4LinearBaseOp M f1ZOne = f1ZOne := by
    funext d y p; rfl
  have hBase := hA.2.2.2.2.2.2.2.2.2.2.2.2.1 f1ConicSector hOpen hConic
  constructor
  · intro d q hq
    have h1 := hLoc.2.2.1 (f1ZProd 0 1 (f1ZCoordY 0) (f1ZCoordP 0)) (f1ZSmul (1 / 2 : ℂ) f1ZOne) d q hq
    have h2 := hLoc.2.2.2.2.2.1 0 1 (f1ZCoordY 0) (f1ZCoordP 0) (hBase.2.1 0) (hBase.2.2 0) d q hq
    have h3 := hLoc.2.2.2.1 (1 / 2 : ℂ) f1ZOne d q hq
    have hSm : f1ZProd 0 1 (f1ZSmul lam0⁻¹ (f1ZCoordY 0)) (f1ZSmul lam0 (f1ZCoordP 0)) d q.1 q.2 =
        f1ZProd 0 1 (f1ZCoordY 0) (f1ZCoordP 0) d q.1 q.2 := by
      have hfd_cmul : ∀ (v : F1PhasePt) (c : ℂ) (_ : c ≠ 0) (g : F1PhasePt → ℂ) (w : F1PhasePt),
          fderiv ℂ (fun z => c * g z) w v = c * fderiv ℂ g w v := by
        intro v c hc g w
        by_cases hd : DifferentiableAt ℂ g w
        · have h1 := (hd.hasFDerivAt.const_mul c).fderiv
          exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) h1
        · have hnd : ¬ DifferentiableAt ℂ (fun z => c * g z) w := fun h => hd <| by
            have h2 := h.const_mul c⁻¹
            have heq : (fun z => c⁻¹ * (c * g z)) = g := funext fun z => by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            rwa [heq] at h2
          rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]; simp
      have hIterP : ∀ (i : Fin 3) (n : ℕ) (c : ℂ) (_ : c ≠ 0) (g : F1PhasePt → ℂ),
          (f1DP i)^[n] (fun z => c * g z) = fun w => c * ((f1DP i)^[n] g) w := by
        intro i n c hc
        induction n with
        | zero => intro g; rfl
        | succ n ih =>
          intro g; funext w
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih g]
          exact hfd_cmul (0, Pi.single i 1) c hc _ w
      have hIterY : ∀ (i : Fin 3) (n : ℕ) (c : ℂ) (_ : c ≠ 0) (g : F1PhasePt → ℂ),
          (f1DY i)^[n] (fun z => c * g z) = fun w => c * ((f1DY i)^[n] g) w := by
        intro i n c hc
        induction n with
        | zero => intro g; rfl
        | succ n ih =>
          intro g; funext w
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih g]
          exact hfd_cmul (Pi.single i 1, 0) c hc _ w
      simp only [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum]
      split_ifs with hle
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        simp only [f1IterP, f1IterY]
        rw [show f1Piece (f1ToDrop 0 (f1ZSmul lam0⁻¹ (f1ZCoordY 0))) j =
              fun z => lam0⁻¹ * f1Piece (f1ToDrop 0 (f1ZCoordY 0)) j z from rfl,
          show f1Piece (f1ToDrop 1 (f1ZSmul lam0 (f1ZCoordP 0))) k =
              fun z => lam0 * f1Piece (f1ToDrop 1 (f1ZCoordP 0)) k z from rfl,
          hIterP 0 _ lam0⁻¹ (inv_ne_zero hlam), hIterP 1 _ lam0⁻¹ (inv_ne_zero hlam),
          hIterP 2 _ lam0⁻¹ (inv_ne_zero hlam), hIterY 0 _ lam0 hlam, hIterY 1 _ lam0 hlam, hIterY 2 _ lam0 hlam]
        have hcancel : ∀ (a b c : ℂ), a * (lam0⁻¹ * b) * (lam0 * c) = a * b * c := fun a b c => by
          calc a * (lam0⁻¹ * b) * (lam0 * c) = (lam0⁻¹ * lam0) * (a * b * c) := by ring
            _ = a * b * c := by rw [inv_mul_cancel₀ hlam, one_mul]
        exact hcancel _ _ _
      · rfl
    have hM_eq : !![lam0⁻¹, 0, 0; 0, A 0 0, A 0 1; 0, A 1 0, A 1 1] = M := rfl
    rw [hM_eq] at h1 h2 h3
    simp only [g1OpP0, g1OpZ, g1OpDz, f1ZAdd] at h1 ⊢
    rw [h1, h2, h3, hY0, hP0, hOne, hSm]
  · intro i; funext d y p
    simp only [h4LinearBaseOp, M]; rw [hinv]
    simp only [g1OpDq, f1ZAdd, f1ZSmul, f1ZCoordP, f1OfDrop, f1DropQ0]
    split_ifs
    · fin_cases i <;> simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp
    · simp

/-! ### Section 2: Generic Inverse-Function Right Inverse and Conic Tube Shrink -/

/-- Local right inverse for a holomorphic map `F : E_μ × X → E_μ × X` having a holomorphic left
inverse `G` on finite-dimensional `E_μ × X`. -/
private lemma h4b2b_local_right_inv_gen {E X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {U_F U_G : Set (E × X)} {F G : E × X → E × X} {x0 : E × X}
    (hOUF : IsOpen U_F) (hOUG : IsOpen U_G) (hx0 : x0 ∈ U_F)
    (hF : AnalyticOnNhd ℂ F U_F) (hG : AnalyticOnNhd ℂ G U_G)
    (hMaps : Set.MapsTo F U_F U_G) (hLeft : ∀ x ∈ U_F, G (F x) = x) :
    ∃ N : Set (E × X), IsOpen N ∧ F x0 ∈ N ∧ N ⊆ U_G ∧
      ∀ y ∈ N, G y ∈ U_F ∧ F (G y) = y := by
  have hFa : HasStrictFDerivAt F (fderiv ℂ F x0) x0 := (hF x0 hx0).hasStrictFDerivAt
  have hGa : HasFDerivAt G (fderiv ℂ G (F x0)) (F x0) :=
    (hG (F x0) (hMaps hx0)).differentiableAt.hasFDerivAt
  have hEv : G ∘ F =ᶠ[𝓝 x0] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_F, hOUF.mem_nhds hx0, fun x hx => hLeft x hx⟩
  have hComp : (fderiv ℂ G (F x0)).comp (fderiv ℂ F x0) = ContinuousLinearMap.id ℂ (E × X) :=
    (hGa.comp x0 hFa.hasFDerivAt).unique ((hasFDerivAt_id x0).congr_of_eventuallyEq hEv)
  have hLeftL : ∀ v : E × X, fderiv ℂ G (F x0) (fderiv ℂ F x0 v) = v := fun v =>
    congrArg (fun L : (E × X) →L[ℂ] (E × X) => L v) hComp
  have hInj : Function.Injective (fderiv ℂ F x0).toLinearMap := fun a b hab => by
    change fderiv ℂ F x0 a = fderiv ℂ F x0 b at hab
    have := congrArg (fderiv ℂ G (F x0)) hab; rwa [hLeftL, hLeftL] at this
  have hSurj : Function.Surjective (fderiv ℂ F x0).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hInj
  have hRightL : ∀ w : E × X, fderiv ℂ F x0 (fderiv ℂ G (F x0) w) = w := fun w => by
    obtain ⟨v, rfl⟩ := hSurj w; exact congrArg (fderiv ℂ F x0) (hLeftL v)
  let eL : (E × X) ≃L[ℂ] (E × X) :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℂ F x0) (fderiv ℂ G (F x0)) hLeftL hRightL
  have : CompleteSpace (E × X) := FiniteDimensional.complete ℂ (E × X)
  have hFa' : HasStrictFDerivAt F (eL : (E × X) →L[ℂ] (E × X)) x0 := hFa
  let chart := hFa'.toOpenPartialHomeomorph F
  have hx0_src : x0 ∈ chart.source := hFa'.mem_toOpenPartialHomeomorph_source
  have hFx0_tgt : F x0 ∈ chart.target := by
    rw [← hFa'.toOpenPartialHomeomorph_coe]; exact chart.map_source hx0_src
  have hsymm_Fx0 : chart.symm (F x0) = x0 := by
    rw [← hFa'.toOpenPartialHomeomorph_coe]; exact chart.left_inv hx0_src
  have hOpen1 : IsOpen (chart.target ∩ chart.symm ⁻¹' U_F) :=
    chart.continuousOn_symm.isOpen_inter_preimage chart.open_target hOUF
  refine ⟨(chart.target ∩ chart.symm ⁻¹' U_F) ∩ U_G, hOpen1.inter hOUG,
    ⟨⟨hFx0_tgt, by show chart.symm (F x0) ∈ U_F; rw [hsymm_Fx0]; exact hx0⟩, hMaps hx0⟩,
    Set.inter_subset_right, fun y hy => ?_⟩
  have hFsym : F (chart.symm y) = y := by
    rw [← hFa'.toOpenPartialHomeomorph_coe]; exact chart.right_inv hy.1.1
  have hGeq : G y = chart.symm y := by
    conv_lhs => rw [← hFsym]
    exact hLeft _ hy.1.2
  rw [hGeq]; exact ⟨hy.1.2, hFsym⟩

/-- Shrink a conic coordinate tube around `(μ0, (![0, q0 0, q0 1], ![1, 0, 0]))` so a jointly
continuous `p`-homogeneous map `F` sends the entire conic tube into a conic open target `W`. -/
private lemma h4b2b_conic_tube_shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {μ0 : E} {q0 : H3ModQ}
    {F : E × F1PhasePt → F1PhasePt} {W : Set F1PhasePt}
    (hOΩ : IsOpen Ω) (hOV : IsOpen V) (hμ0 : μ0 ∈ Ω) (hq0 : q0 ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hOW : IsOpen W) (hCW : f1IsConic W)
    (hCont : ContinuousAt F (μ0, (![0, q0 0, q0 1], ![1, 0, 0])))
    (hHom : ∀ μ ∈ Ω, ∀ pt ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 →
      F (μ, (pt.1, c • pt.2)) = ((F (μ, pt)).1, c • (F (μ, pt)).2))
    (hAt0 : F (μ0, (![0, q0 0, q0 1], ![1, 0, 0])) ∈ W) :
    ∃ (Ω' : Set E) (ρ : ℝ), IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ 0 < ρ ∧ ρ ≤ rZ ∧ ρ ≤ rTh ∧
      Metric.ball q0 ρ ⊆ V ∧
      ∀ μ ∈ Ω', Set.MapsTo (fun pt => F (μ, pt)) (h3Tube (Metric.ball q0 ρ) ρ ρ) W := by
  set pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  have hN1 : Ω ×ˢ Metric.ball pt0 1 ∈ 𝓝 (μ0, pt0) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (hOΩ.mem_nhds hμ0)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨δ, hδ_p, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hN1 (hCont.preimage_mem_nhds (hOW.mem_nhds hAt0)))
  obtain ⟨ρV, hρV_p, hρV_sub⟩ := Metric.isOpen_iff.mp hOV q0 hq0
  let ρ : ℝ := min (min δ ρV) (min rZ rTh)
  have hρ_p : 0 < ρ := lt_min (lt_min hδ_p hρV_p) (lt_min hrZ hrTh)
  have hρ_δ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_V : ρ ≤ ρV := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_Z : ρ ≤ rZ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_Th : ρ ≤ rTh := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Ω ∩ Metric.ball μ0 δ, ρ, hOΩ.inter Metric.isOpen_ball, ⟨hμ0, Metric.mem_ball_self hδ_p⟩,
    Set.inter_subset_left, hρ_p, hρ_Z, hρ_Th, (Metric.ball_subset_ball hρ_V).trans hρV_sub,
    fun μ hμ pt hpt => ?_⟩
  set pt' : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
  have hpt'_dist : dist pt' pt0 < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simpa [pt', pt0] using hpt.2.2.1.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (0 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (1 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simp [pt', pt0, inv_mul_cancel₀ hpt.1, hδ_p]
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.1.trans_le hρ_δ
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.2.trans_le hρ_δ
  have hFpt' : F (μ, pt') ∈ W :=
    (hδ_sub (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hμ.2) hpt'_dist))).2
  have hpt'_mem : pt' ∈ h3Tube V rZ rTh := by
    have h1 := h4b2b_isConic_h3Tube V rZ rTh pt
      ⟨hpt.1, hρV_sub (Metric.ball_subset_ball hρ_V hpt.2.1), hpt.2.2.1.trans_le hρ_Z,
        hpt.2.2.2.1.trans_le hρ_Th, hpt.2.2.2.2.trans_le hρ_Th⟩ (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
    exact h1
  have hpt_eq : pt = (pt'.1, pt.2 0 • pt'.2) :=
    Prod.ext rfl (by simp [pt', smul_smul, mul_inv_cancel₀ hpt.1])
  dsimp only
  rw [show (μ, pt) = (μ, (pt'.1, pt.2 0 • pt'.2)) from Prod.ext rfl hpt_eq,
    hHom μ hμ.1 pt' hpt'_mem (pt.2 0) hpt.1]
  exact hCW _ hFpt' (pt.2 0) hpt.1

/-! ### Section 3: Analytic Symbol Family Helpers -/

private lemma h4b2b_const_sym_fam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hOΩ : IsOpen Ω) (hP : f1ZIsAnalytic m U P) :
    h2FamilyIsAnalytic m Ω U (fun _ => P) :=
  ⟨⟨hOΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => (hP.2.2.2.1 r).1 x.2 hx.2 |>.comp analyticAt_snd, fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
   fun _ K _ _ hK hKs => by
    obtain ⟨M, A, hM, hA0, hG⟩ := hP.2.2.2.2 K hK hKs
    exact ⟨M, A, hM, hA0, fun _ _ => ⟨hM, hA0, hG⟩⟩⟩

private lemma h4b2b_fam_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {m : ℤ} {P Q : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (hQ : h2FamilyIsAnalytic m Ω U Q) :
    h2FamilyIsAnalytic m Ω U (fun μ => f1ZAdd (P μ) (Q μ)) :=
  ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1,
    fun μ hμ d hd q hq => by simp [f1ZAdd, hP.1.2.2.2.1 μ hμ d hd q hq, hQ.1.2.2.2.1 μ hμ d hd q hq],
    fun r => ⟨fun x hx => ((hP.1.2.2.2.2 r).1 x hx).add ((hQ.1.2.2.2.2 r).1 x hx),
      fun μ hμ q hq c hc => by
        have h1 := (hP.1.2.2.2.2 r).2 μ hμ q hq c hc
        have h2 := (hQ.1.2.2.2.2 r).2 μ hμ q hq c hc
        simp only [f1ZPiece] at h1 h2
        simp only [f1ZPiece, f1ZAdd, h1, h2]; ring⟩⟩,
   fun S K hS hSs hK hKs => by
    obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2 S K hS hSs hK hKs
    obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2 S K hS hSs hK hKs
    refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun μ hμ =>
      ⟨by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩⟩
    have h1 := (hG1 μ hμ).2.2 r q hq
    have h2 := (hG2 μ hμ).2.2 r q hq
    have hA1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
    have hA2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
    calc ‖f1ToDrop m (f1ZAdd (P μ) (Q μ)) r q.1 q.2‖
        ≤ ‖f1ToDrop m (P μ) r q.1 q.2‖ + ‖f1ToDrop m (Q μ) r q.1 q.2‖ := norm_add_le _ _
      _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
      _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
      _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4b2b_fam_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {m : ℤ} {c : E → ℂ} {P : E → F1ZSym}
    (hc : AnalyticOnNhd ℂ c Ω) (hP : h2FamilyIsAnalytic m Ω U P) :
    h2FamilyIsAnalytic m Ω U (fun μ => f1ZSmul (c μ) (P μ)) :=
  ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1,
    fun μ hμ d hd q hq => by simp [f1ZSmul, hP.1.2.2.2.1 μ hμ d hd q hq],
    fun r => ⟨fun x hx => ((hc x.1 hx.1).comp analyticAt_fst).mul ((hP.1.2.2.2.2 r).1 x hx),
      fun μ hμ q hq s hs => by
        have h1 := (hP.1.2.2.2.2 r).2 μ hμ q hq s hs
        simp only [f1ZPiece] at h1
        simp only [f1ZPiece, f1ZSmul, h1]; ring⟩⟩,
   fun S K hS hSs hK hKs => by
    obtain ⟨M, A, hM, hA0, hG⟩ := hP.2 S K hS hSs hK hKs
    obtain ⟨C, hC⟩ := (hS.image_of_continuousOn (hc.continuousOn.mono hSs |>.norm)).bddAbove
    let B : ℝ := max C 0
    refine ⟨B * M, A, mul_nonneg (le_max_right _ _) hM, hA0, fun μ hμ =>
      ⟨mul_nonneg (le_max_right _ _) hM, hA0, fun r q hq => ?_⟩⟩
    have hcb : ‖c μ‖ ≤ B := (hC ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
    calc ‖f1ToDrop m (f1ZSmul (c μ) (P μ)) r q.1 q.2‖
        = ‖c μ‖ * ‖f1ToDrop m (P μ) r q.1 q.2‖ := norm_mul _ _
      _ ≤ B * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul hcb ((hG μ hμ).2.2 r q hq) (norm_nonneg _) (le_max_right _ _)
      _ = B * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4b2b_fam_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {m : ℤ} {P Q : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (heq : ∀ μ ∈ Ω, f1ZEqOn U (P μ) (Q μ)) :
    h2FamilyIsAnalytic m Ω U Q :=
  ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1,
    fun μ hμ d hd q hq => by rw [← heq μ hμ d q hq]; exact hP.1.2.2.2.1 μ hμ d hd q hq,
    fun r => ⟨fun x hx => ((hP.1.2.2.2.2 r).1 x hx).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ U, (hP.1.1.prod hP.1.2.1).mem_nhds hx,
          fun z hz => heq z.1 hz.1 (m - (r : ℤ)) z.2 hz.2⟩),
      fun μ hμ q hq c hc => by
        simp only [f1ZPiece]
        rw [← heq μ hμ _ (q.1, c • q.2) (hP.1.2.2.1 q hq c hc), ← heq μ hμ _ q hq]
        exact (hP.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩,
   fun S K hS hSs hK hKs => by
    obtain ⟨M, A, hM, hA0, hG⟩ := hP.2 S K hS hSs hK hKs
    exact ⟨M, A, hM, hA0, fun μ hμ => ⟨hM, hA0, fun r q hq => by
      change ‖Q μ (m - (r : ℤ)) q.1 q.2‖ ≤ _
      rw [← heq μ (hSs hμ) (m - (r : ℤ)) q (hKs hq)]; exact (hG μ hμ).2.2 r q hq⟩⟩⟩

private lemma h4b2b_fam_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω Ω' : Set E} {U U' : Set F1PhasePt} {m : ℤ} {P : E → F1ZSym}
    (hOΩ' : IsOpen Ω') (hΩ' : Ω' ⊆ Ω) (hOU' : IsOpen U') (hCU' : f1IsConic U') (hU' : U' ⊆ U)
    (hP : h2FamilyIsAnalytic m Ω U P) :
    h2FamilyIsAnalytic m Ω' U' P :=
  ⟨⟨hOΩ', hOU', hCU',
    fun μ hμ d hd q hq => hP.1.2.2.2.1 μ (hΩ' hμ) d hd q (hU' hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hΩ' hU'),
      fun μ hμ q hq c hc => (hP.1.2.2.2.2 r).2 μ (hΩ' hμ) q (hU' hq) c hc⟩⟩,
   fun S K hS hSs hK hKs => hP.2 S K hS (hSs.trans hΩ') hK (hKs.trans hU')⟩

private lemma h4b2b_opMod_to_sym_analytic {d : ℤ} {V : Set H3ModQ} {rZ rTh : ℝ} {v : OpModSec}
    (hOV : IsOpen V) (_hrZ : 0 < rZ) (_hrTh : 0 < rTh)
    (hv : opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} v) :
    f1ZIsAnalytic d (h3Tube V rZ rTh) (fun k y p => v k (y 1, y 2) (p 0)) := by
  have hOU := h4b2b_isOpen_h3Tube hOV rZ rTh
  have hCU := h4b2b_isConic_h3Tube V rZ rTh
  have hProj : ∀ pt ∈ h3Tube V rZ rTh, ((pt.1 1, pt.1 2), pt.2 0) ∈
      {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
    fun pt hpt => ⟨hpt.2.1, hpt.1⟩
  have hProjH : ∀ pt ∈ h3Tube V rZ rTh, (h3BaseQ pt, pt.2 0) ∈ opModToH3Set
      {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
    fun pt hpt => ⟨by simpa [h3BaseQ] using hpt.2.1, hpt.1⟩
  refine ⟨fun k hk pt hpt => hv.1 k hk _ (hProj pt hpt), hOU, hCU, fun r => ⟨fun pt hpt => ?_, fun pt hpt c hc => ?_⟩,
    fun K hK hKs => ?_⟩
  · have hmap : AnalyticAt ℂ (fun z : F1PhasePt => (h3BaseQ z, z.2 0)) pt :=
      h4b2b_analyticAt_prod
        (h4b2b_analyticAt_fin2 (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt pt)
          (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt pt))
        (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt pt)
    exact AnalyticAt.comp (g := h3ModPiece (opModToH3Form d v) r)
      (f := fun z : F1PhasePt => (h3BaseQ z, z.2 0))
      ((hv.2.2.2.2.1 r).1 (h3BaseQ pt, pt.2 0) (hProjH pt hpt)) hmap
  · simpa [f1Piece, f1ToDrop, h3ModPiece, opModToH3Form, h3BaseQ] using
      (hv.2.2.2.2.1 r).2 (h3BaseQ pt, pt.2 0) (hProjH pt hpt) c hc
  · let proj : F1PhasePt → H3ModPt := fun z => (h3BaseQ z, z.2 0)
    have hcont : Continuous proj :=
      (continuous_pi fun i => by fin_cases i; exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst).prodMk
        ((continuous_apply 0).comp continuous_snd)
    obtain ⟨M, A, hM, hA0, hG⟩ := hv.2.2.2.2.2 (proj '' K) (hK.image hcont)
      (by rintro _ ⟨z, hz, rfl⟩; exact hProjH z (hKs hz))
    exact ⟨M, A, hM, hA0, fun r z hz => hG r (proj z) ⟨z, hz, rfl⟩⟩

/-- Restriction of `opModIsAnalytic` to an open conic subset. -/
private lemma h4b2b_opMod_restr {d : ℤ} {W U : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOU : IsOpen U) (hCU : ∀ pt ∈ U, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ U)
    (hUW : U ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d U v := by
  have hsub : opModToH3Set U ⊆ opModToH3Set W := fun _ h => hUW h
  have hOS : IsOpen (opModToH3Set U) :=
    hOU.preimage (((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd)
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hUW hpt),
    ⟨hOS, fun _ h c hc => (hCU _ h).2 c hc, fun _ h => (hCU _ h).1,
     fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub hqt) c hc⟩,
     fun K hK hKs => hv.2.2.2.2.2 K hK (hKs.trans hsub)⟩⟩

/-- Sum of two analytic `OpModSec` sections is analytic. -/
private lemma h4b2b_opMod_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (hm1 : opModIsAnalytic d W m1) (hm2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) :=
  ⟨fun k hk pt hpt => by simp [opModAdd, hm1.1 k hk pt hpt, hm2.1 k hk pt hpt],
   ⟨hm1.2.1, hm1.2.2.1, hm1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hm1.2.2.2.2.1 r).1 qt hqt).add ((hm2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        have h1 := (hm1.2.2.2.2.1 r).2 qt hqt c hc
        have h2 := (hm2.2.2.2.2.1 r).2 qt hqt c hc
        simp only [h3ModPiece, opModToH3Form] at h1 h2
        simp only [h3ModPiece, opModToH3Form, opModAdd]; rw [h1, h2]; ring⟩,
    fun K hK hKs => by
      obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hm1.2.2.2.2.2 K hK hKs
      obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hm2.2.2.2.2.2 K hK hKs
      refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r qt hqt => ?_⟩
      have hA1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
      have hA2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
      calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
          ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
        _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
        _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩⟩

/-- Scalar multiple of an analytic `OpModSec` section is analytic. -/
private lemma h4b2b_opMod_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {c : ℂ} {v : OpModSec}
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) :=
  ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
   ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        have h1 := (hv.2.2.2.2.1 r).2 qt hqt s hs
        simp only [h3ModPiece, opModToH3Form] at h1
        simp only [h3ModPiece, opModToH3Form, opModSmul]; rw [h1]; ring⟩,
    fun K hK hKs => by
      obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hv.2.2.2.2.2 K hK hKs
      refine ⟨‖c‖ * M1, A1, mul_nonneg (norm_nonneg _) hM1, hA1, fun r qt hqt => ?_⟩
      simp only [opModToH3Form, opModSmul, norm_mul]
      calc ‖c‖ * ‖v (d - r) (qt.1 0, qt.1 1) qt.2‖
          ≤ ‖c‖ * (M1 * A1 ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hG1 r qt hqt) (norm_nonneg _)
        _ = _ := by ring⟩⟩

/-- Scalar multiple of an analytic microdifferential symbol is analytic. -/
private lemma h4b2b_f1Z_smul {m : ℤ} {U : Set F1PhasePt} {c : ℂ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) :=
  ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
   hP.2.1, hP.2.2.1,
   fun r => ⟨fun q hq => analyticAt_const.mul ((hP.2.2.2.1 r).1 q hq),
     fun q hq s hs => by
       have h1 := (hP.2.2.2.1 r).2 q hq s hs
       simp only [f1Piece, f1ToDrop] at h1
       simp only [f1Piece, f1ToDrop, f1ZSmul]; rw [h1]; ring⟩,
   fun K hK hKs => by
     obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKs
     refine ⟨‖c‖ * M1, A1, mul_nonneg (norm_nonneg _) hM1, hA1, fun r q hq => ?_⟩
     simp only [f1ToDrop, f1ZSmul, norm_mul]
     calc ‖c‖ * ‖P (m - r) q.1 q.2‖
         ≤ ‖c‖ * (M1 * A1 ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hG1 r q hq) (norm_nonneg _)
       _ = _ := by ring⟩

/-- Sum of two analytic microdifferential symbols is analytic. -/
private lemma h4b2b_f1Z_add {m : ℤ} {U : Set F1PhasePt} {P1 P2 : F1ZSym}
    (h1 : f1ZIsAnalytic m U P1) (h2 : f1ZIsAnalytic m U P2) :
    f1ZIsAnalytic m U (f1ZAdd P1 P2) :=
  ⟨fun d hd q hq => by simp [f1ZAdd, h1.1 d hd q hq, h2.1 d hd q hq],
   h1.2.1, h1.2.2.1,
   fun r => ⟨fun q hq => ((h1.2.2.2.1 r).1 q hq).add ((h2.2.2.2.1 r).1 q hq),
     fun q hq s hs => by
       have h1' := (h1.2.2.2.1 r).2 q hq s hs
       have h2' := (h2.2.2.2.1 r).2 q hq s hs
       simp only [f1Piece, f1ToDrop] at h1' h2'
       simp only [f1Piece, f1ToDrop, f1ZAdd]; rw [h1', h2']; ring⟩,
   fun K hK hKs => by
     obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2 K hK hKs
     obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2 K hK hKs
     refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩
     have hA1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
     have hA2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
     calc ‖f1ToDrop m (f1ZAdd P1 P2) r q.1 q.2‖
         ≤ ‖f1ToDrop m P1 r q.1 q.2‖ + ‖f1ToDrop m P2 r q.1 q.2‖ := norm_add_le _ _
       _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add (hG1 r q hq) (hG2 r q hq)
       _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
       _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

/-- Continuity of the pure `q`-translation contact phase map. -/
private lemma h4b2b_continuous_transZero (q0 : H3ModQ) :
    Continuous (h2ContactTransPhase (0, q0, 0)) := by
  have heq : h2ContactTransPhase (0, q0, 0) = fun a : F1PhasePt =>
      (fun i : Fin 3 => if i = 0 then a.1 0 else if i = 1 then a.1 1 + q0 0 else a.1 2 + q0 1, a.2) :=
    funext fun a => Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
      (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])
  rw [heq]
  exact (continuous_pi fun i => by
    fin_cases i
    · change Continuous (fun a : F1PhasePt => a.1 0)
      exact (continuous_apply (0 : Fin 3)).comp continuous_fst
    · change Continuous (fun a : F1PhasePt => a.1 1 + q0 0)
      exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).add continuous_const
    · change Continuous (fun a : F1PhasePt => a.1 2 + q0 1)
      exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).add continuous_const).prodMk continuous_snd

/-! ### Section 4: Modular Steps for `T_h_4b2b_universal_intertwiner_uniform_v1` -/

/-- Step 1: Local right inverses for `χ` and `Φ`, and conic extension of `ΦInv`. -/
private lemma h4b2b_step1_right_inv
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω_μ : Set E_μ} {μ0 : E_μ} {V_src V_tgt : Set H3ModQ} {q0 : H3ModQ}
    {rZ_s rTh_s rZ_t rTh_t : ℝ}
    {Φ ΦInv : E_μ → F1PhasePt → F1PhasePt}
    {χ χInv : E_μ → H3ModQ → H3ModQ} {lam J : E_μ → H3ModQ → ℂ}
    (hOΩ : IsOpen Ω_μ) (hμ0 : μ0 ∈ Ω_μ)
    (hOVs : IsOpen V_src) (hOVt : IsOpen V_tgt) (hq0 : q0 ∈ V_tgt)
    (hrZs : 0 < rZ_s) (hrThs : 0 < rTh_s) (hrZt : 0 < rZ_t) (hrTht : 0 < rTh_t)
    (hΦ_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ p.1 p.2) (Ω_μ ×ˢ h3Tube V_tgt rZ_t rTh_t))
    (hΦInv_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => ΦInv p.1 p.2) (Ω_μ ×ˢ h3Tube V_src rZ_s rTh_s))
    (hχ_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ p.1 p.2) (Ω_μ ×ˢ V_tgt))
    (hχInv_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χInv p.1 p.2) (Ω_μ ×ˢ V_src))
    (hBase : ∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt,
      χ μ q ∈ V_src ∧ χInv μ (χ μ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
      (J μ q) ^ 2 =
        fderiv ℂ (fun w : H3ModQ => χ μ w 0) q ![1, 0] *
        fderiv ℂ (fun w : H3ModQ => χ μ w 1) q ![0, 1] -
        fderiv ℂ (fun w : H3ModQ => χ μ w 0) q ![0, 1] *
        fderiv ℂ (fun w : H3ModQ => χ μ w 1) q ![1, 0])
    (hPhase : ∀ μ ∈ Ω_μ,
      Set.MapsTo (Φ μ) (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ΦInv μ (Φ μ pt) = pt) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
        Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 →
        Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0]))) :
    ∃ (Ω_r : Set E_μ) (ρ_r rZ_r rTh_r : ℝ),
      IsOpen Ω_r ∧ μ0 ∈ Ω_r ∧ Ω_r ⊆ Ω_μ ∧ 0 < ρ_r ∧ 0 < rZ_r ∧ 0 < rTh_r ∧
      rZ_r ≤ rZ_s ∧ rTh_r ≤ rTh_s ∧
      Metric.ball (χ μ0 q0) ρ_r ⊆ V_src ∧
      (∀ μ ∈ Ω_r, ∀ q ∈ Metric.ball (χ μ0 q0) ρ_r, χInv μ q ∈ V_tgt ∧ χ μ (χInv μ q) = q) ∧
      (∀ μ ∈ Ω_r,
        Set.MapsTo (ΦInv μ) (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r) (h3Tube V_tgt rZ_t rTh_t) ∧
        (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, Φ μ (ΦInv μ z) = z) ∧
        (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
          ΦInv μ (z.1, c • z.2) = ((ΦInv μ z).1, c • (ΦInv μ z).2)) ∧
        (∀ q ∈ Metric.ball (χ μ0 q0) ρ_r, ∀ t : ℂ, t ≠ 0 →
          ΦInv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χInv μ q 0, χInv μ q 1], ![(lam μ (χInv μ q))⁻¹ * t, 0, 0]))) := by
  have hOU_src : IsOpen (h3Tube V_src rZ_s rTh_s) := h4b2b_isOpen_h3Tube hOVs rZ_s rTh_s
  have hOU_tgt : IsOpen (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isOpen_h3Tube hOVt rZ_t rTh_t
  have hCU_tgt : f1IsConic (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isConic_h3Tube V_tgt rZ_t rTh_t
  obtain ⟨N_χ, hONχ, hMemNχ, hNχ_sub, hNχ_inv⟩ := h4b2b_local_right_inv_gen (x0 := (μ0, q0))
    (hOΩ.prod hOVt) (hOΩ.prod hOVs) ⟨hμ0, hq0⟩
    (fun p hp => h4b2b_analyticAt_prod analyticAt_fst (hχ_ana p hp))
    (fun p hp => h4b2b_analyticAt_prod analyticAt_fst (hχInv_ana p hp))
    (fun p hp => ⟨hp.1, (hBase p.1 hp.1 p.2 hp.2).1⟩)
    (fun p hp => Prod.ext rfl (hBase p.1 hp.1 p.2 hp.2).2.1)
  set pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  have hpt0_mem : pt0 ∈ h3Tube V_tgt rZ_t rTh_t :=
    ⟨one_ne_zero, by simpa [pt0, h3BaseQ, show (![q0 0, q0 1] : H3ModQ) = q0 from funext fun i => by fin_cases i <;> rfl] using hq0,
      by simp [pt0, hrZt], by simp [pt0, hrTht], by simp [pt0, hrTht]⟩
  obtain ⟨N_Φ, hONΦ, hMemNΦ, hNΦ_sub, hNΦ_inv⟩ := h4b2b_local_right_inv_gen (x0 := (μ0, pt0))
    (hOΩ.prod hOU_tgt) (hOΩ.prod hOU_src) ⟨hμ0, hpt0_mem⟩
    (fun p hp => h4b2b_analyticAt_prod analyticAt_fst (hΦ_ana p hp))
    (fun p hp => h4b2b_analyticAt_prod analyticAt_fst (hΦInv_ana p hp))
    (fun p hp => ⟨hp.1, (hPhase p.1 hp.1).1 hp.2⟩)
    (fun p hp => Prod.ext rfl ((hPhase p.1 hp.1).2.1 p.2 hp.2))
  -- Build conic open neighborhood Ω_r ×ˢ h3Tube (B (χ μ0 q0) ρ_r) rZ_r rTh_r where ΦInv is right-inverse & homogeneous!
  have hΦpt0_eq : Φ μ0 pt0 = (![0, χ μ0 q0 0, χ μ0 q0 1], ![lam μ0 q0, 0, 0]) := by
    simpa [pt0] using (hPhase μ0 hμ0).2.2.2.2 q0 hq0 1 one_ne_zero
  have hlam00_ne : lam μ0 q0 ≠ 0 := (hBase μ0 hμ0 q0 hq0).2.2.1
  obtain ⟨δ_χ, hδχ_p, hδχ_sub⟩ := Metric.isOpen_iff.mp hONχ (μ0, χ μ0 q0) hMemNχ
  obtain ⟨δ_Φ, hδΦ_p, hδΦ_sub⟩ := Metric.isOpen_iff.mp hONΦ (μ0, Φ μ0 pt0) hMemNΦ
  let Ω_r : Set E_μ := Ω_μ ∩ Metric.ball μ0 (min δ_χ δ_Φ)
  let ρ_r : ℝ := min δ_χ (δ_Φ / (1 + ‖lam μ0 q0‖))
  let rZ_r : ℝ := min rZ_s δ_Φ
  let rTh_r : ℝ := min rTh_s (δ_Φ / (1 + ‖lam μ0 q0‖))
  have hOΩr : IsOpen Ω_r := hOΩ.inter Metric.isOpen_ball
  have hμ0r : μ0 ∈ Ω_r := ⟨hμ0, Metric.mem_ball_self (lt_min hδχ_p hδΦ_p)⟩
  have hΩr_sub : Ω_r ⊆ Ω_μ := Set.inter_subset_left
  have hρr_p : 0 < ρ_r := lt_min hδχ_p (div_pos hδΦ_p (by positivity))
  have hrZr_p : 0 < rZ_r := lt_min hrZs hδΦ_p
  have hrThr_p : 0 < rTh_r := lt_min hrThs (div_pos hδΦ_p (by positivity))
  have hBr_sub_Vs : Metric.ball (χ μ0 q0) ρ_r ⊆ V_src := fun q hq => by
    have hmem : (μ0, q) ∈ Metric.ball (μ0, χ μ0 q0) δ_χ := Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδχ_p ((Metric.mem_ball.mp hq).trans_le (min_le_left _ _)))
    exact (hNχ_sub (hδχ_sub hmem)).2
  have hχInv_r : ∀ μ ∈ Ω_r, ∀ q ∈ Metric.ball (χ μ0 q0) ρ_r,
      χInv μ q ∈ V_tgt ∧ χ μ (χInv μ q) = q := fun μ hμ q hq => by
    have hmem : (μ, q) ∈ N_χ := hδχ_sub (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hμ.2).trans_le (min_le_left _ _))
        ((Metric.mem_ball.mp hq).trans_le (min_le_left _ _))))
    have h := hNχ_inv (μ, q) hmem
    exact ⟨h.1.2, congrArg Prod.snd h.2⟩
  have hΦInv_r : ∀ μ ∈ Ω_r,
      Set.MapsTo (ΦInv μ) (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r) (h3Tube V_tgt rZ_t rTh_t) ∧
      (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, Φ μ (ΦInv μ z) = z) ∧
      (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
        ΦInv μ (z.1, c • z.2) = ((ΦInv μ z).1, c • (ΦInv μ z).2)) ∧
      (∀ q ∈ Metric.ball (χ μ0 q0) ρ_r, ∀ t : ℂ, t ≠ 0 →
        ΦInv μ (![0, q 0, q 1], ![t, 0, 0]) =
          (![0, χInv μ q 0, χInv μ q 1], ![(lam μ (χInv μ q))⁻¹ * t, 0, 0])) := by
    intro μ hμ
    have hCore : ∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r,
        ΦInv μ z ∈ h3Tube V_tgt rZ_t rTh_t ∧ Φ μ (ΦInv μ z) = z := fun z hz => by
      set c_sc : ℂ := lam μ0 q0 / z.2 0
      have hc_ne : c_sc ≠ 0 := div_ne_zero hlam00_ne hz.1
      set w : F1PhasePt := (z.1, c_sc • z.2)
      have hw_dist : dist w (Φ μ0 pt0) < δ_Φ := by
        rw [hΦpt0_eq, Prod.dist_eq, max_lt_iff]
        constructor
        · rw [dist_eq_norm, pi_norm_lt_iff hδΦ_p]
          intro i; fin_cases i
          · simpa [w] using hz.2.2.1.trans_le (min_le_right _ _)
          · have hq := (pi_norm_lt_iff hρr_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2.1) (0 : Fin 2)
            have hle : ρ_r ≤ δ_Φ := (min_le_right _ _).trans
              (div_le_self hδΦ_p.le (by linarith [norm_nonneg (lam μ0 q0)]))
            simpa [w, h3BaseQ] using hq.trans_le hle
          · have hq := (pi_norm_lt_iff hρr_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2.1) (1 : Fin 2)
            have hle : ρ_r ≤ δ_Φ := (min_le_right _ _).trans
              (div_le_self hδΦ_p.le (by linarith [norm_nonneg (lam μ0 q0)]))
            simpa [w, h3BaseQ] using hq.trans_le hle
        · rw [dist_eq_norm, pi_norm_lt_iff hδΦ_p]
          have hpos : 0 < 1 + ‖lam μ0 q0‖ := by positivity
          intro i; fin_cases i
          · simp [w, c_sc, div_mul_cancel₀ _ hz.1, hδΦ_p]
          · have h1 : ‖(lam μ0 q0 / z.2 0) * z.2 1‖ = ‖lam μ0 q0‖ * ‖z.2 1 / z.2 0‖ := by
              rw [show (lam μ0 q0 / z.2 0) * z.2 1 = lam μ0 q0 * (z.2 1 / z.2 0) by ring, norm_mul]
            change ‖(lam μ0 q0 / z.2 0) * z.2 1 - 0‖ < δ_Φ
            rw [sub_zero, h1]
            have hlt : ‖z.2 1 / z.2 0‖ < δ_Φ / (1 + ‖lam μ0 q0‖) := hz.2.2.2.1.trans_le (min_le_right _ _)
            calc ‖lam μ0 q0‖ * ‖z.2 1 / z.2 0‖
                ≤ (1 + ‖lam μ0 q0‖) * ‖z.2 1 / z.2 0‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ < (1 + ‖lam μ0 q0‖) * (δ_Φ / (1 + ‖lam μ0 q0‖)) := mul_lt_mul_of_pos_left hlt hpos
              _ = δ_Φ := mul_div_cancel₀ _ hpos.ne'
          · have h1 : ‖(lam μ0 q0 / z.2 0) * z.2 2‖ = ‖lam μ0 q0‖ * ‖z.2 2 / z.2 0‖ := by
              rw [show (lam μ0 q0 / z.2 0) * z.2 2 = lam μ0 q0 * (z.2 2 / z.2 0) by ring, norm_mul]
            change ‖(lam μ0 q0 / z.2 0) * z.2 2 - 0‖ < δ_Φ
            rw [sub_zero, h1]
            have hlt : ‖z.2 2 / z.2 0‖ < δ_Φ / (1 + ‖lam μ0 q0‖) := hz.2.2.2.2.trans_le (min_le_right _ _)
            calc ‖lam μ0 q0‖ * ‖z.2 2 / z.2 0‖
                ≤ (1 + ‖lam μ0 q0‖) * ‖z.2 2 / z.2 0‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ < (1 + ‖lam μ0 q0‖) * (δ_Φ / (1 + ‖lam μ0 q0‖)) := mul_lt_mul_of_pos_left hlt hpos
              _ = δ_Φ := mul_div_cancel₀ _ hpos.ne'
      have hw_mem : (μ, w) ∈ N_Φ := hδΦ_sub (Metric.mem_ball.mpr (by
        rw [Prod.dist_eq]; exact max_lt ((Metric.mem_ball.mp hμ.2).trans_le (min_le_right _ _)) hw_dist))
      have hInv_w := hNΦ_inv (μ, w) hw_mem
      set pt_z : F1PhasePt := ((ΦInv μ w).1, c_sc⁻¹ • (ΦInv μ w).2)
      have hptz_mem : pt_z ∈ h3Tube V_tgt rZ_t rTh_t := hCU_tgt _ hInv_w.1.2 c_sc⁻¹ (inv_ne_zero hc_ne)
      have hΦptz : Φ μ pt_z = z := by
        have hΦw : Φ μ (ΦInv μ w) = w := congrArg Prod.snd hInv_w.2
        rw [(hPhase μ (hΩr_sub hμ)).2.2.1 (ΦInv μ w) hInv_w.1.2 c_sc⁻¹ (inv_ne_zero hc_ne), hΦw]
        exact Prod.ext rfl (by simp [w, smul_smul, inv_mul_cancel₀ hc_ne])
      have hΦInvz : ΦInv μ z = pt_z := by rw [← hΦptz]; exact (hPhase μ (hΩr_sub hμ)).2.1 pt_z hptz_mem
      rw [hΦInvz]; exact ⟨hptz_mem, hΦptz⟩
    refine ⟨fun z hz => (hCore z hz).1, fun z hz => (hCore z hz).2, fun z hz c hc => ?_, fun q hq t ht => ?_⟩
    · have hpt := (hCore z hz).1
      have hsc : ((ΦInv μ z).1, c • (ΦInv μ z).2) ∈ h3Tube V_tgt rZ_t rTh_t := hCU_tgt _ hpt c hc
      have h1 : Φ μ ((ΦInv μ z).1, c • (ΦInv μ z).2) = (z.1, c • z.2) := by
        rw [(hPhase μ (hΩr_sub hμ)).2.2.1 _ hpt c hc, (hCore z hz).2]
      rw [← h1]; exact (hPhase μ (hΩr_sub hμ)).2.1 _ hsc
    · have hqi := hχInv_r μ hμ q hq
      have hlam_ne : lam μ (χInv μ q) ≠ 0 := (hBase μ (hΩr_sub hμ) _ hqi.1).2.2.1
      set ptq : F1PhasePt := (![0, χInv μ q 0, χInv μ q 1], ![(lam μ (χInv μ q))⁻¹ * t, 0, 0])
      have hptq_mem : ptq ∈ h3Tube V_tgt rZ_t rTh_t :=
        ⟨mul_ne_zero (inv_ne_zero hlam_ne) ht,
          by simpa [ptq, h3BaseQ, show (![χInv μ q 0, χInv μ q 1] : H3ModQ) = χInv μ q from funext fun i => by fin_cases i <;> rfl] using hqi.1,
          by simp [ptq, hrZt], by simp [ptq, hrTht], by simp [ptq, hrTht]⟩
      have hΦptq : Φ μ ptq = (![0, q 0, q 1], ![t, 0, 0]) := by
        have h := (hPhase μ (hΩr_sub hμ)).2.2.2.2 (χInv μ q) hqi.1 ((lam μ (χInv μ q))⁻¹ * t) (mul_ne_zero (inv_ne_zero hlam_ne) ht)
        simpa [ptq, hqi.2, ← mul_assoc, mul_inv_cancel₀ hlam_ne] using h
      rw [← hΦptq]; exact (hPhase μ (hΩr_sub hμ)).2.1 ptq hptq_mem
  exact ⟨Ω_r, ρ_r, rZ_r, rTh_r, hOΩr, hμ0r, hΩr_sub, hρr_p, hrZr_p, hrThr_p,
    min_le_left _ _, min_le_left _ _, hBr_sub_Vs, hχInv_r, hΦInv_r⟩

/-- Step 2a: Normalization around `(μ0, q0)` producing normalized maps `(Φ1, Φ1Inv, χ1, χ1Inv, lam1, J1, ψ1, ψ1Inv)`
and verifying analyticity, phase/base laws, and coordinate-family analyticity. -/
private lemma h4b2b_step2a_norm_setup
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω_μ Ω_r : Set E_μ} {μ0 : E_μ} {V_src V_tgt : Set H3ModQ} {q0 : H3ModQ}
    {rZ_s rTh_s rZ_t rTh_t ρ_r rZ_r rTh_r : ℝ}
    {Φ ΦInv : E_μ → F1PhasePt → F1PhasePt}
    {χ χInv : E_μ → H3ModQ → H3ModQ} {lam J : E_μ → H3ModQ → ℂ}
    {ψ : E_μ → F1ZSym → F1ZSym}
    (hOΩ : IsOpen Ω_μ) (hμ0 : μ0 ∈ Ω_μ)
    (hOVs : IsOpen V_src) (hOVt : IsOpen V_tgt) (hq0 : q0 ∈ V_tgt)
    (hrZt : 0 < rZ_t) (hrTht : 0 < rTh_t)
    (hΦ_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ p.1 p.2) (Ω_μ ×ˢ h3Tube V_tgt rZ_t rTh_t))
    (hΦInv_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => ΦInv p.1 p.2) (Ω_μ ×ˢ h3Tube V_src rZ_s rTh_s))
    (hχ_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ p.1 p.2) (Ω_μ ×ˢ V_tgt))
    (hχInv_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χInv p.1 p.2) (Ω_μ ×ˢ V_src))
    (hlam_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => lam p.1 p.2) (Ω_μ ×ˢ V_tgt))
    (hJ_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => J p.1 p.2) (Ω_μ ×ˢ V_tgt))
    (hBase : ∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt,
      χ μ q ∈ V_src ∧ χInv μ (χ μ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
      (J μ q) ^ 2 =
        fderiv ℂ (fun w : H3ModQ => χ μ w 0) q ![1, 0] *
        fderiv ℂ (fun w : H3ModQ => χ μ w 1) q ![0, 1] -
        fderiv ℂ (fun w : H3ModQ => χ μ w 0) q ![0, 1] *
        fderiv ℂ (fun w : H3ModQ => χ μ w 1) q ![1, 0])
    (hPhase : ∀ μ ∈ Ω_μ,
      Set.MapsTo (Φ μ) (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ΦInv μ (Φ μ pt) = pt) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
        Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 →
        Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0])))
    (hψ_sh : ∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) (ψ μ) (Φ μ))
    (hψ_fam : ∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E_μ → F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      (∀ μ ∈ Ω_μ, Set.MapsTo (Φ μ) V2 V1) →
      h2FamilyIsAnalytic m Ω_μ V1 P → h2FamilyIsAnalytic m Ω_μ V2 (fun μ => ψ μ (P μ)))
    (hOΩr : IsOpen Ω_r) (hμ0r : μ0 ∈ Ω_r) (hΩr_sub : Ω_r ⊆ Ω_μ)
    (hρr_p : 0 < ρ_r) (hrZr_p : 0 < rZ_r) (hrThr_p : 0 < rTh_r)
    (hrZr_le : rZ_r ≤ rZ_s) (hrThr_le : rTh_r ≤ rTh_s)
    (hBr_sub_Vs : Metric.ball (χ μ0 q0) ρ_r ⊆ V_src)
    (hχInv_r : ∀ μ ∈ Ω_r, ∀ q ∈ Metric.ball (χ μ0 q0) ρ_r, χInv μ q ∈ V_tgt ∧ χ μ (χInv μ q) = q)
    (hΦInv_r : ∀ μ ∈ Ω_r,
      Set.MapsTo (ΦInv μ) (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r) (h3Tube V_tgt rZ_t rTh_t) ∧
      (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, Φ μ (ΦInv μ z) = z) ∧
      (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
        ΦInv μ (z.1, c • z.2) = ((ΦInv μ z).1, c • (ΦInv μ z).2)) ∧
      (∀ q ∈ Metric.ball (χ μ0 q0) ρ_r, ∀ t : ℂ, t ≠ 0 →
        ΦInv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χInv μ q 0, χInv μ q 1], ![(lam μ (χInv μ q))⁻¹ * t, 0, 0]))) :
    let q1 : E_μ → H3ModQ := fun μ => χ μ q0
    let A : E_μ → Matrix (Fin 2) (Fin 2) ℂ := fun μ => g2JacQ (χ μ) q0
    let lam0 : E_μ → ℂ := fun μ => lam μ q0
    let J0 : E_μ → ℂ := fun μ => J μ q0
    let M : E_μ → Matrix (Fin 3) (Fin 3) ℂ := fun μ => h4b2bBlockMat (lam0 μ) (A μ)
    let Minv : E_μ → Matrix (Fin 3) (Fin 3) ℂ := fun μ => h4b2bBlockMat (lam0 μ)⁻¹ (A μ)⁻¹
    let Φ1 : E_μ → F1PhasePt → F1PhasePt := fun μ pt =>
      h4LinearBasePhase (Minv μ) (h2ContactTransPhase (0, -q1 μ, 0) (Φ μ (h2ContactTransPhase (0, q0, 0) pt)))
    let Φ1Inv : E_μ → F1PhasePt → F1PhasePt := fun μ pt =>
      h2ContactTransPhase (0, -q0, 0) (ΦInv μ (h2ContactTransPhase (0, q1 μ, 0) (h4LinearBasePhase (M μ) pt)))
    let χ1 : E_μ → H3ModQ → H3ModQ := fun μ q => (A μ)⁻¹.mulVec (χ μ (q + q0) - q1 μ)
    let χ1Inv : E_μ → H3ModQ → H3ModQ := fun μ q => χInv μ ((A μ).mulVec q + q1 μ) - q0
    let lam1 : E_μ → H3ModQ → ℂ := fun μ q => (lam0 μ)⁻¹ * lam μ (q + q0)
    let J1 : E_μ → H3ModQ → ℂ := fun μ q => (J0 μ)⁻¹ * J μ (q + q0)
    let ψ1 : E_μ → F1ZSym → F1ZSym := fun μ P =>
      h2ContactTransOpLift (0, q0, 0) (ψ μ (h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) P)))
    (∀ μ ∈ Ω_μ, (A μ).det = (J0 μ) ^ 2 ∧ (A μ).det ≠ 0) ∧
    AnalyticOnNhd ℂ q1 Ω_μ ∧ AnalyticOnNhd ℂ lam0 Ω_μ ∧ AnalyticOnNhd ℂ J0 Ω_μ ∧
    (∀ i j : Fin 2, AnalyticOnNhd ℂ (fun μ => A μ i j) Ω_μ) ∧
    (∀ i j : Fin 2, AnalyticOnNhd ℂ (fun μ => (A μ)⁻¹ i j) Ω_μ) ∧
    (∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => M μ i j) Ω_μ) ∧
    (∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => Minv μ i j) Ω_μ) ∧
    AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => h4LinearBasePhase (Minv p.1) (h2ContactTransPhase (0, -q1 p.1, 0) p.2)) (Ω_μ ×ˢ Set.univ) ∧
    ∃ (Ω_1 : Set E_μ) (r0 ρVt : ℝ),
      IsOpen Ω_1 ∧ μ0 ∈ Ω_1 ∧ Ω_1 ⊆ Ω_r ∧ 0 < r0 ∧ 0 < ρVt ∧ r0 ≤ ρVt ∧ Metric.ball q0 ρVt ⊆ V_tgt ∧
      Set.MapsTo (h2ContactTransPhase (0, q0, 0)) (h2ConicTube 0 r0) (h3Tube V_tgt rZ_t rTh_t) ∧
      (∀ μ ∈ Ω_1, Set.MapsTo (fun pt => h2ContactTransPhase (0, q1 μ, 0) (h4LinearBasePhase (M μ) pt))
        (h2ConicTube 0 r0) (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r)) ∧
      (∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_1 (h2ConicTube 0 r0) (fun μ => ψ1 μ (f1ZCoordY i))) ∧
      AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1 p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0) ∧
      AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1Inv p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0) ∧
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0) ∧
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1Inv p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0) ∧
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => lam1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0) ∧
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => J1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0) ∧
      (∀ μ ∈ Ω_1, χ1 μ 0 = 0 ∧ g2JacQ (χ1 μ) 0 = 1 ∧ lam1 μ 0 = 1 ∧ J1 μ 0 = 1) ∧
      (∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0,
        lam1 μ q ≠ 0 ∧ J1 μ q ≠ 0 ∧ (J1 μ q) ^ 2 = (g2JacQ (χ1 μ) q).det ∧
        (χ1 μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1Inv μ (χ1 μ q) = q) ∧
        (χ1Inv μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1 μ (χ1Inv μ q) = q)) ∧
      (∀ μ ∈ Ω_1,
        (∀ pt ∈ h2ConicTube 0 r0,
          (Φ1 μ pt ∈ h2ConicTube 0 r0 → Φ1Inv μ (Φ1 μ pt) = pt) ∧
          (Φ1Inv μ pt ∈ h2ConicTube 0 r0 → Φ1 μ (Φ1Inv μ pt) = pt)) ∧
        (∀ pt ∈ h2ConicTube 0 r0, ∀ c : ℂ, c ≠ 0 →
          Φ1 μ (pt.1, c • pt.2) = ((Φ1 μ pt).1, c • (Φ1 μ pt).2) ∧
          Φ1Inv μ (pt.1, c • pt.2) = ((Φ1Inv μ pt).1, c • (Φ1Inv μ pt).2)) ∧
        (∀ pt ∈ h2ConicTube 0 r0, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (Φ1 μ pt).2 a * (fderiv ℂ (Φ1 μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ q ∈ Metric.ball (0 : H3ModQ) r0, ∀ t : ℂ, t ≠ 0 →
          Φ1 μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1 μ q 0, χ1 μ q 1], ![lam1 μ q * t, 0, 0]) ∧
          Φ1Inv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1Inv μ q 0, χ1Inv μ q 1], ![(lam1 μ (χ1Inv μ q))⁻¹ * t, 0, 0]))) := by
  intro q1 A lam0 J0 M Minv Φ1 Φ1Inv χ1 χ1Inv lam1 J1 ψ1
  have hOU_src : IsOpen (h3Tube V_src rZ_s rTh_s) := h4b2b_isOpen_h3Tube hOVs rZ_s rTh_s
  have hCU_src : f1IsConic (h3Tube V_src rZ_s rTh_s) := h4b2b_isConic_h3Tube V_src rZ_s rTh_s
  have hOU_tgt : IsOpen (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isOpen_h3Tube hOVt rZ_t rTh_t
  have hCU_tgt : f1IsConic (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isConic_h3Tube V_tgt rZ_t rTh_t
  have hlam00_ne : lam μ0 q0 ≠ 0 := (hBase μ0 hμ0 q0 hq0).2.2.1
  have hDetA : ∀ μ ∈ Ω_μ, (A μ).det = (J0 μ) ^ 2 ∧ (A μ).det ≠ 0 := fun μ hμ => by
    have h := hBase μ hμ q0 hq0
    have hdet : (A μ).det = (J0 μ) ^ 2 := by
      rw [h.2.2.2.2]; simp [A, g2JacQ, Matrix.det_fin_two, h4b2b_piSingle_fin2.1, h4b2b_piSingle_fin2.2]
    exact ⟨hdet, by rw [hdet]; exact pow_ne_zero 2 h.2.2.2.1⟩
  have hq1_ana : AnalyticOnNhd ℂ q1 Ω_μ := fun μ hμ =>
    AnalyticAt.comp (f := fun ν : E_μ => (ν, q0)) (hχ_ana (μ, q0) ⟨hμ, hq0⟩)
      (h4b2b_analyticAt_prod analyticAt_id analyticAt_const)
  have hlam0_ana : AnalyticOnNhd ℂ lam0 Ω_μ := fun μ hμ =>
    AnalyticAt.comp (f := fun ν : E_μ => (ν, q0)) (hlam_ana (μ, q0) ⟨hμ, hq0⟩)
      (h4b2b_analyticAt_prod analyticAt_id analyticAt_const)
  have hJ0_ana : AnalyticOnNhd ℂ J0 Ω_μ := fun μ hμ =>
    AnalyticAt.comp (f := fun ν : E_μ => (ν, q0)) (hJ_ana (μ, q0) ⟨hμ, hq0⟩)
      (h4b2b_analyticAt_prod analyticAt_id analyticAt_const)
  have hA_ana : ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun μ => A μ i j) Ω_μ := fun i j μ hμ => by
    have hχi : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ p.1 p.2 i) (Ω_μ ×ˢ V_tgt) := fun p hp =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _).comp (hχ_ana p hp)
    have hdir := ((ContinuousLinearMap.apply ℂ ℂ ((0 : E_μ), Pi.single j 1)).analyticAt _).comp
      (hχi (μ, q0) ⟨hμ, hq0⟩).fderiv
    have hcomp := AnalyticAt.comp (f := fun ν : E_μ => (ν, q0)) hdir
      (h4b2b_analyticAt_prod analyticAt_id analyticAt_const)
    have hev : (fun ν : E_μ => fderiv ℂ (fun p : E_μ × H3ModQ => χ p.1 p.2 i) (ν, q0) (0, Pi.single j 1)) =ᶠ[𝓝 μ]
        fun ν => A ν i j :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_μ, hOΩ.mem_nhds hμ, fun ν hν =>
        (h4b2b_fderiv_mk_right (hχi (ν, q0) ⟨hν, hq0⟩).differentiableAt (Pi.single j 1)).symm⟩
    exact hcomp.congr hev
  have hAinv_ana : ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun μ => (A μ)⁻¹ i j) Ω_μ := fun i j μ hμ => by
    have hdet_ana : AnalyticAt ℂ (fun ν => (J0 ν) ^ 2) μ := (hJ0_ana μ hμ).pow 2
    have hdet_ne : (J0 μ) ^ 2 ≠ 0 := pow_ne_zero 2 (hBase μ hμ q0 hq0).2.2.2.1
    have hraw : AnalyticAt ℂ (fun ν => ((J0 ν) ^ 2)⁻¹ * (!![A ν 1 1, -A ν 0 1; -A ν 1 0, A ν 0 0] i j)) μ := by
      refine (hdet_ana.inv hdet_ne).mul ?_
      fin_cases i <;> fin_cases j
      · exact hA_ana 1 1 μ hμ
      · exact (hA_ana 0 1 μ hμ).neg
      · exact (hA_ana 1 0 μ hμ).neg
      · exact hA_ana 0 0 μ hμ
    exact hraw.congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_μ, hOΩ.mem_nhds hμ, fun ν hν => by
      dsimp only; rw [h4b2b_inv_fin2 (hDetA ν hν).2, (hDetA ν hν).1]; rfl⟩)
  have hM_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => M μ i j) Ω_μ := fun i j μ hμ => by
    fin_cases i <;> fin_cases j
    · exact (hlam0_ana μ hμ).inv (hBase μ hμ q0 hq0).2.2.1
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hA_ana 0 0 μ hμ
    · exact hA_ana 0 1 μ hμ
    · exact analyticAt_const
    · exact hA_ana 1 0 μ hμ
    · exact hA_ana 1 1 μ hμ
  have hMinv_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => Minv μ i j) Ω_μ := fun i j μ hμ => by
    fin_cases i <;> fin_cases j
    · exact (hlam0_ana μ hμ).congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_μ, hOΩ.mem_nhds hμ, fun ν _ => by
        simp [Minv, h4b2bBlockMat]⟩)
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hAinv_ana 0 0 μ hμ
    · exact hAinv_ana 0 1 μ hμ
    · exact analyticAt_const
    · exact hAinv_ana 1 0 μ hμ
    · exact hAinv_ana 1 1 μ hμ
  -- Shrink (Ω_1, r0) so T_tgt(U0) ⊆ U_tgt and T_src(M(U0)) ⊆ U_r!
  have hOU_r : IsOpen (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r) := h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_r rTh_r
  have hCU_r : f1IsConic (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r) := h4b2b_isConic_h3Tube _ rZ_r rTh_r
  have hTM_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => h2ContactTransPhase (0, q1 p.1, 0) (h4LinearBasePhase (M p.1) p.2))
      (Ω_μ ×ˢ Set.univ) := fun p hp => by
    have hM1 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => (M z.1).mulVec z.2.1 i) p := fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact ((((hM_ana i 0 p.1 hp.1).comp analyticAt_fst).mul
          (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)).add
        (((hM_ana i 1 p.1 hp.1).comp analyticAt_fst).mul
          (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p))).add
        (((hM_ana i 2 p.1 hp.1).comp analyticAt_fst).mul
          (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p))
    have hM2 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => ((M z.1)⁻¹.transpose.mulVec z.2.2) i) p := fun i => by
      have hev : (fun z : E_μ × F1PhasePt => (Minv z.1).transpose.mulVec z.2.2 i) =ᶠ[𝓝 p]
          fun z => ((M z.1)⁻¹.transpose.mulVec z.2.2) i :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_μ ×ˢ Set.univ, (hOΩ.prod isOpen_univ).mem_nhds hp, fun z hz => by
          dsimp only; rw [(h4b2b_blockMat_inv (hBase z.1 hz.1 q0 hq0).2.2.1 (hDetA z.1 hz.1).2).1]⟩
      refine AnalyticAt.congr ?_ hev
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
      exact ((((hMinv_ana 0 i p.1 hp.1).comp analyticAt_fst).mul
          (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)).add
        (((hMinv_ana 1 i p.1 hp.1).comp analyticAt_fst).mul
          (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p))).add
        (((hMinv_ana 2 i p.1 hp.1).comp analyticAt_fst).mul
          (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p))
    have hq1_i : ∀ i : Fin 2, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => q1 z.1 i) p := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _).comp ((hq1_ana p.1 hp.1).comp analyticAt_fst)
    have hEq : (fun z : E_μ × F1PhasePt => h2ContactTransPhase (0, q1 z.1, 0) (h4LinearBasePhase (M z.1) z.2)) =
        fun z => (![(M z.1).mulVec z.2.1 0, (M z.1).mulVec z.2.1 1 + q1 z.1 0, (M z.1).mulVec z.2.1 2 + q1 z.1 1],
          ![((M z.1)⁻¹.transpose.mulVec z.2.2) 0, ((M z.1)⁻¹.transpose.mulVec z.2.2) 1, ((M z.1)⁻¹.transpose.mulVec z.2.2) 2]) := by
      funext z; refine Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase, h4LinearBasePhase])
        (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h4LinearBasePhase])
    rw [hEq]
    exact h4b2b_analyticAt_prod
      (h4b2b_analyticAt_fin3 (hM1 0) ((hM1 1).add (hq1_i 0)) ((hM1 2).add (hq1_i 1)))
      (h4b2b_analyticAt_fin3 (hM2 0) (hM2 1) (hM2 2))
  have hMinvT_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => h4LinearBasePhase (Minv p.1) (h2ContactTransPhase (0, -q1 p.1, 0) p.2))
      (Ω_μ ×ˢ Set.univ) := fun p hp => by
    have hT_ana : AnalyticAt ℂ (fun z : E_μ × F1PhasePt => h2ContactTransPhase (0, -q1 z.1, 0) z.2) p := by
      have hq1_i : ∀ i : Fin 2, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => -q1 z.1 i) p := fun i =>
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _).comp ((hq1_ana p.1 hp.1).comp analyticAt_fst)).neg
      have hEqT : (fun z : E_μ × F1PhasePt => h2ContactTransPhase (0, -q1 z.1, 0) z.2) =
          fun z => (![z.2.1 0, z.2.1 1 + (-q1 z.1 0), z.2.1 2 + (-q1 z.1 1)], ![z.2.2 0, z.2.2 1, z.2.2 2]) := by
        funext z; refine Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
          (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])
      rw [hEqT]
      exact h4b2b_analyticAt_prod
        (h4b2b_analyticAt_fin3
          (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)
          ((((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p).add (hq1_i 0))
          ((((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p).add (hq1_i 1)))
        (h4b2b_analyticAt_fin3
          (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)
          (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)
          (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p))
    have hT1 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => (h2ContactTransPhase (0, -q1 z.1, 0) z.2).1 i) p := fun i =>
      (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp hT_ana
    have hT2 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => (h2ContactTransPhase (0, -q1 z.1, 0) z.2).2 i) p := fun i =>
      (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hT_ana
    have hR1 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => (Minv z.1).mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).1 i) p := fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact ((((hMinv_ana i 0 p.1 hp.1).comp analyticAt_fst).mul (hT1 0)).add
        (((hMinv_ana i 1 p.1 hp.1).comp analyticAt_fst).mul (hT1 1))).add
        (((hMinv_ana i 2 p.1 hp.1).comp analyticAt_fst).mul (hT1 2))
    have hR2 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => ((Minv z.1)⁻¹.transpose.mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).2) i) p := fun i => by
      have hev : (fun z : E_μ × F1PhasePt => (M z.1).transpose.mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).2 i) =ᶠ[𝓝 p]
          fun z => ((Minv z.1)⁻¹.transpose.mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).2) i :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_μ ×ˢ Set.univ, (hOΩ.prod isOpen_univ).mem_nhds hp, fun z hz => by
          dsimp only; rw [(h4b2b_blockMat_inv (hBase z.1 hz.1 q0 hq0).2.2.1 (hDetA z.1 hz.1).2).2]⟩
      refine AnalyticAt.congr ?_ hev
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
      exact ((((hM_ana 0 i p.1 hp.1).comp analyticAt_fst).mul (hT2 0)).add
        (((hM_ana 1 i p.1 hp.1).comp analyticAt_fst).mul (hT2 1))).add
        (((hM_ana 2 i p.1 hp.1).comp analyticAt_fst).mul (hT2 2))
    have hEqR : (fun z : E_μ × F1PhasePt => h4LinearBasePhase (Minv z.1) (h2ContactTransPhase (0, -q1 z.1, 0) z.2)) =
        fun z => (![(Minv z.1).mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).1 0,
            (Minv z.1).mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).1 1,
            (Minv z.1).mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).1 2],
          ![((Minv z.1)⁻¹.transpose.mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).2) 0,
            ((Minv z.1)⁻¹.transpose.mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).2) 1,
            ((Minv z.1)⁻¹.transpose.mulVec (h2ContactTransPhase (0, -q1 z.1, 0) z.2).2) 2]) := by
      funext z; refine Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl)
    rw [hEqR]
    exact h4b2b_analyticAt_prod (h4b2b_analyticAt_fin3 (hR1 0) (hR1 1) (hR1 2))
      (h4b2b_analyticAt_fin3 (hR2 0) (hR2 1) (hR2 2))
  obtain ⟨Ω_1, r_tm, hOΩ1, hμ01, hΩ1_r, hrtm_p, _, _, _, hTM_maps⟩ := h4b2b_conic_tube_shrink
    hOΩr isOpen_univ hμ0r (Set.mem_univ (0 : H3ModQ)) zero_lt_one zero_lt_one hOU_r hCU_r
    (hTM_ana (μ0, (![0, 0, 0], ![1, 0, 0])) ⟨hμ0, trivial⟩).continuousAt
    (fun μ _ pt _ c _ => by rw [h4b2b_linearBasePhase_homog, h4b2b_contactTransPhase_zero_homog])
    (by
      dsimp only [M, lam0]
      rw [h4b2b_linearBasePhase_L0 hlam00_ne (hDetA μ0 hμ0).2 (0 : H3ModQ) 1,
        h4b2b_contactTransPhase_zero_L0]
      refine ⟨by simpa using hlam00_ne, ?_, by simp [hrZr_p], by simp [hrThr_p], by simp [hrThr_p]⟩
      simpa [h3BaseQ, q1, show (![χ μ0 q0 0, χ μ0 q0 1] : H3ModQ) = χ μ0 q0 from funext fun i => by fin_cases i <;> rfl] using
        (Metric.mem_ball_self hρr_p : χ μ0 q0 ∈ Metric.ball (χ μ0 q0) ρ_r))
  have hΩ1_μ : Ω_1 ⊆ Ω_μ := hΩ1_r.trans hΩr_sub
  obtain ⟨ρVt, hρVt_p, hρVt_sub⟩ := Metric.isOpen_iff.mp hOVt q0 hq0
  let r0 : ℝ := min (min r_tm ρVt) (min rZ_t rTh_t)
  have hr0_p : 0 < r0 := lt_min (lt_min hrtm_p hρVt_p) (lt_min hrZt hrTht)
  have hr0_tm : r0 ≤ r_tm := (min_le_left _ _).trans (min_le_left _ _)
  have hr0_Vt : r0 ≤ ρVt := (min_le_left _ _).trans (min_le_right _ _)
  have hr0_Zt : r0 ≤ rZ_t := (min_le_right _ _).trans (min_le_left _ _)
  have hr0_Tht : r0 ≤ rTh_t := (min_le_right _ _).trans (min_le_right _ _)
  have hTt_maps_0 : Set.MapsTo (h2ContactTransPhase (0, q0, 0)) (h2ConicTube 0 r0) (h3Tube V_tgt rZ_t rTh_t) := fun pt hpt => by
    rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p] at hpt
    refine ⟨hpt.1, hρVt_sub (Metric.mem_ball.mpr ?_), ?_, ?_, ?_⟩
    · have hq : ‖h3BaseQ pt‖ < r0 := by simpa [Metric.mem_ball, dist_zero_right] using hpt.2.1
      have hsub : h3BaseQ (h2ContactTransPhase (0, q0, 0) pt) - q0 = h3BaseQ pt :=
        funext fun i => by fin_cases i <;> simp [h3BaseQ, h2ContactTransPhase, h2ContactTransBase]
      rw [dist_eq_norm, hsub]; exact hq.trans_le hr0_Vt
    · simpa [h2ContactTransPhase, h2ContactTransBase] using hpt.2.2.1.trans_le hr0_Zt
    · simpa [h2ContactTransPhase] using hpt.2.2.2.1.trans_le hr0_Tht
    · simpa [h2ContactTransPhase] using hpt.2.2.2.2.trans_le hr0_Tht
  have hTM_maps_0 : ∀ μ ∈ Ω_1, Set.MapsTo (fun pt => h2ContactTransPhase (0, q1 μ, 0) (h4LinearBasePhase (M μ) pt))
      (h2ConicTube 0 r0) (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r) := fun μ hμ pt hpt => by
    rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p] at hpt
    exact hTM_maps μ hμ ⟨hpt.1, Metric.ball_subset_ball hr0_tm hpt.2.1,
      hpt.2.2.1.trans_le hr0_tm, hpt.2.2.2.1.trans_le hr0_tm, hpt.2.2.2.2.trans_le hr0_tm⟩
  have hUr_sub_Us : h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r ⊆ h3Tube V_src rZ_s rTh_s := fun pt hpt =>
    ⟨hpt.1, hBr_sub_Vs hpt.2.1, hpt.2.2.1.trans_le hrZr_le,
      hpt.2.2.2.1.trans_le hrThr_le, hpt.2.2.2.2.trans_le hrThr_le⟩
  have hAq_mem_Br : ∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0,
      (A μ).mulVec q + q1 μ ∈ Metric.ball (χ μ0 q0) ρ_r := fun μ hμ q hq => by
    have hpt : ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ h2ConicTube 0 r0 := by
      rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]
      exact ⟨one_ne_zero, by simpa [h3BaseQ, show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq,
        by simp [hr0_p], by simp [hr0_p], by simp [hr0_p]⟩
    have hm := (hTM_maps_0 μ hμ hpt).2.1
    dsimp only [M, lam0] at hm
    rw [h4b2b_linearBasePhase_L0 (hBase μ (hΩ1_μ hμ) q0 hq0).2.2.1 (hDetA μ (hΩ1_μ hμ)).2 q 1,
      h4b2b_contactTransPhase_zero_L0] at hm
    simpa [h3BaseQ, show (![(A μ).mulVec q 0 + q1 μ 0, (A μ).mulVec q 1 + q1 μ 1] : H3ModQ) = (A μ).mulVec q + q1 μ from
      funext fun i => by fin_cases i <;> rfl] using hm
  -- Verify coordinate-family analyticity hψ1_coord via 3 constant-symbol calls to hψ_fam!
  have hψYj_fam : ∀ j : Fin 3, h2FamilyIsAnalytic 0 Ω_μ (h3Tube V_tgt rZ_t rTh_t) (fun μ => ψ μ (f1ZCoordY j)) :=
    fun j => hψ_fam (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) 0 (fun _ => f1ZCoordY j)
      hOU_src hCU_src Set.Subset.rfl hOU_tgt hCU_tgt Set.Subset.rfl
      (fun μ hμ => (hPhase μ hμ).1)
      (h4b2b_const_sym_fam hOΩ ((hA.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hOU_src hCU_src).2.1 j))
  have hψOne_fam : h2FamilyIsAnalytic 0 Ω_μ (h3Tube V_tgt rZ_t rTh_t) (fun μ => ψ μ f1ZOne) :=
    hψ_fam (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) 0 (fun _ => f1ZOne)
      hOU_src hCU_src Set.Subset.rfl hOU_tgt hCU_tgt Set.Subset.rfl
      (fun μ hμ => (hPhase μ hμ).1)
      (h4b2b_const_sym_fam hOΩ (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hOU_src hCU_src).1)
  have hψ1_coord : ∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_1 (h2ConicTube 0 r0) (fun μ => ψ1 μ (f1ZCoordY i)) := by
    intro i
    have hMid_fam : h2FamilyIsAnalytic 0 Ω_1 (h3Tube V_tgt rZ_t rTh_t)
        (fun μ => ψ μ (h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) (f1ZCoordY i)))) := by
      have hY_fam : ∀ j : Fin 3, h2FamilyIsAnalytic 0 Ω_1 (h3Tube V_tgt rZ_t rTh_t) (fun μ => ψ μ (f1ZCoordY j)) :=
        fun j => h4b2b_fam_mono hOΩ1 hΩ1_μ hOU_tgt hCU_tgt Set.Subset.rfl (hψYj_fam j)
      have h1_fam : h2FamilyIsAnalytic 0 Ω_1 (h3Tube V_tgt rZ_t rTh_t) (fun μ => ψ μ f1ZOne) :=
        h4b2b_fam_mono hOΩ1 hΩ1_μ hOU_tgt hCU_tgt Set.Subset.rfl hψOne_fam
      fin_cases i
      · refine h4b2b_fam_congr (h4b2b_fam_smul (hlam0_ana.mono hΩ1_μ) (hY_fam 0)) fun μ hμ => ?_
        have hloc := hψ_sh μ (hΩ1_μ hμ) _ _ hOU_src hCU_src Set.Subset.rfl hOU_tgt hCU_tgt Set.Subset.rfl (hPhase μ (hΩ1_μ hμ)).1
        have heq_sym : h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) (f1ZCoordY 0)) =
            f1ZSmul (lam0 μ) (f1ZCoordY 0) := by
          funext d y p
          simp [h2ContactTransOpLift, h2ContactTransPhase, h2ContactTransBase, h4LinearBaseOp, Minv, h4b2bBlockMat,
            f1ZCoordY, f1ZSmul, f1OfDrop, f1DropQ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change f1ZEqOn _ _ (ψ μ (h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) (f1ZCoordY 0))))
        rw [heq_sym]; exact fun d q hq => (hloc.2.2.2.1 (lam0 μ) (f1ZCoordY 0) d q hq).symm
      · let c1 : E_μ → ℂ := fun μ => (A μ)⁻¹ 0 0
        let c2 : E_μ → ℂ := fun μ => (A μ)⁻¹ 0 1
        let c0 : E_μ → ℂ := fun μ => -(c1 μ * q1 μ 0 + c2 μ * q1 μ 1)
        have hc0 : AnalyticOnNhd ℂ c0 Ω_1 := fun μ hμ =>
          ((((hAinv_ana 0 0 μ (hΩ1_μ hμ)).mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt _).comp (hq1_ana μ (hΩ1_μ hμ)))).add
            ((hAinv_ana 0 1 μ (hΩ1_μ hμ)).mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt _).comp (hq1_ana μ (hΩ1_μ hμ)))))).neg
        refine h4b2b_fam_congr
          (h4b2b_fam_add (h4b2b_fam_add (h4b2b_fam_smul ((hAinv_ana 0 0).mono hΩ1_μ) (hY_fam 1))
            (h4b2b_fam_smul ((hAinv_ana 0 1).mono hΩ1_μ) (hY_fam 2))) (h4b2b_fam_smul hc0 h1_fam)) fun μ hμ => ?_
        have hloc := hψ_sh μ (hΩ1_μ hμ) _ _ hOU_src hCU_src Set.Subset.rfl hOU_tgt hCU_tgt Set.Subset.rfl (hPhase μ (hΩ1_μ hμ)).1
        have heq_sym : h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) (f1ZCoordY 1)) =
            f1ZAdd (f1ZAdd (f1ZSmul (c1 μ) (f1ZCoordY 1)) (f1ZSmul (c2 μ) (f1ZCoordY 2))) (f1ZSmul (c0 μ) f1ZOne) := by
          funext d y p
          simp only [h2ContactTransOpLift, h2ContactTransPhase, h2ContactTransBase, h4LinearBaseOp, Minv, h4b2bBlockMat,
            f1ZAdd, f1ZSmul, f1ZCoordY, f1ZOne, f1OfDrop, f1DropQ0, f1DropOne, c1, c2, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          split_ifs <;> (simp; try ring)
        change f1ZEqOn _ _ (ψ μ (h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) (f1ZCoordY 1))))
        rw [heq_sym]
        intro d q hq
        have h1 := hloc.2.2.1 (f1ZAdd (f1ZSmul (c1 μ) (f1ZCoordY 1)) (f1ZSmul (c2 μ) (f1ZCoordY 2))) (f1ZSmul (c0 μ) f1ZOne) d q hq
        have h2 := hloc.2.2.1 (f1ZSmul (c1 μ) (f1ZCoordY 1)) (f1ZSmul (c2 μ) (f1ZCoordY 2)) d q hq
        have hs1 := hloc.2.2.2.1 (c1 μ) (f1ZCoordY 1) d q hq
        have hs2 := hloc.2.2.2.1 (c2 μ) (f1ZCoordY 2) d q hq
        have hs0 := hloc.2.2.2.1 (c0 μ) f1ZOne d q hq
        simp only [f1ZAdd, f1ZSmul] at h1 h2 hs1 hs2 hs0 ⊢; rw [h1, h2, hs1, hs2, hs0]
      · let c1 : E_μ → ℂ := fun μ => (A μ)⁻¹ 1 0
        let c2 : E_μ → ℂ := fun μ => (A μ)⁻¹ 1 1
        let c0 : E_μ → ℂ := fun μ => -(c1 μ * q1 μ 0 + c2 μ * q1 μ 1)
        have hc0 : AnalyticOnNhd ℂ c0 Ω_1 := fun μ hμ =>
          ((((hAinv_ana 1 0 μ (hΩ1_μ hμ)).mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt _).comp (hq1_ana μ (hΩ1_μ hμ)))).add
            ((hAinv_ana 1 1 μ (hΩ1_μ hμ)).mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt _).comp (hq1_ana μ (hΩ1_μ hμ)))))).neg
        refine h4b2b_fam_congr
          (h4b2b_fam_add (h4b2b_fam_add (h4b2b_fam_smul ((hAinv_ana 1 0).mono hΩ1_μ) (hY_fam 1))
            (h4b2b_fam_smul ((hAinv_ana 1 1).mono hΩ1_μ) (hY_fam 2))) (h4b2b_fam_smul hc0 h1_fam)) fun μ hμ => ?_
        have hloc := hψ_sh μ (hΩ1_μ hμ) _ _ hOU_src hCU_src Set.Subset.rfl hOU_tgt hCU_tgt Set.Subset.rfl (hPhase μ (hΩ1_μ hμ)).1
        have heq_sym : h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) (f1ZCoordY 2)) =
            f1ZAdd (f1ZAdd (f1ZSmul (c1 μ) (f1ZCoordY 1)) (f1ZSmul (c2 μ) (f1ZCoordY 2))) (f1ZSmul (c0 μ) f1ZOne) := by
          funext d y p
          simp only [h2ContactTransOpLift, h2ContactTransPhase, h2ContactTransBase, h4LinearBaseOp, Minv, h4b2bBlockMat,
            f1ZAdd, f1ZSmul, f1ZCoordY, f1ZOne, f1OfDrop, f1DropQ0, f1DropOne, c1, c2, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          split_ifs <;> (simp; try ring)
        change f1ZEqOn _ _ (ψ μ (h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) (f1ZCoordY 2))))
        rw [heq_sym]
        intro d q hq
        have h1 := hloc.2.2.1 (f1ZAdd (f1ZSmul (c1 μ) (f1ZCoordY 1)) (f1ZSmul (c2 μ) (f1ZCoordY 2))) (f1ZSmul (c0 μ) f1ZOne) d q hq
        have h2 := hloc.2.2.1 (f1ZSmul (c1 μ) (f1ZCoordY 1)) (f1ZSmul (c2 μ) (f1ZCoordY 2)) d q hq
        have hs1 := hloc.2.2.2.1 (c1 μ) (f1ZCoordY 1) d q hq
        have hs2 := hloc.2.2.2.1 (c2 μ) (f1ZCoordY 2) d q hq
        have hs0 := hloc.2.2.2.1 (c0 μ) f1ZOne d q hq
        simp only [f1ZAdd, f1ZSmul] at h1 h2 hs1 hs2 hs0 ⊢; rw [h1, h2, hs1, hs2, hs0]
    exact hB1.2.2.2.1 E_μ Ω_1 (h3Tube V_tgt rZ_t rTh_t) (h2ConicTube 0 r0) 0 (fun _ => (0, q0, 0)) _
      hOΩ1 analyticOnNhd_const (by rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r0 r0)
      (by rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]; exact h4b2b_isConic_h3Tube _ r0 r0)
      (fun _ _ q hq => hTt_maps_0 hq) hMid_fam
  -- Call hB1.1 ONCE to obtain (Ω_b, r_fin, u1, u1Inv) + joint holomorphy!
  have hOU0 : IsOpen (h2ConicTube 0 r0) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r0 r0
  have hCU0 : f1IsConic (h2ConicTube 0 r0) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]; exact h4b2b_isConic_h3Tube _ r0 r0
  have hΦ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1 p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0) := fun p hp => by
    have hTt_a : AnalyticAt ℂ (fun z : E_μ × F1PhasePt => (z.1, h2ContactTransPhase (0, q0, 0) z.2)) p := by
      have hEqT : (fun z : E_μ × F1PhasePt => (z.1, h2ContactTransPhase (0, q0, 0) z.2)) =
          fun z => (z.1, (![z.2.1 0, z.2.1 1 + q0 0, z.2.1 2 + q0 1], ![z.2.2 0, z.2.2 1, z.2.2 2])) := by
        funext z; refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
          (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase]))
      rw [hEqT]
      exact h4b2b_analyticAt_prod analyticAt_fst
        (h4b2b_analyticAt_prod
          (h4b2b_analyticAt_fin3
            (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)
            ((((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p).add analyticAt_const)
            ((((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p).add analyticAt_const))
          (h4b2b_analyticAt_fin3
            (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)
            (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)
            (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt p)))
    have hMid : AnalyticAt ℂ (fun z : E_μ × F1PhasePt => Φ z.1 (h2ContactTransPhase (0, q0, 0) z.2)) p :=
      AnalyticAt.comp (g := fun z : E_μ × F1PhasePt => Φ z.1 z.2) (f := fun z : E_μ × F1PhasePt => (z.1, h2ContactTransPhase (0, q0, 0) z.2))
        (hΦ_ana (p.1, h2ContactTransPhase (0, q0, 0) p.2) ⟨hΩ1_μ hp.1, hTt_maps_0 hp.2⟩) hTt_a
    exact AnalyticAt.comp (g := fun z : E_μ × F1PhasePt => h4LinearBasePhase (Minv z.1) (h2ContactTransPhase (0, -q1 z.1, 0) z.2))
      (f := fun z : E_μ × F1PhasePt => (z.1, Φ z.1 (h2ContactTransPhase (0, q0, 0) z.2)))
      (hMinvT_ana (p.1, Φ p.1 (h2ContactTransPhase (0, q0, 0) p.2)) ⟨hΩ1_μ hp.1, trivial⟩)
      (h4b2b_analyticAt_prod analyticAt_fst hMid)
  have hΦ1Inv_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1Inv p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0) := fun p hp => by
    have hMid : AnalyticAt ℂ (fun z : E_μ × F1PhasePt => ΦInv z.1 (h2ContactTransPhase (0, q1 z.1, 0) (h4LinearBasePhase (M z.1) z.2))) p :=
      AnalyticAt.comp (g := fun z : E_μ × F1PhasePt => ΦInv z.1 z.2)
        (f := fun z : E_μ × F1PhasePt => (z.1, h2ContactTransPhase (0, q1 z.1, 0) (h4LinearBasePhase (M z.1) z.2)))
        (hΦInv_ana (p.1, h2ContactTransPhase (0, q1 p.1, 0) (h4LinearBasePhase (M p.1) p.2)) ⟨hΩ1_μ hp.1, hUr_sub_Us (hTM_maps_0 p.1 hp.1 hp.2)⟩)
        (h4b2b_analyticAt_prod analyticAt_fst (hTM_ana p ⟨hΩ1_μ hp.1, trivial⟩))
    have hTinv : ∀ w : F1PhasePt, AnalyticAt ℂ (fun z : F1PhasePt => h2ContactTransPhase (0, -q0, 0) z) w := fun w => by
      have hEqT : (fun z : F1PhasePt => h2ContactTransPhase (0, -q0, 0) z) =
          fun z => (![z.1 0, z.1 1 + (-q0 0), z.1 2 + (-q0 1)], ![z.2 0, z.2 1, z.2 2]) := by
        funext z; refine Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
          (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])
      rw [hEqT]
      exact h4b2b_analyticAt_prod
        (h4b2b_analyticAt_fin3
          (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt w)
          ((((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt w).add analyticAt_const)
          ((((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt w).add analyticAt_const))
        (h4b2b_analyticAt_fin3
          (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt w)
          (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt w)
          (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt w))
    exact AnalyticAt.comp (hTinv _) hMid
  have hχ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1 p.1 p.2) (Ω_1 ×ˢ Metric.ball 0 r0) := fun p hp => by
    have hq_mem : p.2 + q0 ∈ V_tgt := hρVt_sub (Metric.mem_ball.mpr (by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hp.2).trans_le hr0_Vt))
    have hχq : AnalyticAt ℂ (fun z : E_μ × H3ModQ => χ z.1 (z.2 + q0) - q1 z.1) p :=
      (AnalyticAt.comp (g := fun z : E_μ × H3ModQ => χ z.1 z.2) (f := fun z : E_μ × H3ModQ => (z.1, z.2 + q0))
        (hχ_ana (p.1, p.2 + q0) ⟨hΩ1_μ hp.1, hq_mem⟩)
        (h4b2b_analyticAt_prod analyticAt_fst (analyticAt_snd.add analyticAt_const))).sub
        (AnalyticAt.comp (f := fun z : E_μ × H3ModQ => z.1) (hq1_ana p.1 (hΩ1_μ hp.1)) analyticAt_fst)
    have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun z : E_μ × H3ModQ => (A z.1)⁻¹.mulVec (χ z.1 (z.2 + q0) - q1 z.1) i) p := fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((hAinv_ana i 0 p.1 (hΩ1_μ hp.1)).comp analyticAt_fst).mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt _).comp hχq)).add
        (((hAinv_ana i 1 p.1 (hΩ1_μ hp.1)).comp analyticAt_fst).mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt _).comp hχq))
    have heq : (fun z : E_μ × H3ModQ => χ1 z.1 z.2) = fun z => ![(A z.1)⁻¹.mulVec (χ z.1 (z.2 + q0) - q1 z.1) 0,
        (A z.1)⁻¹.mulVec (χ z.1 (z.2 + q0) - q1 z.1) 1] := funext fun z => funext fun i => by fin_cases i <;> rfl
    rw [heq]; exact h4b2b_analyticAt_fin2 (hc 0) (hc 1)
  have hχ1Inv_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1Inv p.1 p.2) (Ω_1 ×ˢ Metric.ball 0 r0) := fun p hp => by
    have hAq : AnalyticAt ℂ (fun z : E_μ × H3ModQ => (A z.1).mulVec z.2 + q1 z.1) p := by
      have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun z : E_μ × H3ModQ => (A z.1).mulVec z.2 i) p := fun i => by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact (((hA_ana i 0 p.1 (hΩ1_μ hp.1)).comp analyticAt_fst).mul
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℂ E_μ H3ModQ)).analyticAt p)).add
          (((hA_ana i 1 p.1 (hΩ1_μ hp.1)).comp analyticAt_fst).mul
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℂ E_μ H3ModQ)).analyticAt p))
      have heq : (fun z : E_μ × H3ModQ => (A z.1).mulVec z.2) =
          fun z => ![(A z.1).mulVec z.2 0, (A z.1).mulVec z.2 1] := funext fun z => funext fun i => by fin_cases i <;> rfl
      exact (heq ▸ h4b2b_analyticAt_fin2 (hc 0) (hc 1)).add
        (AnalyticAt.comp (f := fun z : E_μ × H3ModQ => z.1) (hq1_ana p.1 (hΩ1_μ hp.1)) analyticAt_fst)
    exact (AnalyticAt.comp (g := fun z : E_μ × H3ModQ => χInv z.1 z.2)
      (f := fun z : E_μ × H3ModQ => (z.1, (A z.1).mulVec z.2 + q1 z.1))
      (hχInv_ana (p.1, (A p.1).mulVec p.2 + q1 p.1) ⟨hΩ1_μ hp.1, hBr_sub_Vs (hAq_mem_Br p.1 hp.1 p.2 hp.2)⟩)
      (h4b2b_analyticAt_prod analyticAt_fst hAq)).sub analyticAt_const
  have hlam1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => lam1 p.1 p.2) (Ω_1 ×ˢ Metric.ball 0 r0) := fun p hp =>
    (AnalyticAt.comp (f := fun z : E_μ × H3ModQ => z.1) ((hlam0_ana p.1 (hΩ1_μ hp.1)).inv (hBase p.1 (hΩ1_μ hp.1) q0 hq0).2.2.1) analyticAt_fst).mul
      (AnalyticAt.comp (g := fun z : E_μ × H3ModQ => lam z.1 z.2) (f := fun z : E_μ × H3ModQ => (z.1, z.2 + q0))
        (hlam_ana (p.1, p.2 + q0) ⟨hΩ1_μ hp.1, hρVt_sub (Metric.mem_ball.mpr (by
          simpa [dist_eq_norm] using (Metric.mem_ball.mp hp.2).trans_le hr0_Vt))⟩)
        (h4b2b_analyticAt_prod analyticAt_fst (analyticAt_snd.add analyticAt_const)))
  have hJ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => J1 p.1 p.2) (Ω_1 ×ˢ Metric.ball 0 r0) := fun p hp =>
    (AnalyticAt.comp (f := fun z : E_μ × H3ModQ => z.1) ((hJ0_ana p.1 (hΩ1_μ hp.1)).inv (hBase p.1 (hΩ1_μ hp.1) q0 hq0).2.2.2.1) analyticAt_fst).mul
      (AnalyticAt.comp (g := fun z : E_μ × H3ModQ => J z.1 z.2) (f := fun z : E_μ × H3ModQ => (z.1, z.2 + q0))
        (hJ_ana (p.1, p.2 + q0) ⟨hΩ1_μ hp.1, hρVt_sub (Metric.mem_ball.mpr (by
          simpa [dist_eq_norm] using (Metric.mem_ball.mp hp.2).trans_le hr0_Vt))⟩)
        (h4b2b_analyticAt_prod analyticAt_fst (analyticAt_snd.add analyticAt_const)))
  have hχ1_jac : ∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0,
      g2JacQ (χ1 μ) q = (A μ)⁻¹ * g2JacQ (χ μ) (q + q0) := fun μ hμ q hq => by
    have hq_mem : q + q0 ∈ V_tgt := hρVt_sub (Metric.mem_ball.mpr (by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hq).trans_le hr0_Vt))
    have hχa : DifferentiableAt ℂ (χ μ) (q + q0) :=
      (AnalyticAt.comp (f := fun x : H3ModQ => (μ, x)) (hχ_ana (μ, q + q0) ⟨hΩ1_μ hμ, hq_mem⟩)
        (h4b2b_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt
    let LA : H3ModQ →L[ℂ] H3ModQ := (Matrix.toLin' (A μ)⁻¹).toContinuousLinearMap
    have hfd : HasFDerivAt (χ1 μ) (LA.comp (fderiv ℂ (χ μ) (q + q0))) q := by
      have h1 : HasFDerivAt (fun x : H3ModQ => χ μ (x + q0) - q1 μ) (fderiv ℂ (χ μ) (q + q0)) q :=
        (hχa.hasFDerivAt.comp q ((hasFDerivAt_id q).add_const q0)).sub_const (q1 μ)
      exact LA.hasFDerivAt.comp q h1
    ext i j
    have h1 := congrArg (fun L : H3ModQ →L[ℂ] ℂ => L (Pi.single j 1))
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp q hfd).fderiv)
    change fderiv ℂ (fun x : H3ModQ => χ1 μ x i) q (Pi.single j 1) = _ at h1
    have h2 : ∀ k : Fin 2, fderiv ℂ (χ μ) (q + q0) (Pi.single j 1) k = g2JacQ (χ μ) (q + q0) k j := fun k => by
      have hk := congrArg (fun L : H3ModQ →L[ℂ] ℂ => L (Pi.single j 1))
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) k).hasFDerivAt.comp (q + q0) hχa.hasFDerivAt).fderiv)
      exact hk.symm
    simpa [g2JacQ, LA, Matrix.toLin'_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, h2] using h1
  have hNorm0 : ∀ μ ∈ Ω_1, χ1 μ 0 = 0 ∧ g2JacQ (χ1 μ) 0 = 1 ∧ lam1 μ 0 = 1 ∧ J1 μ 0 = 1 := fun μ hμ =>
    ⟨by simp [χ1, q1],
     by rw [hχ1_jac μ hμ 0 (Metric.mem_ball_self hr0_p), zero_add]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hDetA μ (hΩ1_μ hμ)).2),
     by simp [lam1, lam0, inv_mul_cancel₀ (hBase μ (hΩ1_μ hμ) q0 hq0).2.2.1],
     by simp [J1, J0, inv_mul_cancel₀ (hBase μ (hΩ1_μ hμ) q0 hq0).2.2.2.1]⟩
  have hBase1 : ∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0,
      lam1 μ q ≠ 0 ∧ J1 μ q ≠ 0 ∧ (J1 μ q) ^ 2 = (g2JacQ (χ1 μ) q).det ∧
      (χ1 μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1Inv μ (χ1 μ q) = q) ∧
      (χ1Inv μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1 μ (χ1Inv μ q) = q) := by
    intro μ hμ q hq
    have hq_mem : q + q0 ∈ V_tgt := hρVt_sub (Metric.mem_ball.mpr (by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hq).trans_le hr0_Vt))
    have hB := hBase μ (hΩ1_μ hμ) (q + q0) hq_mem
    have hB0 := hBase μ (hΩ1_μ hμ) q0 hq0
    have hDetQ : (g2JacQ (χ μ) (q + q0)).det = (J μ (q + q0)) ^ 2 := by
      rw [hB.2.2.2.2]; simp [g2JacQ, Matrix.det_fin_two, h4b2b_piSingle_fin2.1, h4b2b_piSingle_fin2.2]
    refine ⟨mul_ne_zero (inv_ne_zero hB0.2.2.1) hB.2.2.1, mul_ne_zero (inv_ne_zero hB0.2.2.2.1) hB.2.2.2.1, ?_, ?_, ?_⟩
    · rw [hχ1_jac μ hμ q hq, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        (hDetA μ (hΩ1_μ hμ)).1, hDetQ]
      simp only [J1, J0]; ring
    · intro _
      simp only [χ1Inv, χ1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hDetA μ (hΩ1_μ hμ)).2),
        Matrix.one_mulVec, sub_add_cancel, hB.2.1, add_sub_cancel_right]
    · intro _
      have hInv := hχInv_r μ (hΩ1_r hμ) _ (hAq_mem_Br μ hμ q hq)
      simp only [χ1, χ1Inv, sub_add_cancel, hInv.2, add_sub_cancel_right, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hDetA μ (hΩ1_μ hμ)).2), Matrix.one_mulVec]
  have hPhase1 : ∀ μ ∈ Ω_1,
      (∀ pt ∈ h2ConicTube 0 r0,
        (Φ1 μ pt ∈ h2ConicTube 0 r0 → Φ1Inv μ (Φ1 μ pt) = pt) ∧
        (Φ1Inv μ pt ∈ h2ConicTube 0 r0 → Φ1 μ (Φ1Inv μ pt) = pt)) ∧
      (∀ pt ∈ h2ConicTube 0 r0, ∀ c : ℂ, c ≠ 0 →
        Φ1 μ (pt.1, c • pt.2) = ((Φ1 μ pt).1, c • (Φ1 μ pt).2) ∧
        Φ1Inv μ (pt.1, c • pt.2) = ((Φ1Inv μ pt).1, c • (Φ1Inv μ pt).2)) ∧
      (∀ pt ∈ h2ConicTube 0 r0, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ1 μ pt).2 a * (fderiv ℂ (Φ1 μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ Metric.ball (0 : H3ModQ) r0, ∀ t : ℂ, t ≠ 0 →
        Φ1 μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1 μ q 0, χ1 μ q 1], ![lam1 μ q * t, 0, 0]) ∧
        Φ1Inv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1Inv μ q 0, χ1Inv μ q 1], ![(lam1 μ (χ1Inv μ q))⁻¹ * t, 0, 0])) := by
    intro μ hμ
    have hlam0_ne := (hBase μ (hΩ1_μ hμ) q0 hq0).2.2.1
    have hdetA_ne := (hDetA μ (hΩ1_μ hμ)).2
    refine ⟨fun pt hpt => ⟨fun _ => ?_, fun _ => ?_⟩, fun pt hpt c hc => ⟨?_, ?_⟩, fun pt hpt v => ?_, fun q hq t ht => ⟨?_, ?_⟩⟩
    · dsimp only [Φ1Inv, Φ1, M, Minv]
      rw [(h4b2b_linearBasePhase_inv hlam0_ne hdetA_ne _).1,
        h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id,
        (hPhase μ (hΩ1_μ hμ)).2.1 _ (hTt_maps_0 hpt),
        h4b2b_contactTransPhase_zero_comp, neg_add_cancel, h4b2b_contactTransPhase_zero_id]
    · dsimp only [Φ1, Φ1Inv, M, Minv]
      rw [h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id,
        (hΦInv_r μ (hΩ1_r hμ)).2.1 _ (hTM_maps_0 μ hμ hpt),
        h4b2b_contactTransPhase_zero_comp, neg_add_cancel, h4b2b_contactTransPhase_zero_id,
        (h4b2b_linearBasePhase_inv hlam0_ne hdetA_ne _).2]
    · simp only [Φ1, h4b2b_contactTransPhase_zero_homog, (hPhase μ (hΩ1_μ hμ)).2.2.1 _ (hTt_maps_0 hpt) c hc,
        h4b2b_linearBasePhase_homog]
    · simp only [Φ1Inv, h4b2b_linearBasePhase_homog, h4b2b_contactTransPhase_zero_homog,
        (hΦInv_r μ (hΩ1_r hμ)).2.2.1 _ (hTM_maps_0 μ hμ hpt) c hc]
    · -- Exact symplectic pullback of Liouville 1-form under T_tgt, Φ μ, T_src⁻¹, Minv!
      set pt_t := h2ContactTransPhase (0, q0, 0) pt
      set w := Φ μ pt_t
      have hTt_fd : HasFDerivAt (h2ContactTransPhase (0, q0, 0)) (ContinuousLinearMap.id ℂ F1PhasePt) pt := by
        have heq : h2ContactTransPhase (0, q0, 0) = fun z => z + ((![0, q0 0, q0 1], 0) : F1PhasePt) :=
          funext fun z => Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
            (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])
        rw [heq]; exact (hasFDerivAt_id pt).add_const _
      have hΦ_fd : HasFDerivAt (Φ μ) (fderiv ℂ (Φ μ) pt_t) pt_t :=
        (AnalyticAt.comp (f := fun z : F1PhasePt => (μ, z)) (hΦ_ana (μ, pt_t) ⟨hΩ1_μ hμ, hTt_maps_0 hpt⟩)
          (h4b2b_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
      have hTs_fd : HasFDerivAt (h2ContactTransPhase (0, -q1 μ, 0)) (ContinuousLinearMap.id ℂ F1PhasePt) w := by
        have heq : h2ContactTransPhase (0, -q1 μ, 0) = fun z => z + ((![0, -q1 μ 0, -q1 μ 1], 0) : F1PhasePt) :=
          funext fun z => Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
            (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])
        rw [heq]; exact (hasFDerivAt_id w).add_const _
      let L_Minv : F1PhasePt →L[ℂ] F1PhasePt :=
        ((Matrix.toLin' (Minv μ)).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
          ((Matrix.toLin' (Minv μ)⁻¹.transpose).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
      have hL_eq : h4LinearBasePhase (Minv μ) = L_Minv := funext fun z => rfl
      have hComp := (hL_eq ▸ L_Minv.hasFDerivAt).comp pt (hTs_fd.comp pt (hΦ_fd.comp pt hTt_fd))
      have hdv : (fderiv ℂ (Φ1 μ) pt v).1 = (Minv μ).mulVec (fderiv ℂ (Φ μ) pt_t v).1 := by
        have h := congrArg (fun L : F1PhasePt →L[ℂ] F1PhasePt => (L v).1) hComp.fderiv
        change (fderiv ℂ (Φ1 μ) pt v).1 = _ at h
        simpa [L_Minv, Matrix.toLin'_apply] using h
      have hM_mul : (Minv μ)⁻¹ * (Minv μ) = 1 := by
        dsimp only [Minv, lam0]
        rw [(h4b2b_blockMat_inv hlam0_ne hdetA_ne).2]
        have hdetM : (M μ).det ≠ 0 := by
          have : (M μ).det = (lam0 μ)⁻¹ * (A μ).det := by
            simp [M, h4b2bBlockMat, Matrix.det_fin_three, Matrix.det_fin_two]; ring
          rw [this]; exact mul_ne_zero (inv_ne_zero hlam0_ne) hdetA_ne
        rw [← (h4b2b_blockMat_inv hlam0_ne hdetA_ne).1]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetM)
      have hLiouv_M : ∀ (p u : F1Coord), ∑ a : Fin 3, ((Minv μ)⁻¹.transpose.mulVec p) a * ((Minv μ).mulVec u) a =
          ∑ a : Fin 3, p a * u a := fun p u => by
        calc ∑ a : Fin 3, ((Minv μ)⁻¹.transpose.mulVec p) a * ((Minv μ).mulVec u) a
            = ∑ a : Fin 3, (∑ b : Fin 3, (Minv μ)⁻¹ b a * p b) * (∑ c : Fin 3, Minv μ a c * u c) := by
                simp [Matrix.mulVec, dotProduct]
          _ = ∑ b : Fin 3, ∑ c : Fin 3, (∑ a : Fin 3, (Minv μ)⁻¹ b a * Minv μ a c) * (p b * u c) := by
                simp_rw [Finset.sum_mul]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
                refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ b : Fin 3, ∑ c : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℂ) b c * (p b * u c) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
                have hbc := congrFun (congrFun hM_mul b) c
                rw [Matrix.mul_apply] at hbc; rw [hbc]
          _ = ∑ a : Fin 3, p a * u a := by
                simp [Matrix.one_apply]
      have hEq_p : (h2ContactTransPhase (0, -q1 μ, 0) w).2 = w.2 :=
        funext fun a => by fin_cases a <;> simp [h2ContactTransPhase]
      calc ∑ a : Fin 3, (Φ1 μ pt).2 a * (fderiv ℂ (Φ1 μ) pt v).1 a
          = ∑ a : Fin 3, ((Minv μ)⁻¹.transpose.mulVec w.2) a * ((Minv μ).mulVec (fderiv ℂ (Φ μ) pt_t v).1) a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hdv]; change ((Minv μ)⁻¹.transpose.mulVec (h2ContactTransPhase (0, -q1 μ, 0) w).2) a * _ = _
              rw [hEq_p]
        _ = ∑ a : Fin 3, w.2 a * (fderiv ℂ (Φ μ) pt_t v).1 a := hLiouv_M _ _
        _ = ∑ a : Fin 3, pt_t.2 a * v.1 a := (hPhase μ (hΩ1_μ hμ)).2.2.2.1 pt_t (hTt_maps_0 hpt) v
        _ = ∑ a : Fin 3, pt.2 a * v.1 a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have : pt_t.2 a = pt.2 a := by fin_cases a <;> simp [pt_t, h2ContactTransPhase]
              rw [this]
    · have hq_mem : q + q0 ∈ V_tgt := hρVt_sub (Metric.mem_ball.mpr (by
        simpa [dist_eq_norm] using (Metric.mem_ball.mp hq).trans_le hr0_Vt))
      simp only [Φ1, h4b2b_contactTransPhase_zero_L0, (hPhase μ (hΩ1_μ hμ)).2.2.2.2 (q + q0) hq_mem t ht]
      have hsub : χ μ (q + q0) + -q1 μ = χ μ (q + q0) - q1 μ := (sub_eq_add_neg _ _).symm
      dsimp only [Minv, lam0]
      rw [hsub, h4b2b_linearBasePhase_L0 (inv_ne_zero hlam0_ne) (h4b2b_inv_fin2_det hdetA_ne)]
      simp only [χ1, lam1, lam0, mul_assoc]
    · dsimp only [Φ1Inv, M, lam0]
      rw [h4b2b_linearBasePhase_L0 hlam0_ne hdetA_ne, h4b2b_contactTransPhase_zero_L0,
        (hΦInv_r μ (hΩ1_r hμ)).2.2.2 _ (hAq_mem_Br μ hμ q hq) (lam μ q0 * t) (mul_ne_zero hlam0_ne ht),
        h4b2b_contactTransPhase_zero_L0]
      refine Prod.ext (funext fun i => by fin_cases i <;> simp [χ1Inv, sub_eq_add_neg])
        (funext fun i => by
          fin_cases i
          · change (lam μ (χInv μ ((A μ).mulVec q + q1 μ)))⁻¹ * (lam μ q0 * t) = (lam1 μ (χ1Inv μ q))⁻¹ * t
            simp only [lam1, lam0, χ1Inv, sub_add_cancel, mul_inv, inv_inv]; ring
          · rfl
          · rfl)
  exact ⟨hDetA, hq1_ana, hlam0_ana, hJ0_ana, hA_ana, hAinv_ana, hM_ana, hMinv_ana, hMinvT_ana,
    Ω_1, r0, ρVt, hOΩ1, hμ01, hΩ1_r, hr0_p, hρVt_p, hr0_Vt, hρVt_sub,
    hTt_maps_0, hTM_maps_0, hψ1_coord,
    hΦ1_ana, hΦ1Inv_ana, hχ1_ana, hχ1Inv_ana, hlam1_ana, hJ1_ana, hNorm0, hBase1, hPhase1⟩

/-- Step 2b (pointwise in `μ`): sheaf-locality and local inverse of `ψ1` and `ψ1Inv`. -/
private lemma h4b2b_step2b_sh_inv
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    {V_src V_tgt : Set H3ModQ} {q0 q_c q1 : H3ModQ} {A : Matrix (Fin 2) (Fin 2) ℂ} {lam0 : ℂ}
    {rZ_s rTh_s rZ_t rTh_t ρ_r rZ_r rTh_r r0 : ℝ}
    {Φ ΦInv : F1PhasePt → F1PhasePt} {ψ ψInv : F1ZSym → F1ZSym}
    (hOVs : IsOpen V_src) (hOVt : IsOpen V_tgt)
    (hΦ_cont : ContinuousOn Φ (h3Tube V_tgt rZ_t rTh_t))
    (hΦInv_cont : ContinuousOn ΦInv (h3Tube V_src rZ_s rTh_s))
    (hlam0_ne : lam0 ≠ 0) (hdetA_ne : A.det ≠ 0)
    (hΦ_maps : Set.MapsTo Φ (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s))
    (hΦ_homog : ∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
      Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hψ_sh : f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) ψ Φ)
    (hψInv_sh : f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ψInv ΦInv)
    (hψ_inv : ∀ V1 V2,
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      Set.MapsTo Φ V2 V1 → Set.MapsTo ΦInv V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv (ψ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ (ψInv Q)) Q))
    (hrZr_le : rZ_r ≤ rZ_s) (hrThr_le : rTh_r ≤ rTh_s)
    (hBr_sub_Vs : Metric.ball q_c ρ_r ⊆ V_src)
    (hΦInv_r_maps : Set.MapsTo ΦInv (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) (h3Tube V_tgt rZ_t rTh_t))
    (hΦInv_r_homog : ∀ z ∈ h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
      ΦInv (z.1, c • z.2) = ((ΦInv z).1, c • (ΦInv z).2))
    (_hr0_p : 0 < r0)
    (hTt_maps_0 : Set.MapsTo (h2ContactTransPhase (0, q0, 0)) (h2ConicTube 0 r0) (h3Tube V_tgt rZ_t rTh_t))
    (hTM_maps_0 : Set.MapsTo (fun pt => h2ContactTransPhase (0, q1, 0) (h4LinearBasePhase (h4b2bBlockMat lam0 A) pt))
      (h2ConicTube 0 r0) (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r)) :
    let M : Matrix (Fin 3) (Fin 3) ℂ := h4b2bBlockMat lam0 A
    let Minv : Matrix (Fin 3) (Fin 3) ℂ := h4b2bBlockMat lam0⁻¹ A⁻¹
    let Φ1 : F1PhasePt → F1PhasePt := fun pt =>
      h4LinearBasePhase Minv (h2ContactTransPhase (0, -q1, 0) (Φ (h2ContactTransPhase (0, q0, 0) pt)))
    let Φ1Inv : F1PhasePt → F1PhasePt := fun pt =>
      h2ContactTransPhase (0, -q0, 0) (ΦInv (h2ContactTransPhase (0, q1, 0) (h4LinearBasePhase M pt)))
    let ψ1 : F1ZSym → F1ZSym := fun P =>
      h2ContactTransOpLift (0, q0, 0) (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P)))
    let ψ1Inv : F1ZSym → F1ZSym := fun Q =>
      h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0) (ψInv (h2ContactTransOpLift (0, -q0, 0) Q)))
    f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) ψ1 Φ1 ∧
    f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) ψ1Inv Φ1Inv ∧
    (∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h2ConicTube 0 r0 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h2ConicTube 0 r0 →
      Set.MapsTo Φ1 V2 V1 → Set.MapsTo Φ1Inv V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψ1Inv (ψ1 P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ1 (ψ1Inv Q)) Q)) := by
  intro M Minv Φ1 Φ1Inv ψ1 ψ1Inv
  have hOU_src : IsOpen (h3Tube V_src rZ_s rTh_s) := h4b2b_isOpen_h3Tube hOVs rZ_s rTh_s
  have hCU_src : f1IsConic (h3Tube V_src rZ_s rTh_s) := h4b2b_isConic_h3Tube V_src rZ_s rTh_s
  have hOU_tgt : IsOpen (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isOpen_h3Tube hOVt rZ_t rTh_t
  have hCU_tgt : f1IsConic (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isConic_h3Tube V_tgt rZ_t rTh_t
  have hOU_r : IsOpen (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) := h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_r rTh_r
  have hCU_r : f1IsConic (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) := h4b2b_isConic_h3Tube _ rZ_r rTh_r
  have hUr_sub_Us : h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r ⊆ h3Tube V_src rZ_s rTh_s := fun pt hpt =>
    ⟨hpt.1, hBr_sub_Vs hpt.2.1, hpt.2.2.1.trans_le hrZr_le, hpt.2.2.2.1.trans_le hrThr_le, hpt.2.2.2.2.trans_le hrThr_le⟩
  have hOConic : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hCConic : f1IsConic f1ConicSector := fun _ h _ hc => mul_ne_zero hc h
  have hMinv_cont : Continuous (h4LinearBasePhase Minv) :=
    ((Matrix.toLin' Minv).toContinuousLinearMap.continuous.comp continuous_fst).prodMk
      ((Matrix.toLin' Minv⁻¹.transpose).toContinuousLinearMap.continuous.comp continuous_snd)
  let f1 : F1PhasePt → F1PhasePt := fun z => h4LinearBasePhase Minv (h2ContactTransPhase (0, -q1, 0) z)
  let g1 : F1PhasePt → F1PhasePt := fun z => h2ContactTransPhase (0, q1, 0) (h4LinearBasePhase M z)
  let f2 : F1PhasePt → F1PhasePt := h2ContactTransPhase (0, -q0, 0)
  let g2 : F1PhasePt → F1PhasePt := h2ContactTransPhase (0, q0, 0)
  have hf1_cont : Continuous f1 := hMinv_cont.comp (h4b2b_continuous_transZero (-q1))
  have hf2_cont : Continuous f2 := h4b2b_continuous_transZero (-q0)
  have h12 : f1IsSheafLocalOpMap f1ConicSector f1ConicSector
      (fun P => h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P)) f1 :=
    hA.2.2.2.2.1 f1ConicSector f1ConicSector f1ConicSector _ _ _ _
      hOConic hCConic hMinv_cont.continuousOn
      (fun q _ c _ => h4b2b_linearBasePhase_homog Minv q c)
      (fun pt hpt => by change (![pt.2 0, pt.2 1 + 0 * pt.2 0, pt.2 2 + 0 * pt.2 0] : F1Coord) 0 ≠ 0; exact hpt)
      (hA.1.1 A⁻¹ lam0⁻¹ 1 (h4b2b_inv_fin2_det hdetA_ne) (inv_ne_zero hlam0_ne) one_ne_zero).1
      (hB1.2.2.2.2 (0, -q1, 0))
  have hψ1_sh : f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) ψ1 Φ1 := by
    have h12' : f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h3Tube V_src rZ_s rTh_s)
        (fun P => h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P)) f1 :=
      fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        h12 V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c (h2s.trans fun _ h => h.1) hM
    have h123 := hA.2.2.2.2.1 (h2ConicTube 0 r0) (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) _ _ _ _
      hOU_src hCU_src hf1_cont.continuousOn
      (fun q _ c _ => by dsimp only [f1]; rw [h4b2b_contactTransPhase_zero_homog, h4b2b_linearBasePhase_homog])
      hΦ_maps h12' hψ_sh
    have h4 : f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h2ConicTube 0 r0)
        (h2ContactTransOpLift (0, q0, 0)) g2 :=
      fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hB1.2.2.2.2 (0, q0, 0) V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c (h2s.trans fun _ h => h.1) hM
    exact hA.2.2.2.2.1 (h2ConicTube 0 r0) (h3Tube V_tgt rZ_t rTh_t) (h2ConicTube 0 r0)
      (fun P => ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P)))
      (h2ContactTransOpLift (0, q0, 0))
      (fun pt => f1 (Φ pt)) g2
      hOU_tgt hCU_tgt (hf1_cont.continuousOn.comp hΦ_cont (fun _ _ => Set.mem_univ _))
      (fun q hq c hc => by dsimp only [f1]; rw [hΦ_homog q hq c hc, h4b2b_contactTransPhase_zero_homog, h4b2b_linearBasePhase_homog])
      hTt_maps_0 h123 h4
  have hψ1Inv_sh : f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) ψ1Inv Φ1Inv := by
    have h1 : f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h3Tube V_tgt rZ_t rTh_t)
        (h2ContactTransOpLift (0, -q0, 0)) f2 :=
      fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hB1.2.2.2.2 (0, -q0, 0) V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c (h2s.trans fun _ h => h.1) hM
    have hψI_r : f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) ψInv ΦInv :=
      fun V1 V2 h1o h1c h1s h2o h2c h2s hM => hψInv_sh V1 V2 h1o h1c h1s h2o h2c (h2s.trans hUr_sub_Us) hM
    have h12i := hA.2.2.2.2.1 (h2ConicTube 0 r0) (h3Tube V_tgt rZ_t rTh_t) (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) _ _ _ _
      hOU_tgt hCU_tgt hf2_cont.continuousOn
      (fun q _ c _ => h4b2b_contactTransPhase_zero_homog (-q0) q c)
      hΦInv_r_maps h1 hψI_r
    have h34_sh : f1IsSheafLocalOpMap (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) (h2ConicTube 0 r0)
        (fun P => h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0) P)) g1 := by
      have h34 := hA.2.2.2.2.1 f1ConicSector f1ConicSector f1ConicSector _ _ _ _ hOConic hCConic
        (h4b2b_continuous_transZero q1).continuousOn
        (fun q _ c _ => h4b2b_contactTransPhase_zero_homog q1 q c)
        (fun pt hpt => by
          have hpt0 : pt.2 0 ≠ 0 := hpt
          change (M⁻¹.transpose.mulVec pt.2) 0 ≠ 0
          dsimp only [M]; rw [(h4b2b_blockMat_inv hlam0_ne hdetA_ne).1]
          simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hlam0_ne, hpt0])
        (hB1.2.2.2.2 (0, q1, 0)) (hA.1.1 A lam0 1 hdetA_ne hlam0_ne one_ne_zero).1
      exact fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        h34 V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c (h2s.trans fun _ h => h.1) hM
    exact hA.2.2.2.2.1 (h2ConicTube 0 r0) (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) (h2ConicTube 0 r0)
      (fun P => ψInv (h2ContactTransOpLift (0, -q0, 0) P))
      (fun P => h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0) P))
      (fun pt => f2 (ΦInv pt)) g1
      hOU_r hCU_r (hf2_cont.continuousOn.comp (hΦInv_cont.mono hUr_sub_Us) (fun _ _ => Set.mem_univ _))
      (fun q hq c hc => by dsimp only [f2]; rw [hΦInv_r_homog q hq c hc, h4b2b_contactTransPhase_zero_homog])
      hTM_maps_0 h12i h34_sh
  refine ⟨hψ1_sh, hψ1Inv_sh, fun V1 V2 h1o h1c h1s h2o h2c h2s hM21 hM12 => ?_⟩
  have hfg1 : ∀ z, f1 (g1 z) = z ∧ g1 (f1 z) = z := fun z =>
    ⟨by dsimp only [f1, g1, M, Minv]
        rw [h4b2b_contactTransPhase_zero_comp, neg_add_cancel, h4b2b_contactTransPhase_zero_id,
          (h4b2b_linearBasePhase_inv hlam0_ne hdetA_ne z).2],
     by dsimp only [f1, g1, M, Minv]
        rw [(h4b2b_linearBasePhase_inv hlam0_ne hdetA_ne _).1,
          h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id]⟩
  have hfg2 : ∀ z, f2 (g2 z) = z ∧ g2 (f2 z) = z := fun z =>
    ⟨by simp only [f2, g2, h4b2b_contactTransPhase_zero_comp, neg_add_cancel, h4b2b_contactTransPhase_zero_id],
     by simp only [f2, g2, h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id]⟩
  let V1' : Set F1PhasePt := f1 ⁻¹' V1
  let V2' : Set F1PhasePt := f2 ⁻¹' V2
  have hV1'_sub : V1' ⊆ h3Tube V_src rZ_s rTh_s := fun z hz => by
    rw [← (hfg1 z).2]; exact hUr_sub_Us (hTM_maps_0 (h1s hz))
  have hV2'_sub : V2' ⊆ h3Tube V_tgt rZ_t rTh_t := fun z hz => by
    rw [← (hfg2 z).2]; exact hTt_maps_0 (h2s hz)
  have hV1'_c : f1IsConic V1' := fun z hz c hc => by
    change f1 (z.1, c • z.2) ∈ V1
    rw [show f1 (z.1, c • z.2) = ((f1 z).1, c • (f1 z).2) by
      simp only [f1, h4b2b_contactTransPhase_zero_homog, h4b2b_linearBasePhase_homog]]
    exact h1c _ hz c hc
  have hV2'_c : f1IsConic V2' := fun z hz c hc => by
    change h2ContactTransPhase (0, -q0, 0) (z.1, c • z.2) ∈ V2
    rw [h4b2b_contactTransPhase_zero_homog]; exact h2c _ hz c hc
  have hInv := hψ_inv V1' V2' (h1o.preimage hf1_cont) hV1'_c hV1'_sub (h2o.preimage hf2_cont) hV2'_c hV2'_sub
    (fun z hz => by change f1 (Φ z) ∈ V1; rw [← (hfg2 z).2]; exact hM21 hz)
    (fun z hz => by change f2 (ΦInv z) ∈ V2; rw [← (hfg1 z).2]; exact hM12 hz)
  have hOp_cancel1 : ∀ R : F1ZSym, h2ContactTransOpLift (0, -q0, 0) (h2ContactTransOpLift (0, q0, 0) R) = R := fun R => by
    funext d y p; simp [h2ContactTransOpLift, h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id]
  have hOp_cancel2 : ∀ R : F1ZSym, h2ContactTransOpLift (0, q0, 0) (h2ContactTransOpLift (0, -q0, 0) R) = R := fun R => by
    funext d y p; simp [h2ContactTransOpLift, h4b2b_contactTransPhase_zero_comp, neg_add_cancel, h4b2b_contactTransPhase_zero_id]
  have hOp_cancel3 : ∀ R : F1ZSym, h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0)
      (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv R))) = R := fun R => by
    funext d y p; change R d (f1 (g1 (y, p))).1 (f1 (g1 (y, p))).2 = R d y p; rw [(hfg1 (y, p)).1]
  have hOp_cancel4 : ∀ R : F1ZSym, h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv
      (h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0) R))) = R := fun R => by
    funext d y p; change R d (g1 (f1 (y, p))).1 (g1 (f1 (y, p))).2 = R d y p; rw [(hfg1 (y, p)).2]
  constructor
  · intro m P hP
    have hP' : f1ZIsAnalytic m V1' (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P)) :=
      (h12 V1 V1' h1o h1c (h1s.trans fun _ h => h.1) (h1o.preimage hf1_cont) hV1'_c
        (hV1'_sub.trans fun _ h => h.1) (fun _ hz => hz)).2.2.2.2.1 m P hP |>.1
    intro d q hq
    have h1 := hInv.1 m _ hP' d (g1 q) (by change f1 (g1 q) ∈ V1; rw [(hfg1 q).1]; exact hq)
    change h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0) (ψInv (h2ContactTransOpLift (0, -q0, 0)
      (h2ContactTransOpLift (0, q0, 0) (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P))))))) d q.1 q.2 = P d q.1 q.2
    rw [hOp_cancel1]
    change ψInv (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P))) d (g1 q).1 (g1 q).2 = P d q.1 q.2
    rw [h1]
    change h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0) (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P))) d q.1 q.2 = P d q.1 q.2
    rw [hOp_cancel3]
  · intro m Q hQ
    have hQ' : f1ZIsAnalytic m V2' (h2ContactTransOpLift (0, -q0, 0) Q) :=
      ((hB1.2.2.2.2 (0, -q0, 0) V2 V2' h2o h2c (h2s.trans fun _ h => h.1) (h2o.preimage hf2_cont) hV2'_c
        (hV2'_sub.trans fun _ h => h.1) (fun _ hz => hz)).2.2.2.2.1 m Q hQ).1
    intro d q hq
    have h1 := hInv.2 m _ hQ' d (g2 q) (by change f2 (g2 q) ∈ V2; rw [(hfg2 q).1]; exact hq)
    change h2ContactTransOpLift (0, q0, 0) (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv
      (h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0) (ψInv (h2ContactTransOpLift (0, -q0, 0) Q))))))) d q.1 q.2 = Q d q.1 q.2
    rw [hOp_cancel4]
    change ψ (ψInv (h2ContactTransOpLift (0, -q0, 0) Q)) d (g2 q).1 (g2 q).2 = Q d q.1 q.2
    rw [h1]
    change h2ContactTransOpLift (0, q0, 0) (h2ContactTransOpLift (0, -q0, 0) Q) d q.1 q.2 = Q d q.1 q.2
    rw [hOp_cancel2]

/-- Opaque product-ball shrinking from `AnalyticAt` on `E × F`, avoiding `Pi.topologicalSpace`
vs `NormedAddCommGroup` unification on concrete `Fin 2 → ℂ`. -/
private lemma h4b2b_ball_shrink_prod
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {a : E} {b : F} {r : ℝ}
    (hf : AnalyticAt ℂ f (a, b)) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball a δ, ∀ y ∈ Metric.ball b δ,
      f (x, y) ∈ Metric.ball (f (a, b)) r := by
  obtain ⟨δ, hδ_p, hδ_sub⟩ := Metric.continuousAt_iff.mp hf.continuousAt r hr
  refine ⟨δ, hδ_p, fun x hx y hy => ?_⟩
  have hxy : dist (x, y) (a, b) < δ := by
    rw [dist_eq_norm, Prod.norm_def]
    exact max_lt (by change ‖x - a‖ < δ; rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx)
      (by change ‖y - b‖ < δ; rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy)
  exact Metric.mem_ball.mpr (hδ_sub hxy)

/-- Continuity/analyticity helper for Step 3 shrinking maps at the basepoint. -/
private lemma h4b2b_step3_cont
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {Ω_μ : Set E_μ} {μ0 : E_μ} {V_src V_tgt : Set H3ModQ} {q0 : H3ModQ}
    {χ : E_μ → H3ModQ → H3ModQ} {lam J : E_μ → H3ModQ → ℂ}
    (hOΩ : IsOpen Ω_μ) (hμ0 : μ0 ∈ Ω_μ) (hq0 : q0 ∈ V_tgt)
    (hBase : ∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt, χ μ q ∈ V_src ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0)
    (hDetA : ∀ μ ∈ Ω_μ, (g2JacQ (χ μ) q0).det = (J μ q0) ^ 2 ∧ (g2JacQ (χ μ) q0).det ≠ 0)
    (hq1_ana : AnalyticOnNhd ℂ (fun μ => χ μ q0) Ω_μ)
    (hAinv_ana : ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun μ => (g2JacQ (χ μ) q0)⁻¹ i j) Ω_μ)
    (hM_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => h4b2bBlockMat (lam μ q0) (g2JacQ (χ μ) q0) i j) Ω_μ)
    (hMinv_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => h4b2bBlockMat (lam μ q0)⁻¹ (g2JacQ (χ μ) q0)⁻¹ i j) Ω_μ) :
    AnalyticAt ℂ (fun p : E_μ × H3ModQ => (g2JacQ (χ p.1) q0)⁻¹.mulVec (p.2 - χ p.1 q0)) (μ0, χ μ0 q0) ∧
    ContinuousAt (fun p : E_μ × F1PhasePt => h2ContactTransPhase (0, χ p.1 q0, 0) p.2) (μ0, (![0, 0, 0], ![1, 0, 0])) ∧
    ContinuousAt (fun p : E_μ × F1PhasePt => h4LinearBasePhase (h4b2bBlockMat (lam p.1 q0) (g2JacQ (χ p.1) q0)) p.2)
      (μ0, (![0, 0, 0], ![1, 0, 0])) := by
  let q1 : E_μ → H3ModQ := fun μ => χ μ q0
  let A : E_μ → Matrix (Fin 2) (Fin 2) ℂ := fun μ => g2JacQ (χ μ) q0
  let lam0 : E_μ → ℂ := fun μ => lam μ q0
  let M : E_μ → Matrix (Fin 3) (Fin 3) ℂ := fun μ => h4b2bBlockMat (lam0 μ) (A μ)
  let Minv : E_μ → Matrix (Fin 3) (Fin 3) ℂ := fun μ => h4b2bBlockMat (lam0 μ)⁻¹ (A μ)⁻¹
  refine ⟨?_, ?_, ?_⟩
  · have hq1_a : AnalyticAt ℂ (fun p : E_μ × H3ModQ => q1 p.1) (μ0, χ μ0 q0) :=
      AnalyticAt.comp (g := q1) (f := Prod.fst) (hq1_ana μ0 hμ0) analyticAt_fst
    have hdiff_a : AnalyticAt ℂ (fun p : E_μ × H3ModQ => p.2 - q1 p.1) (μ0, χ μ0 q0) :=
      analyticAt_snd.sub hq1_a
    have hd_coord : ∀ j : Fin 2, AnalyticAt ℂ (fun p : E_μ × H3ModQ => (p.2 - q1 p.1) j) (μ0, χ μ0 q0) := fun j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt _).comp hdiff_a
    have hrow : ∀ i : Fin 2, AnalyticAt ℂ (fun p : E_μ × H3ModQ => (A p.1)⁻¹.mulVec (p.2 - q1 p.1) i) (μ0, χ μ0 q0) := fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((hAinv_ana i 0 μ0 hμ0).comp analyticAt_fst).mul (hd_coord 0)).add
        (((hAinv_ana i 1 μ0 hμ0).comp analyticAt_fst).mul (hd_coord 1))
    have heq : (fun p : E_μ × H3ModQ => (A p.1)⁻¹.mulVec (p.2 - q1 p.1)) =
        fun p => ![(A p.1)⁻¹.mulVec (p.2 - q1 p.1) 0, (A p.1)⁻¹.mulVec (p.2 - q1 p.1) 1] :=
      funext fun p => funext fun i => by fin_cases i <;> rfl
    rw [heq]
    exact h4b2b_analyticAt_fin2 (hrow 0) (hrow 1)
  · have heq : (fun z : E_μ × F1PhasePt => h2ContactTransPhase (0, q1 z.1, 0) z.2) =
        fun z => (![z.2.1 0, z.2.1 1 + q1 z.1 0, z.2.1 2 + q1 z.1 1], z.2.2) :=
      funext fun z => Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
        (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase])
    rw [heq]
    have hq1_a : AnalyticAt ℂ (fun z : E_μ × F1PhasePt => q1 z.1) (μ0, (![0, 0, 0], ![1, 0, 0])) :=
      AnalyticAt.comp (g := q1) (f := Prod.fst) (hq1_ana μ0 hμ0) analyticAt_fst
    have hy_a : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => z.2.1 i) (μ0, (![0, 0, 0], ![1, 0, 0])) := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
    have hq_a : ∀ i : Fin 2, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => q1 z.1 i) (μ0, (![0, 0, 0], ![1, 0, 0])) := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _).comp hq1_a
    exact (h4b2b_analyticAt_prod
      (h4b2b_analyticAt_fin3 (hy_a 0) ((hy_a 1).add (hq_a 0)) ((hy_a 2).add (hq_a 1)))
      (analyticAt_snd.comp analyticAt_snd)).continuousAt
  · have hev : (fun z : E_μ × F1PhasePt => ((M z.1).mulVec z.2.1, (Minv z.1).transpose.mulVec z.2.2)) =ᶠ[𝓝 (μ0, (![0, 0, 0], ![1, 0, 0]))]
        fun z => h4LinearBasePhase (M z.1) z.2 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_μ ×ˢ Set.univ, (hOΩ.prod isOpen_univ).mem_nhds ⟨hμ0, trivial⟩, fun z hz => by
        simp only [h4LinearBasePhase]; congr 1
        dsimp only [M, Minv, lam0]; rw [(h4b2b_blockMat_inv (hBase z.1 hz.1 q0 hq0).2.1 (hDetA z.1 hz.1).2).1]⟩
    refine ContinuousAt.congr ?_ hev
    have hy_a : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => z.2.1 i) (μ0, (![0, 0, 0], ![1, 0, 0])) := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
    have hp_a : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => z.2.2 i) (μ0, (![0, 0, 0], ![1, 0, 0])) := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
    have hR1 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => (M z.1).mulVec z.2.1 i) (μ0, (![0, 0, 0], ![1, 0, 0])) := fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact ((((hM_ana i 0 μ0 hμ0).comp analyticAt_fst).mul (hy_a 0)).add
        (((hM_ana i 1 μ0 hμ0).comp analyticAt_fst).mul (hy_a 1))).add
        (((hM_ana i 2 μ0 hμ0).comp analyticAt_fst).mul (hy_a 2))
    have hR2 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E_μ × F1PhasePt => (Minv z.1).transpose.mulVec z.2.2 i) (μ0, (![0, 0, 0], ![1, 0, 0])) := fun i => by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
      exact ((((hMinv_ana 0 i μ0 hμ0).comp analyticAt_fst).mul (hp_a 0)).add
        (((hMinv_ana 1 i μ0 hμ0).comp analyticAt_fst).mul (hp_a 1))).add
        (((hMinv_ana 2 i μ0 hμ0).comp analyticAt_fst).mul (hp_a 2))
    have heq : (fun z : E_μ × F1PhasePt => ((M z.1).mulVec z.2.1, (Minv z.1).transpose.mulVec z.2.2)) =
        fun z => (![(M z.1).mulVec z.2.1 0, (M z.1).mulVec z.2.1 1, (M z.1).mulVec z.2.1 2],
          ![(Minv z.1).transpose.mulVec z.2.2 0, (Minv z.1).transpose.mulVec z.2.2 1, (Minv z.1).transpose.mulVec z.2.2 2]) :=
      funext fun z => Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl)
    rw [heq]
    exact (h4b2b_analyticAt_prod (h4b2b_analyticAt_fin3 (hR1 0) (hR1 1) (hR1 2))
      (h4b2b_analyticAt_fin3 (hR2 0) (hR2 1) (hR2 2))).continuousAt

/-- Step 3a: Condition-number-safe shrinking on the source side for `(Ω_in, ρ_s, r_mid, r_in)`. -/
private lemma h4b2b_step3a_src_shrink
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {Ω_b : Set E_μ} {μ0 : E_μ} {V_src : Set H3ModQ} {q0 : H3ModQ}
    {rZ_s rTh_s ρ_r r_fin : ℝ}
    {χ : E_μ → H3ModQ → H3ModQ} {lam : E_μ → H3ModQ → ℂ}
    (hrZs : 0 < rZ_s) (hrThs : 0 < rTh_s)
    (hlam00_ne : lam μ0 q0 ≠ 0) (hdetA0_ne : (g2JacQ (χ μ0) q0).det ≠ 0)
    (hρr_p : 0 < ρ_r) (hBr_sub_Vs : Metric.ball (χ μ0 q0) ρ_r ⊆ V_src)
    (hOΩb : IsOpen Ω_b) (hμ0b : μ0 ∈ Ω_b) (hrfin_p : 0 < r_fin)
    (hPull_ana : AnalyticAt ℂ (fun p : E_μ × H3ModQ => (g2JacQ (χ p.1) q0)⁻¹.mulVec (p.2 - χ p.1 q0)) (μ0, χ μ0 q0))
    (hTsrc_cont : ContinuousAt (fun p : E_μ × F1PhasePt => h2ContactTransPhase (0, χ p.1 q0, 0) p.2) (μ0, (![0, 0, 0], ![1, 0, 0])))
    (hMphase_cont : ContinuousAt (fun p : E_μ × F1PhasePt => h4LinearBasePhase (h4b2bBlockMat (lam p.1 q0) (g2JacQ (χ p.1) q0)) p.2)
      (μ0, (![0, 0, 0], ![1, 0, 0]))) :
    ∃ (Ω_in : Set E_μ) (ρ_s r_mid r_in : ℝ),
      IsOpen Ω_in ∧ μ0 ∈ Ω_in ∧ Ω_in ⊆ Ω_b ∧
      0 < ρ_s ∧ 0 < r_mid ∧ 0 < r_in ∧ r_in ≤ r_fin ∧
      Metric.ball (χ μ0 q0) ρ_s ⊆ Metric.ball (χ μ0 q0) ρ_r ∧
      Metric.ball (χ μ0 q0) ρ_s ⊆ V_src ∧
      (∀ μ ∈ Ω_in, ∀ q ∈ Metric.ball (χ μ0 q0) ρ_s, (g2JacQ (χ μ) q0)⁻¹.mulVec (q - χ μ q0) ∈ Metric.ball (0 : H3ModQ) r_fin) ∧
      (∀ μ ∈ Ω_in, Set.MapsTo (h2ContactTransPhase (0, χ μ q0, 0)) (h2ConicTube 0 r_mid) (h3Tube (Metric.ball (χ μ0 q0) ρ_s) rZ_s rTh_s)) ∧
      (∀ μ ∈ Ω_in, Set.MapsTo (h4LinearBasePhase (h4b2bBlockMat (lam μ q0) (g2JacQ (χ μ) q0))) (h2ConicTube 0 r_in) (h2ConicTube 0 r_mid)) := by
  obtain ⟨δ_s, hδs_p, hδs_sub⟩ := h4b2b_ball_shrink_prod hPull_ana hrfin_p
  rw [sub_self, Matrix.mulVec_zero] at hδs_sub
  let Ω_s : Set E_μ := Ω_b ∩ Metric.ball μ0 δ_s
  let ρ_s : ℝ := min δ_s ρ_r
  let V_s' : Set H3ModQ := Metric.ball (χ μ0 q0) ρ_s
  have hOΩs : IsOpen Ω_s := hOΩb.inter Metric.isOpen_ball
  have hμ0s : μ0 ∈ Ω_s := ⟨hμ0b, Metric.mem_ball_self hδs_p⟩
  have hΩs_b : Ω_s ⊆ Ω_b := Set.inter_subset_left
  have hρs_p : 0 < ρ_s := lt_min hδs_p hρr_p
  have hVs'_sub_r : V_s' ⊆ Metric.ball (χ μ0 q0) ρ_r := Metric.ball_subset_ball (min_le_right _ _)
  have hVs'_sub_src : V_s' ⊆ V_src := hVs'_sub_r.trans hBr_sub_Vs
  have hVs'_pull : ∀ μ ∈ Ω_s, ∀ q ∈ V_s', (g2JacQ (χ μ) q0)⁻¹.mulVec (q - χ μ q0) ∈ Metric.ball (0 : H3ModQ) r_fin := fun μ hμ q hq =>
    hδs_sub μ hμ.2 q (Metric.ball_subset_ball (min_le_left _ _) hq)
  obtain ⟨Ω_mid, r_mid, hOmid, hμmid, hΩmid_s, hrmid_p, _, _, _, hTsrc_mid⟩ := h4b2b_conic_tube_shrink
    (F := fun p : E_μ × F1PhasePt => h2ContactTransPhase (0, χ p.1 q0, 0) p.2)
    hOΩs isOpen_univ hμ0s (Set.mem_univ (0 : H3ModQ)) zero_lt_one zero_lt_one
    (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s) (h4b2b_isConic_h3Tube V_s' rZ_s rTh_s)
    hTsrc_cont
    (fun μ _ pt _ c _ => h4b2b_contactTransPhase_zero_homog (χ μ q0) pt c)
    (by
      rw [h4b2b_contactTransPhase_zero_L0, zero_add]
      refine ⟨one_ne_zero, ?_, by simp [hrZs], by simp [hrThs], by simp [hrThs]⟩
      rw [show h3BaseQ (![0, χ μ0 q0 0, χ μ0 q0 1], ![1, 0, 0]) = χ μ0 q0 from funext fun i => by fin_cases i <;> rfl]
      exact Metric.mem_ball_self hρs_p)
  have hOU_mid : IsOpen (h2ConicTube 0 r_mid) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hrmid_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r_mid r_mid
  have hCU_mid : f1IsConic (h2ConicTube 0 r_mid) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hrmid_p]; exact h4b2b_isConic_h3Tube _ r_mid r_mid
  obtain ⟨Ω_in, r_in', hOin, hμin, hΩin_mid, hrin'_p, _, _, _, hM_in⟩ := h4b2b_conic_tube_shrink
    (F := fun p : E_μ × F1PhasePt => h4LinearBasePhase (h4b2bBlockMat (lam p.1 q0) (g2JacQ (χ p.1) q0)) p.2)
    hOmid isOpen_univ hμmid (Set.mem_univ (0 : H3ModQ)) zero_lt_one zero_lt_one hOU_mid hCU_mid
    hMphase_cont
    (fun μ _ pt _ c _ => h4b2b_linearBasePhase_homog (h4b2bBlockMat (lam μ q0) (g2JacQ (χ μ) q0)) pt c)
    (by
      rw [h4b2b_linearBasePhase_L0 hlam00_ne hdetA0_ne 0 1, Matrix.mulVec_zero, h4b2b_h2ConicTube_eq_h3Tube hrmid_p]
      refine ⟨mul_ne_zero hlam00_ne one_ne_zero, ?_, by simp [hrmid_p], by simp [hrmid_p], by simp [hrmid_p]⟩
      rw [show h3BaseQ (![0, (0 : H3ModQ) 0, (0 : H3ModQ) 1], ![lam μ0 q0 * 1, 0, 0]) = (0 : H3ModQ) from
        funext fun i => by fin_cases i <;> rfl]
      exact Metric.mem_ball_self hrmid_p)
  let r_in : ℝ := min r_in' r_fin
  have hrin_p : 0 < r_in := lt_min hrin'_p hrfin_p
  refine ⟨Ω_in, ρ_s, r_mid, r_in, hOin, hμin, (hΩin_mid.trans hΩmid_s).trans hΩs_b,
    hρs_p, hrmid_p, hrin_p, min_le_right _ _, hVs'_sub_r, hVs'_sub_src,
    fun μ hμ => hVs'_pull μ (hΩmid_s (hΩin_mid hμ)),
    fun μ hμ pt hpt => ?_, fun μ hμ pt hpt => ?_⟩
  · rw [h4b2b_h2ConicTube_eq_h3Tube hrmid_p] at hpt
    exact hTsrc_mid μ (hΩin_mid hμ) hpt
  · rw [h4b2b_h2ConicTube_eq_h3Tube hrin_p] at hpt
    exact hM_in μ hμ ⟨hpt.1, Metric.ball_subset_ball (min_le_left _ _) hpt.2.1,
      hpt.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.2.trans_le (min_le_left _ _)⟩

/-- Step 3b: Target-side shrinking for `(Ω', Ω_j, ρ_t, r_out, rZ', rTh')` from `hJoint_in`. -/
private lemma h4b2b_step3b_tgt_shrink
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {Ω_μ Ω_b Ω_in : Set E_μ} {μ0 : E_μ} {V_tgt : Set H3ModQ} {q0 : H3ModQ}
    {rZ_t rTh_t r_fin ρVt ρ_s r_in : ℝ}
    {Φ1 : E_μ → F1PhasePt → F1PhasePt}
    {χ : E_μ → H3ModQ → H3ModQ} {ψ1 : E_μ → F1ZSym → F1ZSym}
    (hμ0 : μ0 ∈ Ω_μ) (hq0 : q0 ∈ V_tgt) (hrZt : 0 < rZ_t) (hrTht : 0 < rTh_t)
    (hχ_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ p.1 p.2) (Ω_μ ×ˢ V_tgt))
    (hρVt_p : 0 < ρVt) (hρVt_sub : Metric.ball q0 ρVt ⊆ V_tgt)
    (hOin : IsOpen Ω_in) (hμin : μ0 ∈ Ω_in) (hΩin_b : Ω_in ⊆ Ω_b)
    (hρs_p : 0 < ρ_s) (hrin_p : 0 < r_in) (hrin_le : r_in ≤ r_fin)
    (hJoint_in : ∀ (Ω_sub : Set E_μ) (r_in : ℝ),
      IsOpen Ω_sub → μ0 ∈ Ω_sub → Ω_sub ⊆ Ω_b → 0 < r_in → r_in ≤ r_fin →
      ∃ (Ω'' : Set E_μ) (r_out : ℝ),
        IsOpen Ω'' ∧ μ0 ∈ Ω'' ∧ Ω'' ⊆ Ω_sub ∧ 0 < r_out ∧ r_out ≤ r_in ∧
        (∀ μ ∈ Ω'', Set.MapsTo (Φ1 μ) (h2ConicTube 0 r_out) (h2ConicTube 0 r_in)) ∧
        (∀ (m : ℤ) (P : E_μ → F1ZSym),
          h2FamilyIsAnalytic m Ω'' (h2ConicTube 0 r_in) P →
          ∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : E_μ × F1PhasePt => ψ1 p.1 (P p.1) (m - (l : ℤ)) p.2.1 p.2.2)
            (Ω'' ×ˢ h2ConicTube 0 r_out))) :
    ∃ (Ω' Ω_j : Set E_μ) (ρ_t r_out rZ' rTh' : ℝ),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_j ∧ IsOpen Ω_j ∧ Ω_j ⊆ Ω_in ∧
      0 < ρ_t ∧ 0 < r_out ∧ 0 < rZ' ∧ 0 < rTh' ∧
      rZ' ≤ r_out ∧ rZ' ≤ rZ_t ∧ rTh' ≤ r_out ∧ rTh' ≤ rTh_t ∧
      ρ_t ≤ r_out ∧ ρ_t ≤ r_fin ∧ Metric.ball q0 ρ_t ⊆ V_tgt ∧
      (∀ μ ∈ Ω', Set.MapsTo (χ μ) (Metric.ball q0 ρ_t) (Metric.ball (χ μ0 q0) ρ_s)) ∧
      (∀ (m : ℤ) (P : E_μ → F1ZSym), h2FamilyIsAnalytic m Ω_j (h2ConicTube 0 r_in) P →
        ∀ l : ℕ, AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => ψ1 p.1 (P p.1) (m - (l : ℤ)) p.2.1 p.2.2) (Ω_j ×ˢ h2ConicTube 0 r_out)) := by
  obtain ⟨Ω_j, r_out, hOΩj, hμ0j, hΩj_in, hrout_p, hrout_in, _, hJoint_ψ1⟩ :=
    hJoint_in Ω_in r_in hOin hμin hΩin_b hrin_p hrin_le
  obtain ⟨δ_t, hδt_p, hδt_sub⟩ := h4b2b_ball_shrink_prod (hχ_ana (μ0, q0) ⟨hμ0, hq0⟩) hρs_p
  let Ω' : Set E_μ := Ω_j ∩ Metric.ball μ0 δ_t
  let ρ_t : ℝ := min (min δ_t ρVt) r_out
  let rZ' : ℝ := min r_out rZ_t
  let rTh' : ℝ := min r_out rTh_t
  refine ⟨Ω', Ω_j, ρ_t, r_out, rZ', rTh',
    hOΩj.inter Metric.isOpen_ball, ⟨hμ0j, Metric.mem_ball_self hδt_p⟩, Set.inter_subset_left, hOΩj, hΩj_in,
    lt_min (lt_min hδt_p hρVt_p) hrout_p, hrout_p, lt_min hrout_p hrZt, lt_min hrout_p hrTht,
    min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
    min_le_right _ _, (min_le_right _ _).trans (hrout_in.trans hrin_le),
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hρVt_sub,
    fun μ hμ q hq => hδt_sub μ hμ.2 q (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq),
    hJoint_ψ1⟩
/-- Definitional bridge `h3Act = g1Act` without triggering `Complex.mulAux` reduction. -/
private lemma h4b2b_h3Act_eq_g1Act (m : ℤ) (P : F1ZSym) (f : G1ModForm) :
    h3Act m P f = g1Act m P f := by
  funext r q t
  unfold h3Act g1Act h3SymTaylorCoeff g1SymTaylorCoeff h3WeylZ g1WeylZ
    h3ModDt g1ModDt h3ModIterQ g1ModIterQ h3ModDq g1ModDq h3ModPiece g1ModPiece
  rfl

/-- Analyticity of the defining symbols `g1OpP0` and `g1OpDq i` on `f1ConicSector`. -/
private lemma h4b2b_opP0_dq_analytic (hA : T_h_4b2a_linear_and_sheaf_mod_v1) :
    f1ZIsAnalytic 1 f1ConicSector g1OpP0 ∧ ∀ i : Fin 2, f1ZIsAnalytic 1 f1ConicSector (g1OpDq i) := by
  have hOConic : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hCConic : f1IsConic f1ConicSector := fun _ h _ hc => mul_ne_zero hc h
  have hBaseS := hA.2.2.2.2.2.2.2.2.2.2.2.2.1 f1ConicSector hOConic hCConic
  refine ⟨?_, fun i => hBaseS.2.2 i.succ⟩
  have hProd : f1ZIsAnalytic 1 f1ConicSector (f1ZProd 0 1 (f1ZCoordY 0) (f1ZCoordP 0)) := by
    simpa only [zero_add] using hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 1 f1ConicSector _ _ (hBaseS.2.1 0) (hBaseS.2.2 0)
  have hval : ∀ (r : ℕ) (q : F1PhasePt),
      f1ToDrop 1 (f1ZSmul (1 / 2 : ℂ) f1ZOne) r q.1 q.2 = if r = 1 then (1 / 2 : ℂ) else 0 := by
    intro r q
    rcases r with _ | (_ | r)
    · simp [f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop]
    · simp [f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
    · simp only [f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne,
        show (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≤ 0 by omega, ↓reduceIte,
        show (0 - (1 - ((r + 2 : ℕ) : ℤ))).toNat = r + 1 by omega,
        Nat.succ_ne_zero, mul_zero, show ¬ r + 2 = 1 by omega]
  have hHalf : f1ZIsAnalytic 1 f1ConicSector (f1ZSmul (1 / 2 : ℂ) f1ZOne) := by
    refine ⟨fun d hd q _ => by simp [f1ZSmul, f1ZOne, f1OfDrop, show ¬ d ≤ 0 by omega],
      hOConic, hCConic, fun r => ⟨?_, fun q _ c _ => ?_⟩,
      fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
    · have heq : f1Piece (f1ToDrop 1 (f1ZSmul (1 / 2 : ℂ) f1ZOne)) r = fun _ => if r = 1 then (1 / 2 : ℂ) else 0 :=
        funext (hval r)
      rw [heq]; exact analyticOnNhd_const
    · change f1ToDrop 1 (f1ZSmul (1 / 2 : ℂ) f1ZOne) r q.1 (c • q.2) =
        c ^ ((1 : ℤ) - r) * f1ToDrop 1 (f1ZSmul (1 / 2 : ℂ) f1ZOne) r q.1 q.2
      rw [hval r (q.1, c • q.2), hval r q]
      split_ifs with hr
      · subst hr; simp
      · simp
    · rw [hval]; split_ifs with hr
      · subst hr; norm_num
      · simp
  exact h4b2b_f1Z_add hProd hHalf

/-- Step 4a (pointwise in `μ`): analyticity, principal symbol, and defining annihilations of `u`. -/
private lemma h4b2b_step4a_hu_spec
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    {V_src V_tgt : Set H3ModQ} {q0 : H3ModQ} {rZ_s rTh_s rZ_t rTh_t r0 r_fin ρ_t rZ' rTh' : ℝ}
    {Φ : F1PhasePt → F1PhasePt} {χ : H3ModQ → H3ModQ} {lam J : H3ModQ → ℂ}
    {ψ : F1ZSym → F1ZSym} {u1 : OpModSec}
    (hOVs : IsOpen V_src) (hOVt : IsOpen V_tgt)
    (hrfin_p : 0 < r_fin) (hrfin_0 : r_fin ≤ r0) (hr0_p : 0 < r0)
    (hρt_fin : ρ_t ≤ r_fin) (hrZ'_p : 0 < rZ') (hrTh'_p : 0 < rTh')
    (hrZ'_le : rZ' ≤ rZ_t) (hrTh'_le : rTh' ≤ rTh_t)
    (hVt'_sub : Metric.ball q0 ρ_t ⊆ V_tgt)
    (hlam0_ne : lam q0 ≠ 0) (hJ0_ne : J q0 ≠ 0) (hdetA_ne : (g2JacQ χ q0).det ≠ 0)
    (hΦ_maps : Set.MapsTo Φ (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s))
    (hψ_sh : f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) ψ Φ)
    (hTt_maps_0 : Set.MapsTo (h2ContactTransPhase (0, q0, 0)) (h2ConicTube 0 r0) (h3Tube V_tgt rZ_t rTh_t))
    (hU1 :
      let W_fin : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball (0 : H3ModQ) r_fin ∧ pt.2 ≠ 0}
      let ψ1 : F1ZSym → F1ZSym := fun P =>
        h2ContactTransOpLift (0, q0, 0) (ψ (h2ContactTransOpLift (0, -(χ q0), 0)
          (h4LinearBaseOp (h4b2bBlockMat (lam q0)⁻¹ (g2JacQ χ q0)⁻¹) P)))
      opModIsAnalytic 0 W_fin u1 ∧
      (∀ pt ∈ W_fin, opModPrincipal 0 u1 pt.1 pt.2 = (J q0)⁻¹ * J (![pt.1.1, pt.1.2] + q0)) ∧
      opModEqOn W_fin (h4GermStdModAct (ψ1 g1OpP0) u1) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_fin (h4GermStdModAct (ψ1 (g1OpDq i)) u1) (fun _ _ _ => 0))) :
    let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball q0 ρ_t ∧ pt.2 ≠ 0}
    let u : OpModSec := opModSmul (J q0) (opModOfH3Form 0 (h4TransModPull (-q0) (opModToH3Form 0 u1)))
    opModIsAnalytic 0 W_t u ∧
    (∀ pt ∈ W_t, opModPrincipal 0 u pt.1 pt.2 = J ![pt.1.1, pt.1.2]) ∧
    opModEqOn W_t (h4GermStdModAct (ψ g1OpP0) u) (fun _ _ _ => 0) ∧
    (∀ i : Fin 2, opModEqOn W_t (h4GermStdModAct (ψ (g1OpDq i)) u) (fun _ _ _ => 0)) := by
  intro W_t u
  let q1 : H3ModQ := χ q0
  let A : Matrix (Fin 2) (Fin 2) ℂ := g2JacQ χ q0
  let lam0 : ℂ := lam q0
  let J0 : ℂ := J q0
  let Minv : Matrix (Fin 3) (Fin 3) ℂ := h4b2bBlockMat lam0⁻¹ A⁻¹
  let ψ1 : F1ZSym → F1ZSym := fun P =>
    h2ContactTransOpLift (0, q0, 0) (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv P)))
  let V_fin : Set H3ModQ := Metric.ball (0 : H3ModQ) r_fin
  let V_t' : Set H3ModQ := Metric.ball q0 ρ_t
  let W_fin : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_fin ∧ pt.2 ≠ 0}
  have hOConic : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hCConic : f1IsConic f1ConicSector := fun _ h _ hc => mul_ne_zero hc h
  have hOU_src : IsOpen (h3Tube V_src rZ_s rTh_s) := h4b2b_isOpen_h3Tube hOVs rZ_s rTh_s
  have hCU_src : f1IsConic (h3Tube V_src rZ_s rTh_s) := h4b2b_isConic_h3Tube V_src rZ_s rTh_s
  have hOU_tgt : IsOpen (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isOpen_h3Tube hOVt rZ_t rTh_t
  have hCU_tgt : f1IsConic (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isConic_h3Tube V_tgt rZ_t rTh_t
  have hOU0 : IsOpen (h2ConicTube 0 r0) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r0 r0
  have hCU0 : f1IsConic (h2ConicTube 0 r0) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]; exact h4b2b_isConic_h3Tube _ r0 r0
  have hWt_o : IsOpen W_t := h4b2b_isOpen_opModDom Metric.isOpen_ball
  have hWfin_o : IsOpen W_fin := h4b2b_isOpen_opModDom Metric.isOpen_ball
  have hTube_t'_sub : h3Tube V_t' rZ' rTh' ⊆ h3Tube V_tgt rZ_t rTh_t := fun _ h =>
    ⟨h.1, hVt'_sub h.2.1, h.2.2.1.trans_le hrZ'_le, h.2.2.2.1.trans_le hrTh'_le, h.2.2.2.2.trans_le hrTh'_le⟩
  obtain ⟨hOpP0_all, hOpDq_all⟩ := h4b2b_opP0_dq_analytic hA
  have hMaps_q0 : Set.MapsTo (fun q : H3ModQ => q + (-q0)) V_t' V_fin := fun q hq => by
    simp only [V_fin, Metric.mem_ball, dist_zero_right, ← sub_eq_add_neg, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hq).trans_le hρt_fin
  have hTrans := hA.1.2.1 (-q0) V_fin V_t' r_fin r_fin Metric.isOpen_ball Metric.isOpen_ball hrfin_p hrfin_p hMaps_q0
  have hu1_h3 : h3ModIsAnalytic 0 (h3ConeDom V_fin) (opModToH3Form 0 u1) := by
    have h := hU1.1.2; rwa [h4b2b_opModToH3Set_eq] at h
  have hu_base_h3 : h3ModIsAnalytic 0 (h3ConeDom V_t') (h4TransModPull (-q0) (opModToH3Form 0 u1)) :=
    hTrans.1 0 _ hu1_h3
  have hu_base_ana : opModIsAnalytic 0 W_t (opModOfH3Form 0 (h4TransModPull (-q0) (opModToH3Form 0 u1))) :=
    h4b2b_opModOfH3Form_analytic 0 V_t' _ hu_base_h3
  have hu_ana : opModIsAnalytic 0 W_t u := h4b2b_opMod_smul hu_base_ana
  have hLaws_t := hA.2.2.1 (h3Tube V_t' rZ' rTh') W_t (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ' rTh')
    (h4b2b_isConic_h3Tube V_t' rZ' rTh') hWt_o (h4b2b_isConic_opModDom V_t')
    (fun pt hpt => ⟨hpt.2, by
      rw [show h3BaseQ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl]
      exact hpt.1, by simp [hrZ'_p], by simp [hrTh'_p], by simp [hrTh'_p]⟩)
  have hAnn_from_ψ1 : ∀ R : F1ZSym, f1ZIsAnalytic 1 f1ConicSector R →
      opModEqOn W_fin (h4GermStdModAct (ψ1 R) u1) (fun _ _ _ => 0) →
      opModEqOn W_t (h4GermStdModAct (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv R))) u) (fun _ _ _ => 0) := by
    intro R hR_all hR_ann
    have hR1_all : f1ZIsAnalytic 1 f1ConicSector (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv R)) := by
      have hL1 := ((hA.1.1 A⁻¹ lam0⁻¹ 1 (h4b2b_inv_fin2_det hdetA_ne) (inv_ne_zero hlam0_ne) one_ne_zero).1
        f1ConicSector f1ConicSector hOConic hCConic Set.Subset.rfl hOConic hCConic Set.Subset.rfl
        (fun pt hpt => by
          have hpt0 : pt.2 0 ≠ 0 := hpt
          change (Minv⁻¹.transpose.mulVec pt.2) 0 ≠ 0
          dsimp only [Minv, lam0]
          rw [(h4b2b_blockMat_inv hlam0_ne hdetA_ne).2]
          simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hlam0_ne, hpt0])).2.2.2.2.1 1 R hR_all |>.1
      exact ((hB1.2.2.2.2 (0, -q1, 0) f1ConicSector f1ConicSector hOConic hCConic Set.Subset.rfl hOConic hCConic Set.Subset.rfl
        (fun pt hpt => by change (![pt.2 0, pt.2 1 + 0 * pt.2 0, pt.2 2 + 0 * pt.2 0] : F1Coord) 0 ≠ 0; exact hpt)).2.2.2.2.1 1 _ hL1).1
    have hR1_src := hA.2.2.2.2.2.2.2.2.2.2.1 1 f1ConicSector (h3Tube V_src rZ_s rTh_s) _ hOU_src hCU_src (fun _ h => h.1) hR1_all
    have hψR1_tgt : f1ZIsAnalytic 1 (h3Tube V_tgt rZ_t rTh_t) (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv R))) :=
      ((hψ_sh _ _ hOU_src hCU_src Set.Subset.rfl hOU_tgt hCU_tgt Set.Subset.rfl hΦ_maps).2.2.2.2.1 1 _ hR1_src).1
    have hψ1R_fin : f1ZIsAnalytic 1 (h3Tube V_fin r_fin r_fin) (ψ1 R) := by
      rw [← h4b2b_h2ConicTube_eq_h3Tube hrfin_p]
      have hψ1R_0 : f1ZIsAnalytic 1 (h2ConicTube 0 r0) (ψ1 R) :=
        ((hB1.2.2.2.2 (0, q0, 0) (h3Tube V_tgt rZ_t rTh_t) (h2ConicTube 0 r0) hOU_tgt hCU_tgt (fun _ h => h.1)
          hOU0 hCU0 (fun _ h => h.1) hTt_maps_0).2.2.2.2.1 1 _ hψR1_tgt).1
      exact hA.2.2.2.2.2.2.2.2.2.2.1 1 (h2ConicTube 0 r0) (h2ConicTube 0 r_fin) _
        (by rw [h4b2b_h2ConicTube_eq_h3Tube hrfin_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r_fin r_fin)
        (by rw [h4b2b_h2ConicTube_eq_h3Tube hrfin_p]; exact h4b2b_isConic_h3Tube _ r_fin r_fin)
        (fun _ h => ⟨h.1, h.2.trans_le hrfin_0⟩) hψ1R_0
    have hStd_fin := hA.1.2.2 V_fin r_fin r_fin W_fin 1 0 (ψ1 R) u1 Metric.isOpen_ball hrfin_p hrfin_p
      hWfin_o (fun _ h => ⟨h.2, h.1⟩) hψ1R_fin hU1.1
    have hAct_fin0 : h3ModEqOn (h3ConeDom V_fin) (h3Act 1 (ψ1 R) (opModToH3Form 0 u1)) (fun _ _ _ => 0) := by
      intro r qt hqt
      have hpt : ((qt.1 0, qt.1 1), qt.2) ∈ W_fin :=
        ⟨by simpa [show (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 from funext fun i => by fin_cases i <;> rfl] using hqt.1, hqt.2⟩
      have h := (hStd_fin (1 - (r : ℤ)) _ hpt).symm.trans (hR_ann (1 - (r : ℤ)) _ hpt)
      simp only [opStdModAct, opModOfH3Form, add_zero, show (1 : ℤ) - r ≤ 1 by omega, ↓reduceIte,
        sub_sub_cancel, Int.toNat_natCast,
        show (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 from funext fun i => by fin_cases i <;> rfl] at h
      exact h
    have hInt := hTrans.2 1 0 (ψ1 R) (opModToH3Form 0 u1) hψ1R_fin hu1_h3
    have hOp_eq : h2ContactTransOpLift (0, -q0, 0) (ψ1 R) =
        ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv R)) := by
      funext d y p; simp [ψ1, h2ContactTransOpLift, h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id]
    have hψR1_t' : f1ZIsAnalytic 1 (h3Tube V_t' rZ' rTh') (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv R))) :=
      hA.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ' rTh')
        (h4b2b_isConic_h3Tube V_t' rZ' rTh') hTube_t'_sub hψR1_tgt
    have hStd_t := hA.1.2.2 V_t' rZ' rTh' W_t 1 0 _ (opModOfH3Form 0 (h4TransModPull (-q0) (opModToH3Form 0 u1)))
      Metric.isOpen_ball hrZ'_p hrTh'_p hWt_o (fun _ h => ⟨h.2, h.1⟩) hψR1_t' hu_base_ana
    intro d pt hpt
    have hsm := hLaws_t.2.2.2.2.2.2.2.1 1 0 J0 _ _ hψR1_t' hu_base_ana d pt hpt
    refine hsm.trans ?_
    simp only [opModSmul]
    refine mul_eq_zero_of_right _ ((hStd_t d pt hpt).trans ?_)
    simp only [opStdModAct, opModOfH3Form, add_zero, h4b2b_opModToH3Form_ofH3Form]
    split_ifs with hle
    · have h1 := hInt (1 - d).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hpt.1, hpt.2⟩
      have hOp_eq' : h2ContactTransOpLift (0, -q0, fun _ => 0) (ψ1 R) =
          ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv R)) := hOp_eq
      rw [hOp_eq'] at h1
      exact h1.symm.trans (hAct_fin0 (1 - d).toNat (![pt.1.1, pt.1.2] + (-q0), pt.2) ⟨hMaps_q0 hpt.1, hpt.2⟩)
    · rfl
  refine ⟨hu_ana, fun pt hpt => ?_, ?_, fun i => ?_⟩
  · simp only [opModPrincipal, u, opModSmul, opModOfH3Form, le_refl, ↓reduceIte, sub_self, Int.toNat_zero,
      h4TransModPull, opModToH3Form, Nat.cast_zero]
    have hpt' : ((![pt.1.1, pt.1.2] + -q0) 0, (![pt.1.1, pt.1.2] + -q0) 1) ∈ {q : ℂ × ℂ | (![q.1, q.2] : H3ModQ) ∈ V_fin} := by
      show (![(![pt.1.1, pt.1.2] + -q0) 0, (![pt.1.1, pt.1.2] + -q0) 1] : H3ModQ) ∈ V_fin
      rw [show (![(![pt.1.1, pt.1.2] + -q0) 0, (![pt.1.1, pt.1.2] + -q0) 1] : H3ModQ) = ![pt.1.1, pt.1.2] + -q0 from
        funext fun i => by fin_cases i <;> rfl]
      exact hMaps_q0 hpt.1
    have h1 := hU1.2.1 (((![pt.1.1, pt.1.2] + -q0) 0, (![pt.1.1, pt.1.2] + -q0) 1), pt.2) ⟨hpt', hpt.2⟩
    simp only [opModPrincipal, show (![(![pt.1.1, pt.1.2] + -q0) 0, (![pt.1.1, pt.1.2] + -q0) 1] : H3ModQ) = ![pt.1.1, pt.1.2] + -q0 from
      funext fun i => by fin_cases i <;> rfl] at h1
    rw [h1]; simp only [neg_add_cancel_right, ← mul_assoc, mul_inv_cancel₀ hJ0_ne, one_mul]
  · have hDef1 := (h4b2b_linearBaseOp_defs hA (inv_ne_zero hlam0_ne) (h4b2b_inv_fin2_det hdetA_ne)).1
    have hDef2 := (h4b2b_contactTransOpLift_zero_defs hA hB1 (-q1)).1
    have hR1_eq : f1ZEqOn (h3Tube V_src rZ_s rTh_s) (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv g1OpP0)) g1OpP0 :=
      fun d q hq => by
        have h1 := hDef1 d (h2ContactTransPhase (0, -q1, 0) q)
          (by change (![q.2 0, q.2 1 + 0 * q.2 0, q.2 2 + 0 * q.2 0] : F1Coord) 0 ≠ 0; exact hq.1)
        have h2 := hDef2 d q hq.1
        exact h1.trans h2
    have hψ_loc := hψ_sh _ _ hOU_src hCU_src Set.Subset.rfl hOU_tgt hCU_tgt Set.Subset.rfl hΦ_maps
    have hψ_eq := hψ_loc.1 _ _ hR1_eq
    have hP0_t' : f1ZIsAnalytic 1 (h3Tube V_t' rZ' rTh') (ψ g1OpP0) :=
      hA.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ' rTh') (h4b2b_isConic_h3Tube V_t' rZ' rTh') hTube_t'_sub
        ((hψ_loc.2.2.2.2.1 1 g1OpP0 (hA.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ hOU_src hCU_src (fun _ h => h.1) hOpP0_all)).1)
    have hP0_t'' : f1ZIsAnalytic 1 (h3Tube V_t' rZ' rTh') (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv g1OpP0))) :=
      hA.2.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ hP0_t' (fun d q hq => (hψ_eq d q (hTube_t'_sub hq)).symm)
    intro d pt hpt
    exact (hLaws_t.1 1 0 _ _ _ _ hP0_t' hP0_t'' hu_ana hu_ana (fun deg w hw => (hψ_eq deg w (hTube_t'_sub hw)).symm)
      (fun _ _ _ => rfl) d pt hpt).trans (hAnn_from_ψ1 g1OpP0 hOpP0_all hU1.2.2.1 d pt hpt)
  · have hDefM := (h4b2b_linearBaseOp_defs hA (inv_ne_zero hlam0_ne) (h4b2b_inv_fin2_det hdetA_ne)).2
    have hDefT := (h4b2b_contactTransOpLift_zero_defs hA hB1 (-q1)).2
    have hAinv_inv : (A⁻¹)⁻¹ = A := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA_ne))
    have hψ_loc := hψ_sh _ _ hOU_src hCU_src Set.Subset.rfl hOU_tgt hCU_tgt Set.Subset.rfl hΦ_maps
    have hD_t' : ∀ k : Fin 2, f1ZIsAnalytic 1 (h3Tube V_t' rZ' rTh') (ψ (g1OpDq k)) := fun k =>
      hA.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ' rTh') (h4b2b_isConic_h3Tube V_t' rZ' rTh') hTube_t'_sub
        ((hψ_loc.2.2.2.2.1 1 (g1OpDq k) (hA.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ hOU_src hCU_src (fun _ h => h.1) (hOpDq_all k))).1)
    have hLinComb : ∀ j : Fin 2, ∀ d pt, pt ∈ W_t →
        A 0 j * h4GermStdModAct (ψ (g1OpDq 0)) u d pt.1 pt.2 +
        A 1 j * h4GermStdModAct (ψ (g1OpDq 1)) u d pt.1 pt.2 = 0 := fun j d pt hpt => by
      have hSym : h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv (g1OpDq j)) =
          f1ZAdd (f1ZSmul (A 0 j) (g1OpDq 0)) (f1ZSmul (A 1 j) (g1OpDq 1)) := by
        rw [hDefM j, hAinv_inv]
        funext deg y p; simp only [h2ContactTransOpLift, f1ZAdd, f1ZSmul]
        have h0 := congrFun (congrFun (congrFun (hDefT 0) deg) y) p
        have h1 := congrFun (congrFun (congrFun (hDefT 1) deg) y) p
        simp only [h2ContactTransOpLift] at h0 h1; rw [h0, h1]
      have hEq_ψ : f1ZEqOn (h3Tube V_t' rZ' rTh')
          (ψ (h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv (g1OpDq j))))
          (f1ZAdd (f1ZSmul (A 0 j) (ψ (g1OpDq 0))) (f1ZSmul (A 1 j) (ψ (g1OpDq 1)))) := fun deg w hw => by
        rw [hSym]
        have h1 := hψ_loc.2.2.1 (f1ZSmul (A 0 j) (g1OpDq 0)) (f1ZSmul (A 1 j) (g1OpDq 1)) deg w (hTube_t'_sub hw)
        have h2 := hψ_loc.2.2.2.1 (A 0 j) (g1OpDq 0) deg w (hTube_t'_sub hw)
        have h3 := hψ_loc.2.2.2.1 (A 1 j) (g1OpDq 1) deg w (hTube_t'_sub hw)
        simp only [f1ZAdd] at h1 ⊢; rw [h1, h2, h3]
      have hSm0 : f1ZIsAnalytic 1 (h3Tube V_t' rZ' rTh') (f1ZSmul (A 0 j) (ψ (g1OpDq 0))) := h4b2b_f1Z_smul (hD_t' 0)
      have hSm1 : f1ZIsAnalytic 1 (h3Tube V_t' rZ' rTh') (f1ZSmul (A 1 j) (ψ (g1OpDq 1))) := h4b2b_f1Z_smul (hD_t' 1)
      have hAdd_a : f1ZIsAnalytic 1 (h3Tube V_t' rZ' rTh') (f1ZAdd (f1ZSmul (A 0 j) (ψ (g1OpDq 0))) (f1ZSmul (A 1 j) (ψ (g1OpDq 1)))) :=
        h4b2b_f1Z_add hSm0 hSm1
      have hLHS_a := hA.2.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ hAdd_a (fun deg w hw => (hEq_ψ deg w hw).symm)
      have h0 := hAnn_from_ψ1 (g1OpDq j) (hOpDq_all j) (hU1.2.2.2 j) d pt hpt
      have h1 := hLaws_t.1 1 0 _ _ _ _ hLHS_a hAdd_a hu_ana hu_ana hEq_ψ (fun _ _ _ => rfl) d pt hpt
      have h2 := hLaws_t.2.2.2.2.1 1 0 _ _ _ hSm0 hSm1 hu_ana d pt hpt
      have h3 := hLaws_t.2.2.2.2.2.1 1 0 (A 0 j) _ _ (hD_t' 0) hu_ana d pt hpt
      have h4 := hLaws_t.2.2.2.2.2.1 1 0 (A 1 j) _ _ (hD_t' 1) hu_ana d pt hpt
      rw [h1, h2] at h0; simp only [opModAdd] at h0; rw [h3, h4] at h0; exact h0
    intro d pt hpt
    have hc0 := hLinComb 0 d pt hpt
    have hc1 := hLinComb 1 d pt hpt
    have hdet_eq : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hdetA_ne
    fin_cases i
    · change h4GermStdModAct (ψ (g1OpDq 0)) u d pt.1 pt.2 = 0
      apply mul_left_cancel₀ hdet_eq; rw [mul_zero]; linear_combination A 1 1 * hc0 - A 1 0 * hc1
    · change h4GermStdModAct (ψ (g1OpDq 1)) u d pt.1 pt.2 = 0
      apply mul_left_cancel₀ hdet_eq; rw [mul_zero]; linear_combination -A 0 1 * hc0 + A 0 0 * hc1
/-- Step 4b (pointwise in `μ`): analyticity, principal symbol, and defining annihilations of `uInv`. -/
private lemma h4b2b_step4b_huInv_spec
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    {V_src V_tgt : Set H3ModQ} {q0 q_c : H3ModQ} {rZ_s rTh_s rZ_t rTh_t ρ_r rZ_r rTh_r r0 r_fin ρ_s : ℝ}
    {ΦInv : F1PhasePt → F1PhasePt} {χ χInv : H3ModQ → H3ModQ} {lam J : H3ModQ → ℂ}
    {ψInv : F1ZSym → F1ZSym} {u1Inv : OpModSec}
    (hOVt : IsOpen V_tgt)
    (hrZr_p : 0 < rZ_r) (hrThr_p : 0 < rTh_r) (hrZr_le : rZ_r ≤ rZ_s) (hrThr_le : rTh_r ≤ rTh_s)
    (hBr_sub_Vs : Metric.ball q_c ρ_r ⊆ V_src)
    (hr0_p : 0 < r0) (hrfin_p : 0 < r_fin) (hrfin_0 : r_fin ≤ r0)
    (hVs'_sub_r : Metric.ball q_c ρ_s ⊆ Metric.ball q_c ρ_r)
    (hVs'_pull : ∀ q ∈ Metric.ball q_c ρ_s, (g2JacQ χ q0)⁻¹.mulVec (q - χ q0) ∈ Metric.ball (0 : H3ModQ) r_fin)
    (hlam0_ne : lam q0 ≠ 0) (hJ0_ne : J q0 ≠ 0) (hdetA_ne : (g2JacQ χ q0).det ≠ 0)
    (hψInv_sh : f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ψInv ΦInv)
    (hΦInv_r_maps : Set.MapsTo ΦInv (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) (h3Tube V_tgt rZ_t rTh_t))
    (hTM_maps_0 : Set.MapsTo (fun pt => h2ContactTransPhase (0, χ q0, 0)
      (h4LinearBasePhase (h4b2bBlockMat (lam q0) (g2JacQ χ q0)) pt))
      (h2ConicTube 0 r0) (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r))
    (hU1I :
      let W_fin : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball (0 : H3ModQ) r_fin ∧ pt.2 ≠ 0}
      let ψ1Inv : F1ZSym → F1ZSym := fun Q =>
        h4LinearBaseOp (h4b2bBlockMat (lam q0) (g2JacQ χ q0))
          (h2ContactTransOpLift (0, χ q0, 0) (ψInv (h2ContactTransOpLift (0, -q0, 0) Q)))
      opModIsAnalytic 0 W_fin u1Inv ∧
      (∀ pt ∈ W_fin, opModPrincipal 0 u1Inv pt.1 pt.2 =
        ((J q0)⁻¹ * J ((χInv ((g2JacQ χ q0).mulVec ![pt.1.1, pt.1.2] + χ q0) - q0) + q0))⁻¹) ∧
      opModEqOn W_fin (h4GermStdModAct (ψ1Inv g1OpP0) u1Inv) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_fin (h4GermStdModAct (ψ1Inv (g1OpDq i)) u1Inv) (fun _ _ _ => 0))) :
    let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball q_c ρ_s ∧ pt.2 ≠ 0}
    let uInv : OpModSec := opModOfH3Form 0 (h4TransModPull (-(χ q0))
      (h4LinearModPull (g2JacQ χ q0)⁻¹ (lam q0)⁻¹ (J q0)⁻¹ (opModToH3Form 0 u1Inv)))
    opModIsAnalytic 0 W_s uInv ∧
    (∀ pt ∈ W_s, opModPrincipal 0 uInv pt.1 pt.2 = (J (χInv ![pt.1.1, pt.1.2]))⁻¹) ∧
    opModEqOn W_s (h4GermStdModAct (ψInv g1OpP0) uInv) (fun _ _ _ => 0) ∧
    (∀ i : Fin 2, opModEqOn W_s (h4GermStdModAct (ψInv (g1OpDq i)) uInv) (fun _ _ _ => 0)) := by
  intro W_s uInv
  let q1 : H3ModQ := χ q0
  let A : Matrix (Fin 2) (Fin 2) ℂ := g2JacQ χ q0
  let lam0 : ℂ := lam q0
  let J0 : ℂ := J q0
  let M : Matrix (Fin 3) (Fin 3) ℂ := h4b2bBlockMat lam0 A
  let Minv : Matrix (Fin 3) (Fin 3) ℂ := h4b2bBlockMat lam0⁻¹ A⁻¹
  let ψ1Inv : F1ZSym → F1ZSym := fun Q =>
    h4LinearBaseOp M (h2ContactTransOpLift (0, q1, 0) (ψInv (h2ContactTransOpLift (0, -q0, 0) Q)))
  let V_fin : Set H3ModQ := Metric.ball (0 : H3ModQ) r_fin
  let V_s' : Set H3ModQ := Metric.ball q_c ρ_s
  let W_fin : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_fin ∧ pt.2 ≠ 0}
  have hOConic : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hCConic : f1IsConic f1ConicSector := fun _ h _ hc => mul_ne_zero hc h
  have hOU_tgt : IsOpen (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isOpen_h3Tube hOVt rZ_t rTh_t
  have hCU_tgt : f1IsConic (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isConic_h3Tube V_tgt rZ_t rTh_t
  have hOU_r : IsOpen (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) := h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_r rTh_r
  have hCU_r : f1IsConic (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) := h4b2b_isConic_h3Tube _ rZ_r rTh_r
  have hUr_sub_Us : h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r ⊆ h3Tube V_src rZ_s rTh_s := fun pt hpt =>
    ⟨hpt.1, hBr_sub_Vs hpt.2.1, hpt.2.2.1.trans_le hrZr_le, hpt.2.2.2.1.trans_le hrThr_le, hpt.2.2.2.2.trans_le hrThr_le⟩
  have hOU0 : IsOpen (h2ConicTube 0 r0) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r0 r0
  have hCU0 : f1IsConic (h2ConicTube 0 r0) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hr0_p]; exact h4b2b_isConic_h3Tube _ r0 r0
  have hWs_o : IsOpen W_s := h4b2b_isOpen_opModDom Metric.isOpen_ball
  have hWfin_o : IsOpen W_fin := h4b2b_isOpen_opModDom Metric.isOpen_ball
  obtain ⟨hOpP0_all, hOpDq_all⟩ := h4b2b_opP0_dq_analytic hA
  let V_s0 : Set H3ModQ := {q : H3ModQ | q + q1 ∈ V_s'}
  have hOVs0 : IsOpen V_s0 := Metric.isOpen_ball.preimage (continuous_id.add continuous_const)
  have hMaps_lin : Set.MapsTo (fun q : H3ModQ => A⁻¹.mulVec q) V_s0 V_fin := fun q hq => by
    have := hVs'_pull (q + q1) hq; rwa [add_sub_cancel_right] at this
  have hMaps_tr : Set.MapsTo (fun q : H3ModQ => q + (-q1)) V_s' V_s0 := fun q hq => by
    change q + (-q1) + q1 ∈ V_s'; rwa [neg_add_cancel_right]
  let rZ_u : ℝ := min rZ_r (r_fin / (‖lam0‖ + 1))
  let rTh_u : ℝ := min rTh_r (r_fin / ((‖lam0‖ + 1) * (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1)))
  have hrZu_p : 0 < rZ_u := lt_min hrZr_p (div_pos hrfin_p (by positivity))
  have hrThu_p : 0 < rTh_u := lt_min hrThr_p (div_pos hrfin_p (by positivity))
  have hMaps_phase : Set.MapsTo (h4LinearBasePhase Minv) (h3Tube V_s0 rZ_u rTh_u) (h3Tube V_fin r_fin r_fin) := fun pt hpt => by
    have hMinv_inv := (h4b2b_blockMat_inv hlam0_ne hdetA_ne).2
    have hp0_eq : (Minv⁻¹.transpose.mulVec pt.2) 0 = lam0⁻¹ * pt.2 0 := by
      dsimp only [Minv, lam0]; rw [hMinv_inv]; simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hp1_eq : (Minv⁻¹.transpose.mulVec pt.2) 1 = A 0 0 * pt.2 1 + A 1 0 * pt.2 2 := by
      dsimp only [Minv, lam0, A]; rw [hMinv_inv]; simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hp2_eq : (Minv⁻¹.transpose.mulVec pt.2) 2 = A 0 1 * pt.2 1 + A 1 1 * pt.2 2 := by
      dsimp only [Minv, lam0, A]; rw [hMinv_inv]; simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hy0_eq : (Minv.mulVec pt.1) 0 = lam0 * pt.1 0 := by
      simp [Minv, h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hq_eq : h3BaseQ (h4LinearBasePhase Minv pt) = A⁻¹.mulVec (h3BaseQ pt) :=
      funext fun i => by fin_cases i <;> simp [h3BaseQ, h4LinearBasePhase, Minv, h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    have hpos1 : 0 < ‖lam0‖ + 1 := by positivity
    have hpos2 : 0 < ‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1 := by positivity
    refine ⟨by change (Minv⁻¹.transpose.mulVec pt.2) 0 ≠ 0; rw [hp0_eq]; exact mul_ne_zero (inv_ne_zero hlam0_ne) hpt.1,
      by rw [hq_eq]; exact hMaps_lin hpt.2.1, ?_, ?_, ?_⟩
    · change ‖(Minv.mulVec pt.1) 0‖ < r_fin
      rw [hy0_eq, norm_mul]
      calc ‖lam0‖ * ‖pt.1 0‖ ≤ (‖lam0‖ + 1) * ‖pt.1 0‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖lam0‖ + 1) * (r_fin / (‖lam0‖ + 1)) := mul_lt_mul_of_pos_left (hpt.2.2.1.trans_le (min_le_right _ _)) hpos1
        _ = r_fin := mul_div_cancel₀ _ hpos1.ne'
    · change ‖(Minv⁻¹.transpose.mulVec pt.2) 1 / (Minv⁻¹.transpose.mulVec pt.2) 0‖ < r_fin
      rw [hp1_eq, hp0_eq, show (A 0 0 * pt.2 1 + A 1 0 * pt.2 2) / (lam0⁻¹ * pt.2 0) =
        lam0 * (A 0 0 * (pt.2 1 / pt.2 0) + A 1 0 * (pt.2 2 / pt.2 0)) by field_simp [hlam0_ne, hpt.1]]
      rw [norm_mul]
      have hb : ‖A 0 0 * (pt.2 1 / pt.2 0) + A 1 0 * (pt.2 2 / pt.2 0)‖ ≤
          (‖A 0 0‖ + ‖A 1 0‖) * max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖ := by
        calc ‖A 0 0 * (pt.2 1 / pt.2 0) + A 1 0 * (pt.2 2 / pt.2 0)‖
            ≤ ‖A 0 0‖ * ‖pt.2 1 / pt.2 0‖ + ‖A 1 0‖ * ‖pt.2 2 / pt.2 0‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ ‖A 0 0‖ * max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖ + ‖A 1 0‖ * max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
          _ = _ := by ring
      have hlt : max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖ < r_fin / ((‖lam0‖ + 1) * (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1)) :=
        max_lt (hpt.2.2.2.1.trans_le (min_le_right _ _)) (hpt.2.2.2.2.trans_le (min_le_right _ _))
      calc ‖lam0‖ * ‖A 0 0 * (pt.2 1 / pt.2 0) + A 1 0 * (pt.2 2 / pt.2 0)‖
          ≤ (‖lam0‖ + 1) * ((‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1) * max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖) :=
            mul_le_mul (by linarith) (hb.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (A 0 1), norm_nonneg (A 1 1)]) (le_trans (norm_nonneg _) (le_max_left _ _)))) (norm_nonneg _) hpos1.le
        _ < ((‖lam0‖ + 1) * (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1)) * (r_fin / ((‖lam0‖ + 1) * (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1))) := by
            rw [← mul_assoc]; exact mul_lt_mul_of_pos_left hlt (mul_pos hpos1 hpos2)
        _ = r_fin := mul_div_cancel₀ _ (mul_pos hpos1 hpos2).ne'
    · change ‖(Minv⁻¹.transpose.mulVec pt.2) 2 / (Minv⁻¹.transpose.mulVec pt.2) 0‖ < r_fin
      rw [hp2_eq, hp0_eq, show (A 0 1 * pt.2 1 + A 1 1 * pt.2 2) / (lam0⁻¹ * pt.2 0) =
        lam0 * (A 0 1 * (pt.2 1 / pt.2 0) + A 1 1 * (pt.2 2 / pt.2 0)) by field_simp [hlam0_ne, hpt.1]]
      rw [norm_mul]
      have hb : ‖A 0 1 * (pt.2 1 / pt.2 0) + A 1 1 * (pt.2 2 / pt.2 0)‖ ≤
          (‖A 0 1‖ + ‖A 1 1‖) * max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖ := by
        calc ‖A 0 1 * (pt.2 1 / pt.2 0) + A 1 1 * (pt.2 2 / pt.2 0)‖
            ≤ ‖A 0 1‖ * ‖pt.2 1 / pt.2 0‖ + ‖A 1 1‖ * ‖pt.2 2 / pt.2 0‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ ‖A 0 1‖ * max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖ + ‖A 1 1‖ * max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
          _ = _ := by ring
      have hlt : max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖ < r_fin / ((‖lam0‖ + 1) * (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1)) :=
        max_lt (hpt.2.2.2.1.trans_le (min_le_right _ _)) (hpt.2.2.2.2.trans_le (min_le_right _ _))
      calc ‖lam0‖ * ‖A 0 1 * (pt.2 1 / pt.2 0) + A 1 1 * (pt.2 2 / pt.2 0)‖
          ≤ (‖lam0‖ + 1) * ((‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1) * max ‖pt.2 1 / pt.2 0‖ ‖pt.2 2 / pt.2 0‖) :=
            mul_le_mul (by linarith) (hb.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (A 0 0), norm_nonneg (A 1 0)]) (le_trans (norm_nonneg _) (le_max_left _ _)))) (norm_nonneg _) hpos1.le
        _ < ((‖lam0‖ + 1) * (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1)) * (r_fin / ((‖lam0‖ + 1) * (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ + 1))) := by
            rw [← mul_assoc]; exact mul_lt_mul_of_pos_left hlt (mul_pos hpos1 hpos2)
        _ = r_fin := mul_div_cancel₀ _ (mul_pos hpos1 hpos2).ne'
  have hLin := (hA.1.1 A⁻¹ lam0⁻¹ J0⁻¹ (h4b2b_inv_fin2_det hdetA_ne) (inv_ne_zero hlam0_ne) (inv_ne_zero hJ0_ne)).2
    V_fin V_s0 rZ_u rTh_u r_fin r_fin Metric.isOpen_ball hOVs0 hrZu_p hrThu_p hrfin_p hrfin_p hMaps_lin hMaps_phase
  have hTr := hA.1.2.1 (-q1) V_s0 V_s' rZ_u rTh_u hOVs0 Metric.isOpen_ball hrZu_p hrThu_p hMaps_tr
  have hu1I_h3 : h3ModIsAnalytic 0 (h3ConeDom V_fin) (opModToH3Form 0 u1Inv) := by
    have h := hU1I.1.2; rwa [h4b2b_opModToH3Set_eq] at h
  have huInv_ana : opModIsAnalytic 0 W_s uInv :=
    h4b2b_opModOfH3Form_analytic 0 V_s' _ (hTr.1 0 _ (hLin.1 0 _ hu1I_h3))
  have hLaws_s := hA.2.2.1 (h3Tube V_s' rZ_u rTh_u) W_s (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_u rTh_u)
    (h4b2b_isConic_h3Tube V_s' rZ_u rTh_u) hWs_o (h4b2b_isConic_opModDom V_s')
    (fun pt hpt => ⟨hpt.2, by
      rw [show h3BaseQ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl]
      exact hpt.1, by simp [hrZu_p], by simp [hrThu_p], by simp [hrThu_p]⟩)
  have hAnn_from_ψ1I : ∀ R : F1ZSym, f1ZIsAnalytic 1 f1ConicSector R →
      opModEqOn W_fin (h4GermStdModAct (ψ1Inv R) u1Inv) (fun _ _ _ => 0) →
      opModEqOn W_s (h4GermStdModAct (ψInv (h2ContactTransOpLift (0, -q0, 0) R)) uInv) (fun _ _ _ => 0) := by
    intro R hR_all hR_ann
    have hR0_tgt : f1ZIsAnalytic 1 (h3Tube V_tgt rZ_t rTh_t) (h2ContactTransOpLift (0, -q0, 0) R) :=
      hA.2.2.2.2.2.2.2.2.2.2.1 1 f1ConicSector _ _ hOU_tgt hCU_tgt (fun _ h => h.1)
        ((hB1.2.2.2.2 (0, -q0, 0) f1ConicSector f1ConicSector hOConic hCConic Set.Subset.rfl hOConic hCConic Set.Subset.rfl
          (fun pt hpt => by change (![pt.2 0, pt.2 1 + 0 * pt.2 0, pt.2 2 + 0 * pt.2 0] : F1Coord) 0 ≠ 0; exact hpt)).2.2.2.2.1 1 R hR_all).1
    have hψIR_r : f1ZIsAnalytic 1 (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) (ψInv (h2ContactTransOpLift (0, -q0, 0) R)) :=
      ((hψInv_sh _ _ hOU_tgt hCU_tgt Set.Subset.rfl hOU_r hCU_r hUr_sub_Us hΦInv_r_maps).2.2.2.2.1 1 _ hR0_tgt).1
    have hψ1IR_fin : f1ZIsAnalytic 1 (h3Tube V_fin r_fin r_fin) (ψ1Inv R) := by
      rw [← h4b2b_h2ConicTube_eq_h3Tube hrfin_p]
      have h34 := hA.2.2.2.2.1 f1ConicSector f1ConicSector f1ConicSector _ _ _ _ hOConic hCConic
        (h4b2b_continuous_transZero q1).continuousOn
        (fun q _ c _ => h4b2b_contactTransPhase_zero_homog q1 q c)
        (fun pt hpt => by
          have hpt0 : pt.2 0 ≠ 0 := hpt
          change (M⁻¹.transpose.mulVec pt.2) 0 ≠ 0
          dsimp only [M, lam0]
          rw [(h4b2b_blockMat_inv hlam0_ne hdetA_ne).1]
          simp [h4b2bBlockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hlam0_ne, hpt0])
        (hB1.2.2.2.2 (0, q1, 0)) (hA.1.1 A lam0 1 hdetA_ne hlam0_ne one_ne_zero).1
      have h0 := (h34 _ (h2ConicTube 0 r0) hOU_r hCU_r (fun _ h => h.1) hOU0 hCU0 (fun _ h => h.1)
        hTM_maps_0).2.2.2.2.1 1 _ hψIR_r |>.1
      exact hA.2.2.2.2.2.2.2.2.2.2.1 1 (h2ConicTube 0 r0) (h2ConicTube 0 r_fin) _
        (by rw [h4b2b_h2ConicTube_eq_h3Tube hrfin_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r_fin r_fin)
        (by rw [h4b2b_h2ConicTube_eq_h3Tube hrfin_p]; exact h4b2b_isConic_h3Tube _ r_fin r_fin)
        (fun _ h => ⟨h.1, h.2.trans_le hrfin_0⟩) h0
    have hStd_fin := hA.1.2.2 V_fin r_fin r_fin W_fin 1 0 (ψ1Inv R) u1Inv Metric.isOpen_ball hrfin_p hrfin_p
      hWfin_o (fun _ h => ⟨h.2, h.1⟩) hψ1IR_fin hU1I.1
    have hAct_fin0 : h3ModEqOn (h3ConeDom V_fin) (h3Act 1 (ψ1Inv R) (opModToH3Form 0 u1Inv)) (fun _ _ _ => 0) := by
      intro r qt hqt
      have hpt : ((qt.1 0, qt.1 1), qt.2) ∈ W_fin :=
        ⟨by simpa [show (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 from funext fun i => by fin_cases i <;> rfl] using hqt.1, hqt.2⟩
      have h := (hStd_fin (1 - (r : ℤ)) _ hpt).symm.trans (hR_ann (1 - (r : ℤ)) _ hpt)
      simp only [opStdModAct, opModOfH3Form, add_zero, show (1 : ℤ) - r ≤ 1 by omega, ↓reduceIte,
        sub_sub_cancel, Int.toNat_natCast,
        show (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 from funext fun i => by fin_cases i <;> rfl] at h
      exact h
    have hInt1 := hLin.2 1 0 (ψ1Inv R) (opModToH3Form 0 u1Inv) hψ1IR_fin hu1I_h3
    have hMid_a : f1ZIsAnalytic 1 (h3Tube V_s0 rZ_u rTh_u) (h4LinearBaseOp Minv (ψ1Inv R)) :=
      ((hA.1.1 A⁻¹ lam0⁻¹ 1 (h4b2b_inv_fin2_det hdetA_ne) (inv_ne_zero hlam0_ne) one_ne_zero).1
        (h3Tube V_fin r_fin r_fin) (h3Tube V_s0 rZ_u rTh_u)
        (h4b2b_isOpen_h3Tube Metric.isOpen_ball r_fin r_fin) (h4b2b_isConic_h3Tube V_fin r_fin r_fin) (fun _ h => h.1)
        (h4b2b_isOpen_h3Tube hOVs0 rZ_u rTh_u) (h4b2b_isConic_h3Tube V_s0 rZ_u rTh_u) (fun _ h => h.1) hMaps_phase).2.2.2.2.1 1 _ hψ1IR_fin |>.1
    have hInt2 := hTr.2 1 0 (h4LinearBaseOp Minv (ψ1Inv R)) (h4LinearModPull A⁻¹ lam0⁻¹ J0⁻¹ (opModToH3Form 0 u1Inv))
      hMid_a (hLin.1 0 _ hu1I_h3)
    have hOp_eq : h2ContactTransOpLift (0, -q1, 0) (h4LinearBaseOp Minv (ψ1Inv R)) =
        ψInv (h2ContactTransOpLift (0, -q0, 0) R) := by
      funext d y p
      simp only [ψ1Inv, h2ContactTransOpLift, h4LinearBaseOp]
      have h1 := (h4b2b_linearBasePhase_inv hlam0_ne hdetA_ne (h2ContactTransPhase (0, -q1, 0) (y, p))).1
      change ψInv (h2ContactTransOpLift (0, -q0, 0) R) d
        (h2ContactTransPhase (0, q1, 0) (h4LinearBasePhase M (h4LinearBasePhase Minv (h2ContactTransPhase (0, -q1, 0) (y, p))))).1
        (h2ContactTransPhase (0, q1, 0) (h4LinearBasePhase M (h4LinearBasePhase Minv (h2ContactTransPhase (0, -q1, 0) (y, p))))).2 = _
      dsimp only [M, Minv, lam0]
      rw [h1, h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id]
    have hψIR_s : f1ZIsAnalytic 1 (h3Tube V_s' rZ_u rTh_u) (ψInv (h2ContactTransOpLift (0, -q0, 0) R)) :=
      hA.2.2.2.2.2.2.2.2.2.2.1 1 (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) _ _
        (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_u rTh_u)
        (h4b2b_isConic_h3Tube V_s' rZ_u rTh_u)
        (fun _ h => ⟨h.1, hVs'_sub_r h.2.1, h.2.2.1.trans_le (min_le_left _ _), h.2.2.2.1.trans_le (min_le_left _ _), h.2.2.2.2.trans_le (min_le_left _ _)⟩) hψIR_r
    have hStd_s := hA.1.2.2 V_s' rZ_u rTh_u W_s 1 0 _ uInv Metric.isOpen_ball hrZu_p hrThu_p
      hWs_o (fun _ h => ⟨h.2, h.1⟩) hψIR_s huInv_ana
    intro d pt hpt
    refine (hStd_s d pt hpt).trans ?_
    simp only [opStdModAct, opModOfH3Form, add_zero, uInv, h4b2b_opModToH3Form_ofH3Form]
    split_ifs with hle
    · have h2 := hInt2 (1 - d).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hpt.1, hpt.2⟩
      have hOp_eq' : h2ContactTransOpLift (0, -q1, fun _ => 0) (h4LinearBaseOp Minv (ψ1Inv R)) =
          ψInv (h2ContactTransOpLift (0, -q0, 0) R) := hOp_eq
      rw [hOp_eq'] at h2
      have h1 := hInt1 (1 - d).toNat (![pt.1.1, pt.1.2] + (-q1), pt.2) ⟨hMaps_tr hpt.1, hpt.2⟩
      have hMat_eq : !![lam0⁻¹⁻¹, 0, 0; 0, A⁻¹ 0 0, A⁻¹ 0 1; 0, A⁻¹ 1 0, A⁻¹ 1 1] = Minv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Minv, h4b2bBlockMat]
      rw [hMat_eq] at h1
      have h0 := hAct_fin0 (1 - d).toNat (A⁻¹.mulVec (![pt.1.1, pt.1.2] + (-q1)), lam0⁻¹ * pt.2)
        ⟨hMaps_lin (hMaps_tr hpt.1), mul_ne_zero (inv_ne_zero hlam0_ne) hpt.2⟩
      exact h2.symm.trans (by dsimp only [h4TransModPull]; rw [← h1]; dsimp only [h4LinearModPull]; rw [h0, mul_zero])
    · rfl
  refine ⟨huInv_ana, fun pt hpt => ?_, ?_, fun i => ?_⟩
  · simp only [opModPrincipal, uInv, opModOfH3Form, le_refl, ↓reduceIte, sub_self, Int.toNat_zero,
      h4TransModPull, h4LinearModPull, opModToH3Form, Nat.cast_zero]
    set q' : H3ModQ := A⁻¹.mulVec (![pt.1.1, pt.1.2] + -q1)
    have hq'_mem : q' ∈ V_fin := hMaps_lin (hMaps_tr hpt.1)
    have h1 := hU1I.2.1 ((q' 0, q' 1), lam0⁻¹ * pt.2)
      ⟨by show (![q' 0, q' 1] : H3ModQ) ∈ V_fin
          rw [show (![q' 0, q' 1] : H3ModQ) = q' from funext fun i => by fin_cases i <;> rfl]
          exact hq'_mem,
       mul_ne_zero (inv_ne_zero hlam0_ne) hpt.2⟩
    simp only [opModPrincipal, show (![q' 0, q' 1] : H3ModQ) = q' from funext fun i => by fin_cases i <;> rfl] at h1
    rw [h1]
    have hAq' : (g2JacQ χ q0).mulVec q' + χ q0 = ![pt.1.1, pt.1.2] := by
      change A.mulVec (A⁻¹.mulVec (![pt.1.1, pt.1.2] + -q1)) + q1 = ![pt.1.1, pt.1.2]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA_ne),
        Matrix.one_mulVec, neg_add_cancel_right]
    rw [hAq']; simp only [sub_add_cancel, mul_inv, inv_inv]
    rw [← mul_assoc, inv_mul_cancel₀ hJ0_ne, one_mul]
  · have hDef := (h4b2b_contactTransOpLift_zero_defs hA hB1 (-q0)).1
    have hψI_loc := hψInv_sh _ _ hOU_tgt hCU_tgt Set.Subset.rfl hOU_r hCU_r hUr_sub_Us hΦInv_r_maps
    have hψI_eq := hψI_loc.1 _ _ (fun d q hq => hDef d q hq.1)
    have hP0_s : f1ZIsAnalytic 1 (h3Tube V_s' rZ_u rTh_u) (ψInv g1OpP0) :=
      hA.2.2.2.2.2.2.2.2.2.2.1 1 (h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r) _ _
        (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_u rTh_u) (h4b2b_isConic_h3Tube V_s' rZ_u rTh_u)
        (fun _ h => ⟨h.1, hVs'_sub_r h.2.1, h.2.2.1.trans_le (min_le_left _ _), h.2.2.2.1.trans_le (min_le_left _ _), h.2.2.2.2.trans_le (min_le_left _ _)⟩)
        ((hψI_loc.2.2.2.2.1 1 g1OpP0 (hA.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ hOU_tgt hCU_tgt (fun _ h => h.1) hOpP0_all)).1)
    have hP0_s' := hA.2.2.2.2.2.2.2.2.2.2.2.1 1 _ _ _ hP0_s
      (fun d q hq => (hψI_eq d q ⟨hq.1, hVs'_sub_r hq.2.1, hq.2.2.1.trans_le (min_le_left _ _), hq.2.2.2.1.trans_le (min_le_left _ _), hq.2.2.2.2.trans_le (min_le_left _ _)⟩).symm)
    intro d pt hpt
    exact (hLaws_s.1 1 0 _ _ _ _ hP0_s hP0_s' huInv_ana huInv_ana
      (fun deg w hw => (hψI_eq deg w ⟨hw.1, hVs'_sub_r hw.2.1, hw.2.2.1.trans_le (min_le_left _ _), hw.2.2.2.1.trans_le (min_le_left _ _), hw.2.2.2.2.trans_le (min_le_left _ _)⟩).symm)
      (fun _ _ _ => rfl) d pt hpt).trans (hAnn_from_ψ1I g1OpP0 hOpP0_all hU1I.2.2.1 d pt hpt)
  · have hDef := (h4b2b_contactTransOpLift_zero_defs hA hB1 (-q0)).2 i
    simpa [hDef] using hAnn_from_ψ1I (g1OpDq i) (hOpDq_all i) (hU1I.2.2.2 i)

/-- Step 5a (pointwise in `μ`): forward semilinearity of `τ` via `hA.2.2.2.1.1`. -/
private lemma h4b2b_step5_fwd
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V_src V_tgt V_s' V_t' V1 V2 : Set H3ModQ} {rZ_s rTh_s rZ_t rTh_t rZ' rTh' rZ1 rTh1 rZ2 rTh2 : ℝ}
    {Φ : F1PhasePt → F1PhasePt} {χ : H3ModQ → H3ModQ} {lam : H3ModQ → ℂ}
    {ψ : F1ZSym → F1ZSym} {u : OpModSec}
    (hVs'_sub_src : V_s' ⊆ V_src) (hVt'_sub : V_t' ⊆ V_tgt)
    (hrZ'_le : rZ' ≤ rZ_t) (hrTh'_le : rTh' ≤ rTh_t)
    (hOV1 : IsOpen V1) (hV1s : V1 ⊆ V_s') (hOV2 : IsOpen V2) (hV2t : V2 ⊆ V_t')
    (hrZ1 : 0 < rZ1) (hrZ1s : rZ1 ≤ rZ_s) (hrTh1 : 0 < rTh1) (hrTh1s : rTh1 ≤ rTh_s)
    (hrZ2 : 0 < rZ2) (hrZ2' : rZ2 ≤ rZ') (hrTh2 : 0 < rTh2) (hrTh2' : rTh2 ≤ rTh')
    (hΦ_cont : ContinuousOn Φ (h3Tube V_tgt rZ_t rTh_t))
    (hΦ_homog : ∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hΦ_L0 : ∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 → Φ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0]))
    (hlam_ne : ∀ q ∈ V_tgt, lam q ≠ 0)
    (hψ_sh : f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) ψ Φ)
    (hMχ : Set.MapsTo χ V2 V1) (hMΦ : Set.MapsTo Φ (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1))
    (hu_spec :
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t' ∧ pt.2 ≠ 0}
      opModIsAnalytic 0 W_t u ∧
      opModEqOn W_t (h4GermStdModAct (ψ g1OpP0) u) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_t (h4GermStdModAct (ψ (g1OpDq i)) u) (fun _ _ _ => 0))) :
    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
    let τ : OpModSec → OpModSec := fun v => h4GermStdModAct (ψ (fun d y p => v d (y 1, y 2) (p 0))) u
    h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2 h4GermStdModAct h4GermStdModAct ψ τ ∧
    opModEqOn W2 (τ opModGen0) u := by
  intro W1 W2 τ
  have hW2_sub : W2 ⊆ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t' ∧ pt.2 ≠ 0} := fun _ h => ⟨hV2t h.1, h.2⟩
  have hU1_sub : h3Tube V1 rZ1 rTh1 ⊆ h3Tube V_src rZ_s rTh_s := fun _ h =>
    ⟨h.1, hVs'_sub_src (hV1s h.2.1), h.2.2.1.trans_le hrZ1s, h.2.2.2.1.trans_le hrTh1s, h.2.2.2.2.trans_le hrTh1s⟩
  have hU2_sub : h3Tube V2 rZ2 rTh2 ⊆ h3Tube V_tgt rZ_t rTh_t := fun _ h =>
    ⟨h.1, hVt'_sub (hV2t h.2.1), h.2.2.1.trans_le (hrZ2'.trans hrZ'_le),
      h.2.2.2.1.trans_le (hrTh2'.trans hrTh'_le), h.2.2.2.2.trans_le (hrTh2'.trans hrTh'_le)⟩
  have hu_W2 : opModIsAnalytic 0 W2 u :=
    h4b2b_opMod_restr (h4b2b_isOpen_opModDom hOV2) (h4b2b_isConic_opModDom V2) hW2_sub hu_spec.1
  exact hA.2.2.2.1.1 (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) W1 W2 Φ ψ u
    (h4b2b_isOpen_h3Tube hOV1 rZ1 rTh1) (h4b2b_isConic_h3Tube V1 rZ1 rTh1) (fun _ h => h.1)
    (h4b2b_isOpen_h3Tube hOV2 rZ2 rTh2) (h4b2b_isConic_h3Tube V2 rZ2 rTh2)
    (h4b2b_isOpen_opModDom hOV1) (h4b2b_isConic_opModDom V1)
    (h4b2b_isOpen_opModDom hOV2) (h4b2b_isConic_opModDom V2)
    (hΦ_cont.mono hU2_sub) (fun q hq c hc => hΦ_homog q (hU2_sub hq) c hc) hMΦ
    (fun A B hAo hAc hAs hBo hBc hBs hM => hψ_sh A B hAo hAc (hAs.trans hU1_sub) hBo hBc (hBs.trans hU2_sub) hM)
    (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hrZ1], by simp [hrTh1], by simp [hrTh1]⟩)
    (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩)
    (fun pt hpt => ⟨(χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1), lam ![pt.1.1, pt.1.2] * pt.2,
      ⟨by simpa [show (![χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1] : H3ModQ) = χ ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl] using hMχ hpt.1,
       mul_ne_zero (hlam_ne _ (hVt'_sub (hV2t hpt.1))) hpt.2⟩,
      hΦ_L0 _ (hVt'_sub (hV2t hpt.1)) pt.2 hpt.2⟩)
    hu_W2 (fun d pt hpt => hu_spec.2.1 d pt (hW2_sub hpt)) (fun i d pt hpt => hu_spec.2.2 i d pt (hW2_sub hpt))

/-- Step 5b (pointwise in `μ`): backward semilinearity of `τInv` via `hA.2.2.2.1.1`. -/
private lemma h4b2b_step5_bwd
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V_src V_tgt V_s' V_t' V1 V2 : Set H3ModQ} {q_c : H3ModQ}
    {rZ_s rTh_s rZ_t rTh_t ρ_r rZ_r rTh_r rZ' rTh' rZ1 rTh1 rZ2 rTh2 : ℝ}
    {ΦInv : F1PhasePt → F1PhasePt} {χInv : H3ModQ → H3ModQ} {lam : H3ModQ → ℂ}
    {ψInv : F1ZSym → F1ZSym} {uInv : OpModSec}
    (hrZr_p : 0 < rZ_r) (hrThr_p : 0 < rTh_r) (hrZr_le : rZ_r ≤ rZ_s) (hrThr_le : rTh_r ≤ rTh_s)
    (hBr_sub_Vs : Metric.ball q_c ρ_r ⊆ V_src)
    (hVs'_sub_r : V_s' ⊆ Metric.ball q_c ρ_r) (hVt'_sub : V_t' ⊆ V_tgt)
    (hrZ'_le : rZ' ≤ rZ_t) (hrTh'_le : rTh' ≤ rTh_t)
    (hOV1 : IsOpen V1) (hV1s : V1 ⊆ V_s') (hOV2 : IsOpen V2) (hV2t : V2 ⊆ V_t')
    (hrZ1 : 0 < rZ1) (hrTh1 : 0 < rTh1)
    (hrZ2 : 0 < rZ2) (hrZ2' : rZ2 ≤ rZ') (hrTh2 : 0 < rTh2) (hrTh2' : rTh2 ≤ rTh')
    (hΦInv_cont : ContinuousOn ΦInv (h3Tube V_src rZ_s rTh_s))
    (hΦInv_homog : ∀ z ∈ h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
      ΦInv (z.1, c • z.2) = ((ΦInv z).1, c • (ΦInv z).2))
    (hΦInv_L0 : ∀ q ∈ Metric.ball q_c ρ_r, ∀ t : ℂ, t ≠ 0 →
      ΦInv (![0, q 0, q 1], ![t, 0, 0]) = (![0, χInv q 0, χInv q 1], ![(lam (χInv q))⁻¹ * t, 0, 0]))
    (hlam_ne : ∀ q ∈ V_tgt, lam q ≠ 0)
    (hψInv_sh : f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ψInv ΦInv)
    (hMχI : Set.MapsTo χInv V1 V2) (hMΦI : Set.MapsTo ΦInv (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2))
    (huInv_spec :
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s' ∧ pt.2 ≠ 0}
      opModIsAnalytic 0 W_s uInv ∧
      opModEqOn W_s (h4GermStdModAct (ψInv g1OpP0) uInv) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_s (h4GermStdModAct (ψInv (g1OpDq i)) uInv) (fun _ _ _ => 0))) :
    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
    let τInv : OpModSec → OpModSec := fun w => h4GermStdModAct (ψInv (fun d y p => w d (y 1, y 2) (p 0))) uInv
    h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1 h4GermStdModAct h4GermStdModAct ψInv τInv ∧
    opModEqOn W1 (τInv opModGen0) uInv := by
  intro W1 W2 τInv
  let rZ1' : ℝ := min rZ1 rZ_r
  let rTh1' : ℝ := min rTh1 rTh_r
  have hrZ1'_p : 0 < rZ1' := lt_min hrZ1 hrZr_p
  have hrTh1'_p : 0 < rTh1' := lt_min hrTh1 hrThr_p
  have hW1_sub : W1 ⊆ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s' ∧ pt.2 ≠ 0} := fun _ h => ⟨hV1s h.1, h.2⟩
  have hUr_sub_Us : h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r ⊆ h3Tube V_src rZ_s rTh_s := fun _ h =>
    ⟨h.1, hBr_sub_Vs h.2.1, h.2.2.1.trans_le hrZr_le, h.2.2.2.1.trans_le hrThr_le, h.2.2.2.2.trans_le hrThr_le⟩
  have hU1'_sub_r : h3Tube V1 rZ1' rTh1' ⊆ h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r := fun _ h =>
    ⟨h.1, hVs'_sub_r (hV1s h.2.1), h.2.2.1.trans_le (min_le_right _ _), h.2.2.2.1.trans_le (min_le_right _ _), h.2.2.2.2.trans_le (min_le_right _ _)⟩
  have hU1'_sub : h3Tube V1 rZ1' rTh1' ⊆ h3Tube V1 rZ1 rTh1 := fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1.trans_le (min_le_left _ _), h.2.2.2.1.trans_le (min_le_left _ _), h.2.2.2.2.trans_le (min_le_left _ _)⟩
  have hU2_sub : h3Tube V2 rZ2 rTh2 ⊆ h3Tube V_tgt rZ_t rTh_t := fun _ h =>
    ⟨h.1, hVt'_sub (hV2t h.2.1), h.2.2.1.trans_le (hrZ2'.trans hrZ'_le),
      h.2.2.2.1.trans_le (hrTh2'.trans hrTh'_le), h.2.2.2.2.trans_le (hrTh2'.trans hrTh'_le)⟩
  have huI_W1 : opModIsAnalytic 0 W1 uInv :=
    h4b2b_opMod_restr (h4b2b_isOpen_opModDom hOV1) (h4b2b_isConic_opModDom V1) hW1_sub huInv_spec.1
  exact hA.2.2.2.1.1 (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1' rTh1') W2 W1 ΦInv ψInv uInv
    (h4b2b_isOpen_h3Tube hOV2 rZ2 rTh2) (h4b2b_isConic_h3Tube V2 rZ2 rTh2) (fun _ h => h.1)
    (h4b2b_isOpen_h3Tube hOV1 rZ1' rTh1') (h4b2b_isConic_h3Tube V1 rZ1' rTh1')
    (h4b2b_isOpen_opModDom hOV2) (h4b2b_isConic_opModDom V2)
    (h4b2b_isOpen_opModDom hOV1) (h4b2b_isConic_opModDom V1)
    (hΦInv_cont.mono (hU1'_sub_r.trans hUr_sub_Us))
    (fun q hq c hc => hΦInv_homog q (hU1'_sub_r hq) c hc)
    (fun z hz => hMΦI (hU1'_sub hz))
    (fun A B hAo hAc hAs hBo hBc hBs hM => hψInv_sh A B hAo hAc (hAs.trans hU2_sub) hBo hBc (hBs.trans (hU1'_sub_r.trans hUr_sub_Us)) hM)
    (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩)
    (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hrZ1'_p], by simp [hrTh1'_p], by simp [hrTh1'_p]⟩)
    (fun pt hpt => ⟨(χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1), (lam (χInv ![pt.1.1, pt.1.2]))⁻¹ * pt.2,
      ⟨by simpa [show (![χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1] : H3ModQ) = χInv ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl] using hMχI hpt.1,
       mul_ne_zero (inv_ne_zero (hlam_ne _ (hVt'_sub (hV2t (hMχI hpt.1))))) hpt.2⟩,
      hΦInv_L0 _ (hVs'_sub_r (hV1s hpt.1)) pt.2 hpt.2⟩)
    huI_W1 (fun d pt hpt => huInv_spec.2.1 d pt (hW1_sub hpt)) (fun i d pt hpt => huInv_spec.2.2 i d pt (hW1_sub hpt))
/-- Step 6a (pointwise in `μ`): left inverse `τInv (τ v) = v` on `W1` via `hA.2.2.2.1.2`. -/
private lemma h4b2b_step6a_left_inv
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V_src V_tgt V_s' V_t' V1 V2 : Set H3ModQ} {q_c : H3ModQ}
    {rZ_s rTh_s rZ_t rTh_t ρ_r rZ_r rTh_r rZ' rTh' : ℝ}
    {Φ ΦInv : F1PhasePt → F1PhasePt} {χ χInv : H3ModQ → H3ModQ} {lam J : H3ModQ → ℂ}
    {ψ ψInv : F1ZSym → F1ZSym} {u uInv : OpModSec}
    (hOVs : IsOpen V_src) (hOVt : IsOpen V_tgt)
    (hrZs : 0 < rZ_s) (hrThs : 0 < rTh_s)
    (hrZr_p : 0 < rZ_r) (hrThr_p : 0 < rTh_r) (hrZr_le : rZ_r ≤ rZ_s) (hrThr_le : rTh_r ≤ rTh_s)
    (hBr_sub_Vs : Metric.ball q_c ρ_r ⊆ V_src)
    (hVs'_sub_r : V_s' ⊆ Metric.ball q_c ρ_r) (hVt'_sub : V_t' ⊆ V_tgt)
    (hrZ'_p : 0 < rZ') (hrTh'_p : 0 < rTh') (hrZ'_le : rZ' ≤ rZ_t) (hrTh'_le : rTh' ≤ rTh_t)
    (hOV1 : IsOpen V1) (hV1s : V1 ⊆ V_s') (hOV2 : IsOpen V2) (hV2t : V2 ⊆ V_t')
    (hΦ_cont : ContinuousOn Φ (h3Tube V_tgt rZ_t rTh_t))
    (hΦInv_cont : ContinuousOn ΦInv (h3Tube V_src rZ_s rTh_s))
    (hχ_cont : ContinuousOn χ V_tgt) (hχInv_cont : ContinuousOn χInv V_src)
    (hlam_ne : ∀ q ∈ V_tgt, lam q ≠ 0) (hJ_ne : ∀ q ∈ V_tgt, J q ≠ 0)
    (hχ_right : ∀ q ∈ Metric.ball q_c ρ_r, χ (χInv q) = q)
    (hΦ_homog : ∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hΦ_L0 : ∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 → Φ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0]))
    (hΦInv_right : ∀ z ∈ h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r, Φ (ΦInv z) = z)
    (hΦInv_homog : ∀ z ∈ h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
      ΦInv (z.1, c • z.2) = ((ΦInv z).1, c • (ΦInv z).2))
    (hΦInv_L0 : ∀ q ∈ Metric.ball q_c ρ_r, ∀ t : ℂ, t ≠ 0 →
      ΦInv (![0, q 0, q 1], ![t, 0, 0]) = (![0, χInv q 0, χInv q 1], ![(lam (χInv q))⁻¹ * t, 0, 0]))
    (hψ_sh : f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) ψ Φ)
    (hψInv_sh : f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ψInv ΦInv)
    (hψ_inv_left : ∀ U1 U2, IsOpen U1 → f1IsConic U1 → U1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen U2 → f1IsConic U2 → U2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      Set.MapsTo Φ U2 U1 → Set.MapsTo ΦInv U1 U2 →
      ∀ m P, f1ZIsAnalytic m U1 P → f1ZEqOn U1 (ψInv (ψ P)) P)
    (hMχI : Set.MapsTo χInv V1 V2)
    (hu_spec :
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t' ∧ pt.2 ≠ 0}
      opModIsAnalytic 0 W_t u ∧
      (∀ pt ∈ W_t, opModPrincipal 0 u pt.1 pt.2 = J ![pt.1.1, pt.1.2]) ∧
      opModEqOn W_t (h4GermStdModAct (ψ g1OpP0) u) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_t (h4GermStdModAct (ψ (g1OpDq i)) u) (fun _ _ _ => 0)))
    (huInv_spec :
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s' ∧ pt.2 ≠ 0}
      opModIsAnalytic 0 W_s uInv ∧
      (∀ pt ∈ W_s, opModPrincipal 0 uInv pt.1 pt.2 = (J (χInv ![pt.1.1, pt.1.2]))⁻¹) ∧
      opModEqOn W_s (h4GermStdModAct (ψInv g1OpP0) uInv) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_s (h4GermStdModAct (ψInv (g1OpDq i)) uInv) (fun _ _ _ => 0))) :
    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
    let τ : OpModSec → OpModSec := fun v => h4GermStdModAct (ψ (fun d y p => v d (y 1, y 2) (p 0))) u
    let τInv : OpModSec → OpModSec := fun w => h4GermStdModAct (ψInv (fun d y p => w d (y 1, y 2) (p 0))) uInv
    ∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv (τ v)) v := by
  intro W1 τ τInv
  have hVs'_sub_src : V_s' ⊆ V_src := hVs'_sub_r.trans hBr_sub_Vs
  have hUr_sub_Us : h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r ⊆ h3Tube V_src rZ_s rTh_s := fun _ h =>
    ⟨h.1, hBr_sub_Vs h.2.1, h.2.2.1.trans_le hrZr_le, h.2.2.2.1.trans_le hrThr_le, h.2.2.2.2.trans_le hrThr_le⟩
  have hTube_t'_sub : h3Tube V_t' rZ' rTh' ⊆ h3Tube V_tgt rZ_t rTh_t := fun _ h =>
    ⟨h.1, hVt'_sub h.2.1, h.2.2.1.trans_le hrZ'_le, h.2.2.2.1.trans_le hrTh'_le, h.2.2.2.2.trans_le hrTh'_le⟩
  have hOU_src : IsOpen (h3Tube V_src rZ_s rTh_s) := h4b2b_isOpen_h3Tube hOVs rZ_s rTh_s
  have hOU_tgt : IsOpen (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isOpen_h3Tube hOVt rZ_t rTh_t
  have hOW1 := h4b2b_isOpen_opModDom hOV1
  have hCW1 := h4b2b_isConic_opModDom V1
  have hLoc_1 : ∀ (V : Set H3ModQ) (rZ rTh : ℝ), IsOpen V → V ⊆ V1 → 0 < rZ → 0 < rTh →
      ∀ q_a ∈ V, ∃ (ρ1 ρ2 ρ1' : ℝ), 0 < ρ1' ∧ ρ1' ≤ ρ1 ∧ 0 < ρ2 ∧
        let B1 := Metric.ball q_a ρ1
        let B2 := Metric.ball (χInv q_a) ρ2
        let B1' := Metric.ball q_a ρ1'
        B1 ⊆ V ∧ B2 ⊆ V2 ∧ ρ1 ≤ min rZ rZ_r ∧ ρ1 ≤ min rTh rTh_r ∧ ρ2 ≤ rZ' ∧ ρ2 ≤ rTh' ∧
        Set.MapsTo χ B2 B1 ∧ Set.MapsTo χInv B1' B2 ∧
        Set.MapsTo Φ (h3Tube B2 ρ2 ρ2) (h3Tube B1 ρ1 ρ1) ∧
        Set.MapsTo ΦInv (h3Tube B1' ρ1' ρ1') (h3Tube B2 ρ2 ρ2) ∧
        (∀ m P, f1ZIsAnalytic m (h3Tube B1 ρ1 ρ1) P → f1ZEqOn (h3Tube B1 ρ1 ρ1) (ψInv (ψ P)) P) := by
    intro V rZ rTh hOV hVV1 hrZ hrTh q_a hqa
    have hqa1 : q_a ∈ V1 := hVV1 hqa
    have hqb : χInv q_a ∈ V2 := hMχI hqa1
    have hqa_pt_mem : ((![0, q_a 0, q_a 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V_src rZ_s rTh_s :=
      hUr_sub_Us ⟨one_ne_zero, by simpa [h3BaseQ, show (![q_a 0, q_a 1] : H3ModQ) = q_a from funext fun i => by fin_cases i <;> rfl] using hVs'_sub_r (hV1s hqa1),
        by simp [hrZr_p], by simp [hrThr_p], by simp [hrThr_p]⟩
    have hΦI_qa : ΦInv (![0, q_a 0, q_a 1], ![1, 0, 0]) ∈ h3Tube V2 rZ' rTh' := by
      rw [hΦInv_L0 q_a (hVs'_sub_r (hV1s hqa1)) 1 one_ne_zero]
      refine ⟨mul_ne_zero (inv_ne_zero (hlam_ne _ (hVt'_sub (hV2t hqb)))) one_ne_zero,
        by simpa [h3BaseQ, show (![χInv q_a 0, χInv q_a 1] : H3ModQ) = χInv q_a from funext fun i => by fin_cases i <;> rfl] using hqb,
        by simp [hrZ'_p], by simp [hrTh'_p], by simp [hrTh'_p]⟩
    obtain ⟨_, ρ1, _, h0_w1, _, hρ1_p, hρ1_Z, hρ1_Th, hB1_sub, hΦI_1⟩ := h4b2b_conic_tube_shrink (E := ℂ) (Ω := Set.univ) (μ0 := 0)
      (F := fun p : ℂ × F1PhasePt => ΦInv p.2)
      isOpen_univ hOV trivial hqa (lt_min hrZ hrZr_p) (lt_min hrTh hrThr_p)
      (h4b2b_isOpen_h3Tube hOV2 rZ' rTh') (h4b2b_isConic_h3Tube V2 rZ' rTh')
      ((hΦInv_cont.continuousAt (hOU_src.mem_nhds hqa_pt_mem)).comp (f := Prod.snd) continuousAt_snd)
      (fun _ _ pt hpt c hc => hΦInv_homog pt
        ⟨hpt.1, hVs'_sub_r (hV1s (hVV1 hpt.2.1)), hpt.2.2.1.trans_le (min_le_right _ _),
          hpt.2.2.2.1.trans_le (min_le_right _ _), hpt.2.2.2.2.trans_le (min_le_right _ _)⟩ c hc)
      hΦI_qa
    set B1 : Set H3ModQ := Metric.ball q_a ρ1
    set U1 : Set F1PhasePt := h3Tube B1 ρ1 ρ1
    have hU1_sub_r : U1 ⊆ h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r := fun _ h =>
      ⟨h.1, hVs'_sub_r (hV1s (hVV1 (hB1_sub h.2.1))), h.2.2.1.trans_le (hρ1_Z.trans (min_le_right _ _)),
        h.2.2.2.1.trans_le (hρ1_Th.trans (min_le_right _ _)), h.2.2.2.2.trans_le (hρ1_Th.trans (min_le_right _ _))⟩
    have hΦI_U1 : Set.MapsTo ΦInv U1 (h3Tube V2 rZ' rTh') := hΦI_1 0 h0_w1
    set V2_m : Set F1PhasePt := h3Tube V2 rZ' rTh' ∩ Φ ⁻¹' U1
    have hΦ_cont2 : ContinuousOn Φ (h3Tube V2 rZ' rTh') :=
      hΦ_cont.mono (fun z hz => hTube_t'_sub ⟨hz.1, hV2t hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩)
    have hOV2m : IsOpen V2_m := hΦ_cont2.isOpen_inter_preimage (h4b2b_isOpen_h3Tube hOV2 rZ' rTh') (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1)
    have hCV2m : f1IsConic V2_m := fun z hz c hc =>
      ⟨h4b2b_isConic_h3Tube V2 rZ' rTh' z hz.1 c hc, by
        change Φ (z.1, c • z.2) ∈ U1
        rw [hΦ_homog z (hTube_t'_sub ⟨hz.1.1, hV2t hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2.1, hz.1.2.2.2.2⟩) c hc]
        exact h4b2b_isConic_h3Tube B1 ρ1 ρ1 _ hz.2 c hc⟩
    have hCancel := hψ_inv_left U1 V2_m (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
      (hU1_sub_r.trans hUr_sub_Us) hOV2m hCV2m (Set.inter_subset_left.trans fun _ h => hTube_t'_sub ⟨h.1, hV2t h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun _ h => h.2) (fun z hz => ⟨hΦI_U1 hz, by change Φ (ΦInv z) ∈ U1; rw [hΦInv_right z (hU1_sub_r hz)]; exact hz⟩)
    have hqb_pt_mem : ((![0, χInv q_a 0, χInv q_a 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V_tgt rZ_t rTh_t :=
      hTube_t'_sub ⟨one_ne_zero, by simpa [h3BaseQ, show (![χInv q_a 0, χInv q_a 1] : H3ModQ) = χInv q_a from funext fun i => by fin_cases i <;> rfl] using hV2t hqb,
        by simp [hrZ'_p], by simp [hrTh'_p], by simp [hrTh'_p]⟩
    have hΦ_qb : Φ (![0, χInv q_a 0, χInv q_a 1], ![1, 0, 0]) ∈ U1 := by
      rw [hΦ_L0 _ (hVt'_sub (hV2t hqb)) 1 one_ne_zero, hχ_right q_a (hVs'_sub_r (hV1s hqa1))]
      refine ⟨mul_ne_zero (hlam_ne _ (hVt'_sub (hV2t hqb))) one_ne_zero, ?_,
        by simp [hρ1_p], by simp [hρ1_p], by simp [hρ1_p]⟩
      rw [show h3BaseQ (![0, q_a 0, q_a 1], ![lam (χInv q_a) * 1, 0, 0]) = q_a from funext fun i => by fin_cases i <;> rfl]
      exact Metric.mem_ball_self hρ1_p
    obtain ⟨_, ρ2a, _, h0_w2, _, hρ2a_p, hρ2a_Z, hρ2a_Th, hB2a_sub, hΦ_2⟩ := h4b2b_conic_tube_shrink (E := ℂ) (Ω := Set.univ) (μ0 := 0)
      (F := fun p : ℂ × F1PhasePt => Φ p.2)
      isOpen_univ hOV2 trivial hqb hrZ'_p hrTh'_p
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
      ((hΦ_cont.continuousAt (hOU_tgt.mem_nhds hqb_pt_mem)).comp (f := Prod.snd) continuousAt_snd)
      (fun _ _ pt hpt c hc => hΦ_homog pt (hTube_t'_sub ⟨hpt.1, hV2t hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩) c hc)
      hΦ_qb
    obtain ⟨ρ2b, hρ2b_p, hχ_2⟩ := Metric.mem_nhds_iff.mp
      ((hχ_cont.continuousAt (hOVt.mem_nhds (hVt'_sub (hV2t hqb)))).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by rw [hχ_right q_a (hVs'_sub_r (hV1s hqa1))]; exact Metric.mem_ball_self hρ1_p : χ (χInv q_a) ∈ B1)))
    let ρ2 : ℝ := min ρ2a ρ2b
    have hρ2_p : 0 < ρ2 := lt_min hρ2a_p hρ2b_p
    set B2 : Set H3ModQ := Metric.ball (χInv q_a) ρ2
    have hΦI_qa2 : ΦInv (![0, q_a 0, q_a 1], ![1, 0, 0]) ∈ h3Tube B2 ρ2 ρ2 := by
      rw [hΦInv_L0 q_a (hVs'_sub_r (hV1s hqa1)) 1 one_ne_zero]
      refine ⟨mul_ne_zero (inv_ne_zero (hlam_ne _ (hVt'_sub (hV2t hqb)))) one_ne_zero, ?_,
        by simp [hρ2_p], by simp [hρ2_p], by simp [hρ2_p]⟩
      rw [show h3BaseQ (![0, χInv q_a 0, χInv q_a 1], ![(lam (χInv q_a))⁻¹ * 1, 0, 0]) = χInv q_a from
        funext fun i => by fin_cases i <;> rfl]
      exact Metric.mem_ball_self hρ2_p
    obtain ⟨_, ρ1'a, _, h0_w3, _, hρ1'a_p, hρ1'a_Z, _, _, hΦI_1'⟩ := h4b2b_conic_tube_shrink (E := ℂ) (Ω := Set.univ) (μ0 := 0)
      (F := fun p : ℂ × F1PhasePt => ΦInv p.2)
      isOpen_univ Metric.isOpen_ball trivial (Metric.mem_ball_self hρ1_p) hρ1_p hρ1_p
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2)
      ((hΦInv_cont.continuousAt (hOU_src.mem_nhds hqa_pt_mem)).comp (f := Prod.snd) continuousAt_snd)
      (fun _ _ pt hpt c hc => hΦInv_homog pt (hU1_sub_r hpt) c hc)
      hΦI_qa2
    obtain ⟨ρ1'b, hρ1'b_p, hχI_1'⟩ := Metric.mem_nhds_iff.mp
      ((hχInv_cont.continuousAt (hOVs.mem_nhds (hVs'_sub_src (hV1s hqa1)))).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ2_p : χInv q_a ∈ B2)))
    let ρ1' : ℝ := min ρ1'a ρ1'b
    have hρ1'_p : 0 < ρ1' := lt_min hρ1'a_p hρ1'b_p
    refine ⟨ρ1, ρ2, ρ1', hρ1'_p, (min_le_left _ _).trans hρ1'a_Z, hρ2_p, hB1_sub,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hB2a_sub, hρ1_Z, hρ1_Th,
      (min_le_left _ _).trans hρ2a_Z, (min_le_left _ _).trans hρ2a_Th,
      fun q hq => hχ_2 (Metric.ball_subset_ball (min_le_right _ _) hq),
      fun q hq => hχI_1' (Metric.ball_subset_ball (min_le_right _ _) hq),
      fun pt hpt => hΦ_2 0 h0_w2 ⟨hpt.1, Metric.ball_subset_ball (min_le_left _ _) hpt.2.1,
        hpt.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.2.trans_le (min_le_left _ _)⟩,
      fun pt hpt => hΦI_1' 0 h0_w3 ⟨hpt.1, Metric.ball_subset_ball (min_le_left _ _) hpt.2.1,
        hpt.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.2.trans_le (min_le_left _ _)⟩,
      hCancel⟩
  refine hA.2.2.2.1.2 W1 (fun v => τInv (τ v)) hOW1 hCW1 (fun V rZ rTh hOV hrZ hrTh hW0_sub => ?_) (fun pt hpt => ?_)
  · let W0 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
    have hVV1 : V ⊆ V1 := fun q hq => by
      have h := hW0_sub (⟨by simpa [show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, one_ne_zero⟩ : ((q 0, q 1), (1 : ℂ)) ∈ W0)
      simpa [show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using h.1
    have hLocal_semi : ∀ q_a ∈ V, ∃ (B1' : Set H3ModQ), IsOpen B1' ∧ q_a ∈ B1' ∧ B1' ⊆ V ∧
        let W1' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B1' ∧ pt.2 ≠ 0}
        (∀ d m1 m2, opModIsAnalytic d W0 m1 → opModIsAnalytic d W0 m2 → opModEqOn W0 m1 m2 → opModEqOn W1' (τInv (τ m1)) (τInv (τ m2))) ∧
        (∀ d m1 m2, opModIsAnalytic d W0 m1 → opModIsAnalytic d W0 m2 → opModEqOn W1' (τInv (τ (opModAdd m1 m2))) (opModAdd (τInv (τ m1)) (τInv (τ m2)))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W0 v → opModEqOn W1' (τInv (τ (opModSmul c v))) (opModSmul c (τInv (τ v)))) ∧
        (∀ d v, opModIsAnalytic d W0 v → opModIsAnalytic d W1' (τInv (τ v))) ∧
        (∀ m d P v, f1ZIsAnalytic m (h3Tube V rZ rTh) P → opModIsAnalytic d W0 v →
          opModEqOn W1' (τInv (τ (h4GermStdModAct P v))) (h4GermStdModAct P (τInv (τ v)))) := by
      intro q_a hqa
      obtain ⟨ρ1, ρ2, ρ1', hρ1'_p, hρ1'_le, hρ2_p, hB1, hB2, hρ1Z, hρ1Th, hρ2Z, hρ2Th, hMχ21, hMχI12, hMΦ21, hMΦI12, hCanc⟩ :=
        hLoc_1 V rZ rTh hOV hVV1 hrZ hrTh q_a hqa
      let B1 := Metric.ball q_a ρ1
      let B2 := Metric.ball (χInv q_a) ρ2
      let B1' := Metric.ball q_a ρ1'
      let W1b : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B1 ∧ pt.2 ≠ 0}
      let W2b : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B2 ∧ pt.2 ≠ 0}
      let W1' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B1' ∧ pt.2 ≠ 0}
      have hρ1_p : 0 < ρ1 := lt_of_lt_of_le hρ1'_p hρ1'_le
      have hS1 := (h4b2b_step5_fwd hA hVs'_sub_src hVt'_sub hrZ'_le hrTh'_le Metric.isOpen_ball (hB1.trans (hVV1.trans hV1s))
        Metric.isOpen_ball (hB2.trans hV2t) hρ1_p (hρ1Z.trans ((min_le_right _ _).trans hrZr_le))
        hρ1_p (hρ1Th.trans ((min_le_right _ _).trans hrThr_le)) hρ2_p hρ2Z hρ2_p hρ2Th
        hΦ_cont hΦ_homog hΦ_L0 hlam_ne hψ_sh hMχ21 hMΦ21 ⟨hu_spec.1, hu_spec.2.2.1, hu_spec.2.2.2⟩).1
      have hS2 := (h4b2b_step5_bwd hA hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hVs'_sub_r hVt'_sub hrZ'_le hrTh'_le
        Metric.isOpen_ball ((Metric.ball_subset_ball hρ1'_le).trans (hB1.trans (hVV1.trans hV1s)))
        Metric.isOpen_ball (hB2.trans hV2t) hρ1'_p hρ1'_p hρ2_p hρ2Z hρ2_p hρ2Th
        hΦInv_cont hΦInv_homog hΦInv_L0 hlam_ne hψInv_sh hMχI12 hMΦI12 ⟨huInv_spec.1, huInv_spec.2.2.1, huInv_spec.2.2.2⟩).1
      have hW1b_sub : W1b ⊆ W0 := fun _ h => ⟨hB1 h.1, h.2⟩
      refine ⟨B1', Metric.isOpen_ball, Metric.mem_ball_self hρ1'_p, (Metric.ball_subset_ball hρ1'_le).trans hB1,
        fun d m1 m2 hm1 hm2 heq => ?_, fun d m1 m2 hm1 hm2 => ?_, fun d c v hv => ?_, fun d v hv => ?_, fun m d P v hP hv => ?_⟩
      · have hm1' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1) hW1b_sub hm1
        have hm2' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1) hW1b_sub hm2
        exact hS2.1 d _ _ (hS1.2.2.2.1 d m1 hm1') (hS1.2.2.2.1 d m2 hm2') (hS1.1 d m1 m2 hm1' hm2' fun k pt hpt => heq k pt (hW1b_sub hpt))
      · have hm1' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1) hW1b_sub hm1
        have hm2' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1) hW1b_sub hm2
        intro k pt hpt
        exact (hS2.1 d _ _ (hS1.2.2.2.1 d _ (h4b2b_opMod_add hm1' hm2')) (h4b2b_opMod_add (hS1.2.2.2.1 d m1 hm1') (hS1.2.2.2.1 d m2 hm2'))
          (hS1.2.1 d m1 m2 hm1' hm2') k pt hpt).trans (hS2.2.1 d _ _ (hS1.2.2.2.1 d m1 hm1') (hS1.2.2.2.1 d m2 hm2') k pt hpt)
      · have hv' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1) hW1b_sub hv
        intro k pt hpt
        exact (hS2.1 d _ _ (hS1.2.2.2.1 d _ (h4b2b_opMod_smul hv')) (h4b2b_opMod_smul (hS1.2.2.2.1 d v hv')) (hS1.2.2.1 d c v hv') k pt hpt).trans
          (hS2.2.2.1 d c _ (hS1.2.2.2.1 d v hv') k pt hpt)
      · exact hS2.2.2.2.1 d _ (hS1.2.2.2.1 d v (h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1) hW1b_sub hv))
      · have hv' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1) hW1b_sub hv
        have hPB1 : f1ZIsAnalytic m (h3Tube B1 ρ1 ρ1) P :=
          hA.2.2.2.2.2.2.2.2.2.2.1 m (h3Tube V rZ rTh) (h3Tube B1 ρ1 ρ1) P (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
            (fun _ h => ⟨h.1, hB1 h.2.1, h.2.2.1.trans_le (hρ1Z.trans (min_le_left _ _)), h.2.2.2.1.trans_le (hρ1Th.trans (min_le_left _ _)), h.2.2.2.2.trans_le (hρ1Th.trans (min_le_left _ _))⟩) hP
        have hLaws1 := hA.2.2.1 (h3Tube B1 ρ1 ρ1) W1b (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
          (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1)
          (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hρ1_p], by simp [hρ1_p], by simp [hρ1_p]⟩)
        have hLaws2 := hA.2.2.1 (h3Tube B2 ρ2 ρ2) W2b (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2)
          (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2)
          (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hρ2_p], by simp [hρ2_p], by simp [hρ2_p]⟩)
        have hLaws1' := hA.2.2.1 (h3Tube B1' ρ1' ρ1') W1' (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1' ρ1') (h4b2b_isConic_h3Tube B1' ρ1' ρ1')
          (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1')
          (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hρ1'_p], by simp [hρ1'_p], by simp [hρ1'_p]⟩)
        have hψP_a : f1ZIsAnalytic m (h3Tube B2 ρ2 ρ2) (ψ P) :=
          ((hψ_sh (h3Tube B1 ρ1 ρ1) (h3Tube B2 ρ2 ρ2)
            (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
            (fun _ h => ⟨h.1, hVs'_sub_src (hV1s (hVV1 (hB1 h.2.1))), h.2.2.1.trans_le (hρ1Z.trans ((min_le_right _ _).trans hrZr_le)),
              h.2.2.2.1.trans_le (hρ1Th.trans ((min_le_right _ _).trans hrThr_le)), h.2.2.2.2.trans_le (hρ1Th.trans ((min_le_right _ _).trans hrThr_le))⟩)
            (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2)
            (fun _ h => hTube_t'_sub ⟨h.1, hV2t (hB2 h.2.1), h.2.2.1.trans_le hρ2Z, h.2.2.2.1.trans_le hρ2Th, h.2.2.2.2.trans_le hρ2Th⟩)
            hMΦ21).2.2.2.2.1 m P hPB1).1
        have hPB1' : f1ZIsAnalytic m (h3Tube B1' ρ1' ρ1') P :=
          hA.2.2.2.2.2.2.2.2.2.2.1 m (h3Tube B1 ρ1 ρ1) (h3Tube B1' ρ1' ρ1') P (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1' ρ1') (h4b2b_isConic_h3Tube B1' ρ1' ρ1')
            (fun _ h => ⟨h.1, Metric.ball_subset_ball hρ1'_le h.2.1, h.2.2.1.trans_le hρ1'_le, h.2.2.2.1.trans_le hρ1'_le, h.2.2.2.2.trans_le hρ1'_le⟩) hPB1
        have hψIP_a := hA.2.2.2.2.2.2.2.2.2.2.2.1 m _ _ _ hPB1'
          (fun deg w hw => (hCanc m P hPB1 deg w ⟨hw.1, Metric.ball_subset_ball hρ1'_le hw.2.1, hw.2.2.1.trans_le hρ1'_le, hw.2.2.2.1.trans_le hρ1'_le, hw.2.2.2.2.trans_le hρ1'_le⟩).symm)
        intro k pt hpt
        have h1 := hS2.1 (m + d) _ _ (hS1.2.2.2.1 (m + d) _ (hLaws1.2.1 m d P v hPB1 hv'))
          (hLaws2.2.1 m d (ψ P) (τ v) hψP_a (hS1.2.2.2.1 d v hv')) (hS1.2.2.2.2 m d P v hPB1 hv') k pt hpt
        have h2 := hS2.2.2.2.2 m d (ψ P) (τ v) hψP_a (hS1.2.2.2.1 d v hv') k pt hpt
        have h3 := hLaws1'.1 m d _ P _ _ hψIP_a hPB1' (hS2.2.2.2.1 d _ (hS1.2.2.2.1 d v hv')) (hS2.2.2.2.1 d _ (hS1.2.2.2.1 d v hv'))
          (fun deg w hw => hCanc m P hPB1 deg w ⟨hw.1, Metric.ball_subset_ball hρ1'_le hw.2.1, hw.2.2.1.trans_le hρ1'_le, hw.2.2.2.1.trans_le hρ1'_le, hw.2.2.2.2.trans_le hρ1'_le⟩)
          (fun _ _ _ => rfl) k pt hpt
        exact h1.trans (h2.trans h3)
    refine ⟨fun d m1 m2 hm1 hm2 heq k pt hpt => by
        obtain ⟨B1', _, hmem, _, h1, _, _, _, _⟩ := hLocal_semi _ hpt.1
        exact h1 d m1 m2 hm1 hm2 heq k pt ⟨hmem, hpt.2⟩,
      fun d m1 m2 hm1 hm2 k pt hpt => by
        obtain ⟨B1', _, hmem, _, _, h2, _, _, _⟩ := hLocal_semi _ hpt.1
        exact h2 d m1 m2 hm1 hm2 k pt ⟨hmem, hpt.2⟩,
      fun d c v hv k pt hpt => by
        obtain ⟨B1', _, hmem, _, _, _, h3, _, _⟩ := hLocal_semi _ hpt.1
        exact h3 d c v hv k pt ⟨hmem, hpt.2⟩,
      fun d v hv => h4b2b_opModIsAnalytic_of_local (h4b2b_isOpen_opModDom hOV) (h4b2b_isConic_opModDom V) fun pt hpt => by
        obtain ⟨B1', hOB1', hmem, hsub, _, _, _, h4, _⟩ := hLocal_semi _ hpt.1
        exact ⟨{z | (![z.1.1, z.1.2] : H3ModQ) ∈ B1' ∧ z.2 ≠ 0}, h4b2b_isOpen_opModDom hOB1', ⟨hmem, hpt.2⟩,
          fun _ h => ⟨hsub h.1, h.2⟩, h4 d v hv⟩,
      fun m d P v hP hv k pt hpt => by
        obtain ⟨B1', _, hmem, _, _, _, _, _, h5⟩ := hLocal_semi _ hpt.1
        exact h5 m d P v hP hv k pt ⟨hmem, hpt.2⟩⟩
  · obtain ⟨ρ1, ρ2, ρ1', hρ1'_p, hρ1'_le, hρ2_p, hB1, hB2, hρ1Z, hρ1Th, hρ2Z, hρ2Th, hMχ21, _, hMΦ21, hMΦI12, _⟩ :=
      hLoc_1 V1 rZ_s rTh_s hOV1 Set.Subset.rfl hrZs hrThs ![pt.1.1, pt.1.2] hpt.1
    set B1 := Metric.ball (![pt.1.1, pt.1.2] : H3ModQ) ρ1
    set B2 := Metric.ball (χInv ![pt.1.1, pt.1.2]) ρ2
    set B1' := Metric.ball (![pt.1.1, pt.1.2] : H3ModQ) ρ1'
    have hρ1_p : 0 < ρ1 := lt_of_lt_of_le hρ1'_p hρ1'_le
    have hS1 := h4b2b_step5_fwd hA hVs'_sub_src hVt'_sub hrZ'_le hrTh'_le Metric.isOpen_ball (hB1.trans hV1s)
      Metric.isOpen_ball (hB2.trans hV2t) hρ1_p (hρ1Z.trans (min_le_left _ _)) hρ1_p (hρ1Th.trans (min_le_left _ _))
      hρ2_p hρ2Z hρ2_p hρ2Th hΦ_cont hΦ_homog hΦ_L0 hlam_ne hψ_sh hMχ21 hMΦ21 ⟨hu_spec.1, hu_spec.2.2.1, hu_spec.2.2.2⟩
    let W2b : Set ((ℂ × ℂ) × ℂ) := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ B2 ∧ z.2 ≠ 0}
    let W1' : Set ((ℂ × ℂ) × ℂ) := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ B1' ∧ z.2 ≠ 0}
    have hτGen_a : opModIsAnalytic 0 W2b (τ opModGen0) :=
      hS1.1.2.2.2.1 0 opModGen0 (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1))
    have hPu_a : f1ZIsAnalytic 0 (h3Tube B2 ρ2 ρ2) (fun d y p => (τ opModGen0) d (y 1, y 2) (p 0)) :=
      h4b2b_opMod_to_sym_analytic Metric.isOpen_ball hρ2_p hρ2_p hτGen_a
    have hψIPu := (hψInv_sh (h3Tube B2 ρ2 ρ2) (h3Tube B1' ρ1' ρ1')
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2)
      (fun _ h => hTube_t'_sub ⟨h.1, hV2t (hB2 h.2.1), h.2.2.1.trans_le hρ2Z, h.2.2.2.1.trans_le hρ2Th, h.2.2.2.2.trans_le hρ2Th⟩)
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1' ρ1') (h4b2b_isConic_h3Tube B1' ρ1' ρ1')
      (fun _ h => hUr_sub_Us ⟨h.1, hVs'_sub_r (hV1s (hB1 (Metric.ball_subset_ball hρ1'_le h.2.1))),
        h.2.2.1.trans_le (hρ1'_le.trans (hρ1Z.trans (min_le_right _ _))),
        h.2.2.2.1.trans_le (hρ1'_le.trans (hρ1Th.trans (min_le_right _ _))),
        h.2.2.2.2.trans_le (hρ1'_le.trans (hρ1Th.trans (min_le_right _ _)))⟩)
      hMΦI12).2.2.2.2.1 0 _ hPu_a
    have hLaws1' := hA.2.2.1 (h3Tube B1' ρ1' ρ1') W1' (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1' ρ1') (h4b2b_isConic_h3Tube B1' ρ1' ρ1')
      (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1')
      (fun z hz => ⟨hz.2, by simpa [h3BaseQ] using hz.1, by simp [hρ1'_p], by simp [hρ1'_p], by simp [hρ1'_p]⟩)
    have hpt1' : pt ∈ W1' := ⟨Metric.mem_ball_self hρ1'_p, hpt.2⟩
    have huI_1' := h4b2b_opMod_restr (W := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ V_s' ∧ z.2 ≠ 0})
      (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1')
      (fun z hz => ⟨hV1s (hB1 (Metric.ball_subset_ball hρ1'_le hz.1)), hz.2⟩) huInv_spec.1
    rw [hLaws1'.2.2.2.2.2.2.2.2 _ uInv hψIPu.1 huI_1' pt hpt1',
      hψIPu.2 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ⟨hpt.2, by
        rw [show h3BaseQ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl]
        exact Metric.mem_ball_self hρ1'_p, by simp [hρ1'_p], by simp [hρ1'_p], by simp [hρ1'_p]⟩]
    dsimp only
    rw [show (![0, pt.1.1, pt.1.2] : F1Coord) = ![0, (![pt.1.1, pt.1.2] : H3ModQ) 0, (![pt.1.1, pt.1.2] : H3ModQ) 1] from
        funext fun i => by fin_cases i <;> rfl,
      hΦInv_L0 _ (hVs'_sub_r (hV1s hpt.1)) pt.2 hpt.2,
      huInv_spec.2.1 pt ⟨hV1s hpt.1, hpt.2⟩]
    have hpt2 : ((χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1), (lam (χInv ![pt.1.1, pt.1.2]))⁻¹ * pt.2) ∈ W2b :=
      ⟨by show (![χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1] : H3ModQ) ∈ B2
          rw [show (![χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1] : H3ModQ) = χInv ![pt.1.1, pt.1.2] from
            funext fun i => by fin_cases i <;> rfl]
          exact Metric.mem_ball_self hρ2_p,
       mul_ne_zero (inv_ne_zero (hlam_ne _ (hVt'_sub (hV2t (hMχI hpt.1))))) hpt.2⟩
    have hS1_eq : (τ opModGen0) 0 (χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1)
        ((lam (χInv ![pt.1.1, pt.1.2]))⁻¹ * pt.2) =
        u 0 (χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1)
        ((lam (χInv ![pt.1.1, pt.1.2]))⁻¹ * pt.2) := hS1.2 0 _ hpt2
    change (τ opModGen0) 0 (χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1)
        ((lam (χInv ![pt.1.1, pt.1.2]))⁻¹ * pt.2) * (J (χInv ![pt.1.1, pt.1.2]))⁻¹ = 1
    rw [hS1_eq]
    change opModPrincipal 0 u _ _ * _ = 1
    rw [hu_spec.2.1 _ ⟨hV2t (hB2 hpt2.1), hpt2.2⟩]
    simp only [show (![χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1] : H3ModQ) = χInv ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl]
    exact mul_inv_cancel₀ (hJ_ne _ (hVt'_sub (hV2t (hMχI hpt.1))))
/-- Step 6b (pointwise in `μ`): right inverse `τ (τInv w) = w` on `W2` via `hA.2.2.2.1.2`. -/
private lemma h4b2b_step6b_right_inv
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V_src V_tgt V_s' V_t' V1 V2 : Set H3ModQ} {q_c : H3ModQ}
    {rZ_s rTh_s rZ_t rTh_t ρ_r rZ_r rTh_r rZ' rTh' : ℝ}
    {Φ ΦInv : F1PhasePt → F1PhasePt} {χ χInv : H3ModQ → H3ModQ} {lam J : H3ModQ → ℂ}
    {ψ ψInv : F1ZSym → F1ZSym} {u uInv : OpModSec}
    (hOVs : IsOpen V_src) (hOVt : IsOpen V_tgt)
    (hrZr_p : 0 < rZ_r) (hrThr_p : 0 < rTh_r) (hrZr_le : rZ_r ≤ rZ_s) (hrThr_le : rTh_r ≤ rTh_s)
    (hBr_sub_Vs : Metric.ball q_c ρ_r ⊆ V_src)
    (hVs'_sub_r : V_s' ⊆ Metric.ball q_c ρ_r) (hVt'_sub : V_t' ⊆ V_tgt)
    (hrZ'_p : 0 < rZ') (hrTh'_p : 0 < rTh') (hrZ'_le : rZ' ≤ rZ_t) (hrTh'_le : rTh' ≤ rTh_t)
    (hOV1 : IsOpen V1) (hV1s : V1 ⊆ V_s') (hOV2 : IsOpen V2) (hV2t : V2 ⊆ V_t')
    (hΦ_cont : ContinuousOn Φ (h3Tube V_tgt rZ_t rTh_t))
    (hΦInv_cont : ContinuousOn ΦInv (h3Tube V_src rZ_s rTh_s))
    (hχ_cont : ContinuousOn χ V_tgt) (hχInv_cont : ContinuousOn χInv V_src)
    (hlam_ne : ∀ q ∈ V_tgt, lam q ≠ 0) (hJ_ne : ∀ q ∈ V_tgt, J q ≠ 0)
    (hχ_left : ∀ q ∈ V_tgt, χInv (χ q) = q)
    (hΦ_left : ∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ΦInv (Φ pt) = pt)
    (hΦ_homog : ∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hΦ_L0 : ∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 → Φ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0]))
    (hΦInv_homog : ∀ z ∈ h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
      ΦInv (z.1, c • z.2) = ((ΦInv z).1, c • (ΦInv z).2))
    (hΦInv_L0 : ∀ q ∈ Metric.ball q_c ρ_r, ∀ t : ℂ, t ≠ 0 →
      ΦInv (![0, q 0, q 1], ![t, 0, 0]) = (![0, χInv q 0, χInv q 1], ![(lam (χInv q))⁻¹ * t, 0, 0]))
    (hψ_sh : f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) ψ Φ)
    (hψInv_sh : f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ψInv ΦInv)
    (hψ_inv_right : ∀ U1 U2, IsOpen U1 → f1IsConic U1 → U1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen U2 → f1IsConic U2 → U2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      Set.MapsTo Φ U2 U1 → Set.MapsTo ΦInv U1 U2 →
      ∀ m Q, f1ZIsAnalytic m U2 Q → f1ZEqOn U2 (ψ (ψInv Q)) Q)
    (hMχ : Set.MapsTo χ V2 V1)
    (hu_spec :
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t' ∧ pt.2 ≠ 0}
      opModIsAnalytic 0 W_t u ∧
      (∀ pt ∈ W_t, opModPrincipal 0 u pt.1 pt.2 = J ![pt.1.1, pt.1.2]) ∧
      opModEqOn W_t (h4GermStdModAct (ψ g1OpP0) u) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_t (h4GermStdModAct (ψ (g1OpDq i)) u) (fun _ _ _ => 0)))
    (huInv_spec :
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s' ∧ pt.2 ≠ 0}
      opModIsAnalytic 0 W_s uInv ∧
      (∀ pt ∈ W_s, opModPrincipal 0 uInv pt.1 pt.2 = (J (χInv ![pt.1.1, pt.1.2]))⁻¹) ∧
      opModEqOn W_s (h4GermStdModAct (ψInv g1OpP0) uInv) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_s (h4GermStdModAct (ψInv (g1OpDq i)) uInv) (fun _ _ _ => 0))) :
    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
    let τ : OpModSec → OpModSec := fun v => h4GermStdModAct (ψ (fun d y p => v d (y 1, y 2) (p 0))) u
    let τInv : OpModSec → OpModSec := fun w => h4GermStdModAct (ψInv (fun d y p => w d (y 1, y 2) (p 0))) uInv
    ∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ (τInv w)) w := by
  intro W2 τ τInv
  have hVs'_sub_src : V_s' ⊆ V_src := hVs'_sub_r.trans hBr_sub_Vs
  have hUr_sub_Us : h3Tube (Metric.ball q_c ρ_r) rZ_r rTh_r ⊆ h3Tube V_src rZ_s rTh_s := fun _ h =>
    ⟨h.1, hBr_sub_Vs h.2.1, h.2.2.1.trans_le hrZr_le, h.2.2.2.1.trans_le hrThr_le, h.2.2.2.2.trans_le hrThr_le⟩
  have hTube_t'_sub : h3Tube V_t' rZ' rTh' ⊆ h3Tube V_tgt rZ_t rTh_t := fun _ h =>
    ⟨h.1, hVt'_sub h.2.1, h.2.2.1.trans_le hrZ'_le, h.2.2.2.1.trans_le hrTh'_le, h.2.2.2.2.trans_le hrTh'_le⟩
  have hOU_src : IsOpen (h3Tube V_src rZ_s rTh_s) := h4b2b_isOpen_h3Tube hOVs rZ_s rTh_s
  have hOU_tgt : IsOpen (h3Tube V_tgt rZ_t rTh_t) := h4b2b_isOpen_h3Tube hOVt rZ_t rTh_t
  have hOW2 := h4b2b_isOpen_opModDom hOV2
  have hCW2 := h4b2b_isConic_opModDom V2
  have hLoc_2 : ∀ (V : Set H3ModQ) (rZ rTh : ℝ), IsOpen V → V ⊆ V2 → 0 < rZ → 0 < rTh →
      ∀ q_b ∈ V, ∃ (ρ2 ρ1 ρ2' : ℝ), 0 < ρ2' ∧ ρ2' ≤ ρ2 ∧ 0 < ρ1 ∧
        let B2 := Metric.ball q_b ρ2
        let B1 := Metric.ball (χ q_b) ρ1
        let B2' := Metric.ball q_b ρ2'
        B2 ⊆ V ∧ B1 ⊆ V1 ∧ ρ2 ≤ min rZ rZ' ∧ ρ2 ≤ min rTh rTh' ∧ ρ1 ≤ rZ_r ∧ ρ1 ≤ rTh_r ∧
        Set.MapsTo χInv B1 B2 ∧ Set.MapsTo χ B2' B1 ∧
        Set.MapsTo ΦInv (h3Tube B1 ρ1 ρ1) (h3Tube B2 ρ2 ρ2) ∧
        Set.MapsTo Φ (h3Tube B2' ρ2' ρ2') (h3Tube B1 ρ1 ρ1) ∧
        (∀ m Q, f1ZIsAnalytic m (h3Tube B2 ρ2 ρ2) Q → f1ZEqOn (h3Tube B2 ρ2 ρ2) (ψ (ψInv Q)) Q) := by
    intro V rZ rTh hOV hVV2 hrZ hrTh q_b hqb
    have hqb2 : q_b ∈ V2 := hVV2 hqb
    have hqa : χ q_b ∈ V1 := hMχ hqb2
    have hqb_pt_mem : ((![0, q_b 0, q_b 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V_tgt rZ_t rTh_t :=
      hTube_t'_sub ⟨one_ne_zero, by simpa [h3BaseQ, show (![q_b 0, q_b 1] : H3ModQ) = q_b from funext fun i => by fin_cases i <;> rfl] using hV2t hqb2,
        by simp [hrZ'_p], by simp [hrTh'_p], by simp [hrTh'_p]⟩
    have hΦ_qb : Φ (![0, q_b 0, q_b 1], ![1, 0, 0]) ∈ h3Tube V1 rZ_r rTh_r := by
      rw [hΦ_L0 q_b (hVt'_sub (hV2t hqb2)) 1 one_ne_zero]
      refine ⟨mul_ne_zero (hlam_ne q_b (hVt'_sub (hV2t hqb2))) one_ne_zero,
        by simpa [h3BaseQ, show (![χ q_b 0, χ q_b 1] : H3ModQ) = χ q_b from funext fun i => by fin_cases i <;> rfl] using hqa,
        by simp [hrZr_p], by simp [hrThr_p], by simp [hrThr_p]⟩
    obtain ⟨_, ρ2, _, h0_w1, _, hρ2_p, hρ2_Z, hρ2_Th, hB2_sub, hΦ_2⟩ := h4b2b_conic_tube_shrink (E := ℂ) (Ω := Set.univ) (μ0 := 0)
      (F := fun p : ℂ × F1PhasePt => Φ p.2)
      isOpen_univ hOV trivial hqb (lt_min hrZ hrZ'_p) (lt_min hrTh hrTh'_p)
      (h4b2b_isOpen_h3Tube hOV1 rZ_r rTh_r) (h4b2b_isConic_h3Tube V1 rZ_r rTh_r)
      ((hΦ_cont.continuousAt (hOU_tgt.mem_nhds hqb_pt_mem)).comp (f := Prod.snd) continuousAt_snd)
      (fun _ _ pt hpt c hc => hΦ_homog pt
        (hTube_t'_sub ⟨hpt.1, hV2t (hVV2 hpt.2.1), hpt.2.2.1.trans_le (min_le_right _ _),
          hpt.2.2.2.1.trans_le (min_le_right _ _), hpt.2.2.2.2.trans_le (min_le_right _ _)⟩) c hc)
      hΦ_qb
    set B2 : Set H3ModQ := Metric.ball q_b ρ2
    set U2 : Set F1PhasePt := h3Tube B2 ρ2 ρ2
    have hU2_sub_t : U2 ⊆ h3Tube V_tgt rZ_t rTh_t := fun _ h =>
      hTube_t'_sub ⟨h.1, hV2t (hVV2 (hB2_sub h.2.1)), h.2.2.1.trans_le (hρ2_Z.trans (min_le_right _ _)),
        h.2.2.2.1.trans_le (hρ2_Th.trans (min_le_right _ _)), h.2.2.2.2.trans_le (hρ2_Th.trans (min_le_right _ _))⟩
    have hΦ_U2 : Set.MapsTo Φ U2 (h3Tube V1 rZ_r rTh_r) := hΦ_2 0 h0_w1
    set V1_m : Set F1PhasePt := h3Tube V1 rZ_r rTh_r ∩ ΦInv ⁻¹' U2
    have hΦI_cont1 : ContinuousOn ΦInv (h3Tube V1 rZ_r rTh_r) :=
      hΦInv_cont.mono (fun z hz => hUr_sub_Us ⟨hz.1, hVs'_sub_r (hV1s hz.2.1), hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩)
    have hOV1m : IsOpen V1_m := hΦI_cont1.isOpen_inter_preimage (h4b2b_isOpen_h3Tube hOV1 rZ_r rTh_r) (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2)
    have hCV1m : f1IsConic V1_m := fun z hz c hc =>
      ⟨h4b2b_isConic_h3Tube V1 rZ_r rTh_r z hz.1 c hc, by
        change ΦInv (z.1, c • z.2) ∈ U2
        rw [hΦInv_homog z ⟨hz.1.1, hVs'_sub_r (hV1s hz.1.2.1), hz.1.2.2.1, hz.1.2.2.2.1, hz.1.2.2.2.2⟩ c hc]
        exact h4b2b_isConic_h3Tube B2 ρ2 ρ2 _ hz.2 c hc⟩
    have hCancel := hψ_inv_right V1_m U2 hOV1m hCV1m
      (Set.inter_subset_left.trans fun _ h => hUr_sub_Us ⟨h.1, hVs'_sub_r (hV1s h.2.1), h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2) hU2_sub_t
      (fun z hz => ⟨hΦ_U2 hz, by change ΦInv (Φ z) ∈ U2; rw [hΦ_left z (hU2_sub_t hz)]; exact hz⟩)
      (fun _ h => h.2)
    have hqa_pt_mem : ((![0, χ q_b 0, χ q_b 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V_src rZ_s rTh_s :=
      hUr_sub_Us ⟨one_ne_zero, by simpa [h3BaseQ, show (![χ q_b 0, χ q_b 1] : H3ModQ) = χ q_b from funext fun i => by fin_cases i <;> rfl] using hVs'_sub_r (hV1s hqa),
        by simp [hrZr_p], by simp [hrThr_p], by simp [hrThr_p]⟩
    have hΦI_qa : ΦInv (![0, χ q_b 0, χ q_b 1], ![1, 0, 0]) ∈ U2 := by
      rw [hΦInv_L0 _ (hVs'_sub_r (hV1s hqa)) 1 one_ne_zero, hχ_left q_b (hVt'_sub (hV2t hqb2))]
      refine ⟨mul_ne_zero (inv_ne_zero (hlam_ne q_b (hVt'_sub (hV2t hqb2)))) one_ne_zero, ?_,
        by simp [hρ2_p], by simp [hρ2_p], by simp [hρ2_p]⟩
      rw [show h3BaseQ (![0, q_b 0, q_b 1], ![(lam q_b)⁻¹ * 1, 0, 0]) = q_b from funext fun i => by fin_cases i <;> rfl]
      exact Metric.mem_ball_self hρ2_p
    obtain ⟨_, ρ1a, _, h0_w2, _, hρ1a_p, hρ1a_Z, hρ1a_Th, hB1a_sub, hΦI_1⟩ := h4b2b_conic_tube_shrink (E := ℂ) (Ω := Set.univ) (μ0 := 0)
      (F := fun p : ℂ × F1PhasePt => ΦInv p.2)
      isOpen_univ hOV1 trivial hqa hrZr_p hrThr_p
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2)
      ((hΦInv_cont.continuousAt (hOU_src.mem_nhds hqa_pt_mem)).comp (f := Prod.snd) continuousAt_snd)
      (fun _ _ pt hpt c hc => hΦInv_homog pt ⟨hpt.1, hVs'_sub_r (hV1s hpt.2.1), hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩ c hc)
      hΦI_qa
    obtain ⟨ρ1b, hρ1b_p, hχI_1⟩ := Metric.mem_nhds_iff.mp
      ((hχInv_cont.continuousAt (hOVs.mem_nhds (hVs'_sub_src (hV1s hqa)))).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by rw [hχ_left q_b (hVt'_sub (hV2t hqb2))]; exact Metric.mem_ball_self hρ2_p : χInv (χ q_b) ∈ B2)))
    let ρ1 : ℝ := min ρ1a ρ1b
    have hρ1_p : 0 < ρ1 := lt_min hρ1a_p hρ1b_p
    set B1 : Set H3ModQ := Metric.ball (χ q_b) ρ1
    have hΦ_qb2 : Φ (![0, q_b 0, q_b 1], ![1, 0, 0]) ∈ h3Tube B1 ρ1 ρ1 := by
      rw [hΦ_L0 q_b (hVt'_sub (hV2t hqb2)) 1 one_ne_zero]
      refine ⟨mul_ne_zero (hlam_ne q_b (hVt'_sub (hV2t hqb2))) one_ne_zero, ?_,
        by simp [hρ1_p], by simp [hρ1_p], by simp [hρ1_p]⟩
      rw [show h3BaseQ (![0, χ q_b 0, χ q_b 1], ![lam q_b * 1, 0, 0]) = χ q_b from funext fun i => by fin_cases i <;> rfl]
      exact Metric.mem_ball_self hρ1_p
    obtain ⟨_, ρ2'a, _, h0_w3, _, hρ2'a_p, hρ2'a_Z, _, _, hΦ_2'⟩ := h4b2b_conic_tube_shrink (E := ℂ) (Ω := Set.univ) (μ0 := 0)
      (F := fun p : ℂ × F1PhasePt => Φ p.2)
      isOpen_univ Metric.isOpen_ball trivial (Metric.mem_ball_self hρ2_p) hρ2_p hρ2_p
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
      ((hΦ_cont.continuousAt (hOU_tgt.mem_nhds hqb_pt_mem)).comp (f := Prod.snd) continuousAt_snd)
      (fun _ _ pt hpt c hc => hΦ_homog pt (hU2_sub_t hpt) c hc)
      hΦ_qb2
    obtain ⟨ρ2'b, hρ2'b_p, hχ_2'⟩ := Metric.mem_nhds_iff.mp
      ((hχ_cont.continuousAt (hOVt.mem_nhds (hVt'_sub (hV2t hqb2)))).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ1_p : χ q_b ∈ B1)))
    let ρ2' : ℝ := min ρ2'a ρ2'b
    have hρ2'_p : 0 < ρ2' := lt_min hρ2'a_p hρ2'b_p
    refine ⟨ρ2, ρ1, ρ2', hρ2'_p, (min_le_left _ _).trans hρ2'a_Z, hρ1_p, hB2_sub,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hB1a_sub, hρ2_Z, hρ2_Th,
      (min_le_left _ _).trans hρ1a_Z, (min_le_left _ _).trans hρ1a_Th,
      fun q hq => hχI_1 (Metric.ball_subset_ball (min_le_right _ _) hq),
      fun q hq => hχ_2' (Metric.ball_subset_ball (min_le_right _ _) hq),
      fun pt hpt => hΦI_1 0 h0_w2 ⟨hpt.1, Metric.ball_subset_ball (min_le_left _ _) hpt.2.1,
        hpt.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.2.trans_le (min_le_left _ _)⟩,
      fun pt hpt => hΦ_2' 0 h0_w3 ⟨hpt.1, Metric.ball_subset_ball (min_le_left _ _) hpt.2.1,
        hpt.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.1.trans_le (min_le_left _ _), hpt.2.2.2.2.trans_le (min_le_left _ _)⟩,
      hCancel⟩
  refine hA.2.2.2.1.2 W2 (fun w => τ (τInv w)) hOW2 hCW2 (fun V rZ rTh hOV hrZ hrTh hW0_sub => ?_) (fun pt hpt => ?_)
  · let W0 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
    have hVV2 : V ⊆ V2 := fun q hq => by
      have h := hW0_sub (⟨by simpa [show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, one_ne_zero⟩ : ((q 0, q 1), (1 : ℂ)) ∈ W0)
      simpa [show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using h.1
    have hLocal_semi : ∀ q_b ∈ V, ∃ (B2' : Set H3ModQ), IsOpen B2' ∧ q_b ∈ B2' ∧ B2' ⊆ V ∧
        let W2' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B2' ∧ pt.2 ≠ 0}
        (∀ d m1 m2, opModIsAnalytic d W0 m1 → opModIsAnalytic d W0 m2 → opModEqOn W0 m1 m2 → opModEqOn W2' (τ (τInv m1)) (τ (τInv m2))) ∧
        (∀ d m1 m2, opModIsAnalytic d W0 m1 → opModIsAnalytic d W0 m2 → opModEqOn W2' (τ (τInv (opModAdd m1 m2))) (opModAdd (τ (τInv m1)) (τ (τInv m2)))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W0 v → opModEqOn W2' (τ (τInv (opModSmul c v))) (opModSmul c (τ (τInv v)))) ∧
        (∀ d v, opModIsAnalytic d W0 v → opModIsAnalytic d W2' (τ (τInv v))) ∧
        (∀ m d P v, f1ZIsAnalytic m (h3Tube V rZ rTh) P → opModIsAnalytic d W0 v →
          opModEqOn W2' (τ (τInv (h4GermStdModAct P v))) (h4GermStdModAct P (τ (τInv v)))) := by
      intro q_b hqb
      obtain ⟨ρ2, ρ1, ρ2', hρ2'_p, hρ2'_le, hρ1_p, hB2, hB1, hρ2Z, hρ2Th, hρ1Z, hρ1Th, hMχI12, hMχ21, hMΦI12, hMΦ21, hCanc⟩ :=
        hLoc_2 V rZ rTh hOV hVV2 hrZ hrTh q_b hqb
      let B2 := Metric.ball q_b ρ2
      let B1 := Metric.ball (χ q_b) ρ1
      let B2' := Metric.ball q_b ρ2'
      let W2b : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B2 ∧ pt.2 ≠ 0}
      let W1b : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B1 ∧ pt.2 ≠ 0}
      let W2' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B2' ∧ pt.2 ≠ 0}
      have hρ2_p : 0 < ρ2 := lt_of_lt_of_le hρ2'_p hρ2'_le
      have hS1 := (h4b2b_step5_bwd hA hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hVs'_sub_r hVt'_sub hrZ'_le hrTh'_le
        Metric.isOpen_ball (hB1.trans hV1s) Metric.isOpen_ball (hB2.trans (hVV2.trans hV2t))
        hρ1_p hρ1_p hρ2_p (hρ2Z.trans (min_le_right _ _)) hρ2_p (hρ2Th.trans (min_le_right _ _))
        hΦInv_cont hΦInv_homog hΦInv_L0 hlam_ne hψInv_sh hMχI12 hMΦI12 ⟨huInv_spec.1, huInv_spec.2.2.1, huInv_spec.2.2.2⟩).1
      have hS2 := (h4b2b_step5_fwd hA hVs'_sub_src hVt'_sub hrZ'_le hrTh'_le Metric.isOpen_ball (hB1.trans hV1s)
        Metric.isOpen_ball ((Metric.ball_subset_ball hρ2'_le).trans (hB2.trans (hVV2.trans hV2t)))
        hρ1_p (hρ1Z.trans hrZr_le) hρ1_p (hρ1Th.trans hrThr_le)
        hρ2'_p (hρ2'_le.trans (hρ2Z.trans (min_le_right _ _))) hρ2'_p (hρ2'_le.trans (hρ2Th.trans (min_le_right _ _)))
        hΦ_cont hΦ_homog hΦ_L0 hlam_ne hψ_sh hMχ21 hMΦ21 ⟨hu_spec.1, hu_spec.2.2.1, hu_spec.2.2.2⟩).1
      have hW2b_sub : W2b ⊆ W0 := fun _ h => ⟨hB2 h.1, h.2⟩
      refine ⟨B2', Metric.isOpen_ball, Metric.mem_ball_self hρ2'_p, (Metric.ball_subset_ball hρ2'_le).trans hB2,
        fun d m1 m2 hm1 hm2 heq => ?_, fun d m1 m2 hm1 hm2 => ?_, fun d c v hv => ?_, fun d v hv => ?_, fun m d P v hP hv => ?_⟩
      · have hm1' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2) hW2b_sub hm1
        have hm2' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2) hW2b_sub hm2
        exact hS2.1 d _ _ (hS1.2.2.2.1 d m1 hm1') (hS1.2.2.2.1 d m2 hm2') (hS1.1 d m1 m2 hm1' hm2' fun k pt hpt => heq k pt (hW2b_sub hpt))
      · have hm1' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2) hW2b_sub hm1
        have hm2' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2) hW2b_sub hm2
        intro k pt hpt
        exact (hS2.1 d _ _ (hS1.2.2.2.1 d _ (h4b2b_opMod_add hm1' hm2')) (h4b2b_opMod_add (hS1.2.2.2.1 d m1 hm1') (hS1.2.2.2.1 d m2 hm2'))
          (hS1.2.1 d m1 m2 hm1' hm2') k pt hpt).trans (hS2.2.1 d _ _ (hS1.2.2.2.1 d m1 hm1') (hS1.2.2.2.1 d m2 hm2') k pt hpt)
      · have hv' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2) hW2b_sub hv
        intro k pt hpt
        exact (hS2.1 d _ _ (hS1.2.2.2.1 d _ (h4b2b_opMod_smul hv')) (h4b2b_opMod_smul (hS1.2.2.2.1 d v hv')) (hS1.2.2.1 d c v hv') k pt hpt).trans
          (hS2.2.2.1 d c _ (hS1.2.2.2.1 d v hv') k pt hpt)
      · exact hS2.2.2.2.1 d _ (hS1.2.2.2.1 d v (h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2) hW2b_sub hv))
      · have hv' := h4b2b_opMod_restr (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2) hW2b_sub hv
        have hPB2 : f1ZIsAnalytic m (h3Tube B2 ρ2 ρ2) P :=
          hA.2.2.2.2.2.2.2.2.2.2.1 m (h3Tube V rZ rTh) (h3Tube B2 ρ2 ρ2) P (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2)
            (fun _ h => ⟨h.1, hB2 h.2.1, h.2.2.1.trans_le (hρ2Z.trans (min_le_left _ _)), h.2.2.2.1.trans_le (hρ2Th.trans (min_le_left _ _)), h.2.2.2.2.trans_le (hρ2Th.trans (min_le_left _ _))⟩) hP
        have hLaws2 := hA.2.2.1 (h3Tube B2 ρ2 ρ2) W2b (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2)
          (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2)
          (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hρ2_p], by simp [hρ2_p], by simp [hρ2_p]⟩)
        have hLaws1 := hA.2.2.1 (h3Tube B1 ρ1 ρ1) W1b (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
          (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B1)
          (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hρ1_p], by simp [hρ1_p], by simp [hρ1_p]⟩)
        have hLaws2' := hA.2.2.1 (h3Tube B2' ρ2' ρ2') W2' (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2' ρ2') (h4b2b_isConic_h3Tube B2' ρ2' ρ2')
          (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2')
          (fun pt hpt => ⟨hpt.2, by simpa [h3BaseQ] using hpt.1, by simp [hρ2'_p], by simp [hρ2'_p], by simp [hρ2'_p]⟩)
        have hψIP_a : f1ZIsAnalytic m (h3Tube B1 ρ1 ρ1) (ψInv P) :=
          ((hψInv_sh (h3Tube B2 ρ2 ρ2) (h3Tube B1 ρ1 ρ1)
            (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2 ρ2) (h4b2b_isConic_h3Tube B2 ρ2 ρ2)
            (fun _ h => hTube_t'_sub ⟨h.1, hV2t (hVV2 (hB2 h.2.1)), h.2.2.1.trans_le (hρ2Z.trans (min_le_right _ _)), h.2.2.2.1.trans_le (hρ2Th.trans (min_le_right _ _)), h.2.2.2.2.trans_le (hρ2Th.trans (min_le_right _ _))⟩)
            (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
            (fun _ h => hUr_sub_Us ⟨h.1, hVs'_sub_r (hV1s (hB1 h.2.1)), h.2.2.1.trans_le hρ1Z, h.2.2.2.1.trans_le hρ1Th, h.2.2.2.2.trans_le hρ1Th⟩)
            hMΦI12).2.2.2.2.1 m P hPB2).1
        have hPB2' : f1ZIsAnalytic m (h3Tube B2' ρ2' ρ2') P :=
          hA.2.2.2.2.2.2.2.2.2.2.1 m (h3Tube B2 ρ2 ρ2) (h3Tube B2' ρ2' ρ2') P (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2' ρ2') (h4b2b_isConic_h3Tube B2' ρ2' ρ2')
            (fun _ h => ⟨h.1, Metric.ball_subset_ball hρ2'_le h.2.1, h.2.2.1.trans_le hρ2'_le, h.2.2.2.1.trans_le hρ2'_le, h.2.2.2.2.trans_le hρ2'_le⟩) hPB2
        have hψP_a := hA.2.2.2.2.2.2.2.2.2.2.2.1 m _ _ _ hPB2'
          (fun deg w hw => (hCanc m P hPB2 deg w ⟨hw.1, Metric.ball_subset_ball hρ2'_le hw.2.1, hw.2.2.1.trans_le hρ2'_le, hw.2.2.2.1.trans_le hρ2'_le, hw.2.2.2.2.trans_le hρ2'_le⟩).symm)
        intro k pt hpt
        have h1 := hS2.1 (m + d) _ _ (hS1.2.2.2.1 (m + d) _ (hLaws2.2.1 m d P v hPB2 hv'))
          (hLaws1.2.1 m d (ψInv P) (τInv v) hψIP_a (hS1.2.2.2.1 d v hv')) (hS1.2.2.2.2 m d P v hPB2 hv') k pt hpt
        have h2 := hS2.2.2.2.2 m d (ψInv P) (τInv v) hψIP_a (hS1.2.2.2.1 d v hv') k pt hpt
        have h3 := hLaws2'.1 m d _ P _ _ hψP_a hPB2' (hS2.2.2.2.1 d _ (hS1.2.2.2.1 d v hv')) (hS2.2.2.2.1 d _ (hS1.2.2.2.1 d v hv'))
          (fun deg w hw => hCanc m P hPB2 deg w ⟨hw.1, Metric.ball_subset_ball hρ2'_le hw.2.1, hw.2.2.1.trans_le hρ2'_le, hw.2.2.2.1.trans_le hρ2'_le, hw.2.2.2.2.trans_le hρ2'_le⟩)
          (fun _ _ _ => rfl) k pt hpt
        exact h1.trans (h2.trans h3)
    refine ⟨fun d m1 m2 hm1 hm2 heq k pt hpt => by
        obtain ⟨B2', _, hmem, _, h1, _, _, _, _⟩ := hLocal_semi _ hpt.1
        exact h1 d m1 m2 hm1 hm2 heq k pt ⟨hmem, hpt.2⟩,
      fun d m1 m2 hm1 hm2 k pt hpt => by
        obtain ⟨B2', _, hmem, _, _, h2, _, _, _⟩ := hLocal_semi _ hpt.1
        exact h2 d m1 m2 hm1 hm2 k pt ⟨hmem, hpt.2⟩,
      fun d c v hv k pt hpt => by
        obtain ⟨B2', _, hmem, _, _, _, h3, _, _⟩ := hLocal_semi _ hpt.1
        exact h3 d c v hv k pt ⟨hmem, hpt.2⟩,
      fun d v hv => h4b2b_opModIsAnalytic_of_local (h4b2b_isOpen_opModDom hOV) (h4b2b_isConic_opModDom V) fun pt hpt => by
        obtain ⟨B2', hOB2', hmem, hsub, _, _, _, h4, _⟩ := hLocal_semi _ hpt.1
        exact ⟨{z | (![z.1.1, z.1.2] : H3ModQ) ∈ B2' ∧ z.2 ≠ 0}, h4b2b_isOpen_opModDom hOB2', ⟨hmem, hpt.2⟩,
          fun _ h => ⟨hsub h.1, h.2⟩, h4 d v hv⟩,
      fun m d P v hP hv k pt hpt => by
        obtain ⟨B2', _, hmem, _, _, _, _, _, h5⟩ := hLocal_semi _ hpt.1
        exact h5 m d P v hP hv k pt ⟨hmem, hpt.2⟩⟩
  · obtain ⟨ρ2, ρ1, ρ2', hρ2'_p, hρ2'_le, hρ1_p, hB2, hB1, hρ2Z, hρ2Th, hρ1Z, hρ1Th, hMχI12, _, hMΦI12, hMΦ21, _⟩ :=
      hLoc_2 V2 rZ' rTh' hOV2 Set.Subset.rfl hrZ'_p hrTh'_p ![pt.1.1, pt.1.2] hpt.1
    set B2 := Metric.ball (![pt.1.1, pt.1.2] : H3ModQ) ρ2
    set B1 := Metric.ball (χ ![pt.1.1, pt.1.2]) ρ1
    set B2' := Metric.ball (![pt.1.1, pt.1.2] : H3ModQ) ρ2'
    have hρ2_p : 0 < ρ2 := lt_of_lt_of_le hρ2'_p hρ2'_le
    have hS1 := h4b2b_step5_bwd hA hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hVs'_sub_r hVt'_sub hrZ'_le hrTh'_le
      Metric.isOpen_ball (hB1.trans hV1s) Metric.isOpen_ball (hB2.trans hV2t)
      hρ1_p hρ1_p hρ2_p (hρ2Z.trans (min_le_right _ _)) hρ2_p (hρ2Th.trans (min_le_right _ _))
      hΦInv_cont hΦInv_homog hΦInv_L0 hlam_ne hψInv_sh hMχI12 hMΦI12 ⟨huInv_spec.1, huInv_spec.2.2.1, huInv_spec.2.2.2⟩
    let W1b : Set ((ℂ × ℂ) × ℂ) := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ B1 ∧ z.2 ≠ 0}
    let W2' : Set ((ℂ × ℂ) × ℂ) := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ B2' ∧ z.2 ≠ 0}
    have hτIGen_a : opModIsAnalytic 0 W1b (τInv opModGen0) :=
      hS1.1.2.2.2.1 0 opModGen0 (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2))
    have hPu_a : f1ZIsAnalytic 0 (h3Tube B1 ρ1 ρ1) (fun d y p => (τInv opModGen0) d (y 1, y 2) (p 0)) :=
      h4b2b_opMod_to_sym_analytic Metric.isOpen_ball hρ1_p hρ1_p hτIGen_a
    have hψPu := (hψ_sh (h3Tube B1 ρ1 ρ1) (h3Tube B2' ρ2' ρ2')
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ1 ρ1) (h4b2b_isConic_h3Tube B1 ρ1 ρ1)
      (fun _ h => hUr_sub_Us ⟨h.1, hVs'_sub_r (hV1s (hB1 h.2.1)), h.2.2.1.trans_le hρ1Z, h.2.2.2.1.trans_le hρ1Th, h.2.2.2.2.trans_le hρ1Th⟩)
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2' ρ2') (h4b2b_isConic_h3Tube B2' ρ2' ρ2')
      (fun _ h => hTube_t'_sub ⟨h.1, hV2t (hB2 (Metric.ball_subset_ball hρ2'_le h.2.1)),
        h.2.2.1.trans_le (hρ2'_le.trans (hρ2Z.trans (min_le_right _ _))),
        h.2.2.2.1.trans_le (hρ2'_le.trans (hρ2Th.trans (min_le_right _ _))),
        h.2.2.2.2.trans_le (hρ2'_le.trans (hρ2Th.trans (min_le_right _ _)))⟩)
      hMΦ21).2.2.2.2.1 0 _ hPu_a
    have hLaws2' := hA.2.2.1 (h3Tube B2' ρ2' ρ2') W2' (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ2' ρ2') (h4b2b_isConic_h3Tube B2' ρ2' ρ2')
      (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2')
      (fun z hz => ⟨hz.2, by simpa [h3BaseQ] using hz.1, by simp [hρ2'_p], by simp [hρ2'_p], by simp [hρ2'_p]⟩)
    have hpt2' : pt ∈ W2' := ⟨Metric.mem_ball_self hρ2'_p, hpt.2⟩
    have hu_2' := h4b2b_opMod_restr (W := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ V_t' ∧ z.2 ≠ 0})
      (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom B2')
      (fun z hz => ⟨hV2t (hB2 (Metric.ball_subset_ball hρ2'_le hz.1)), hz.2⟩) hu_spec.1
    rw [hLaws2'.2.2.2.2.2.2.2.2 _ u hψPu.1 hu_2' pt hpt2',
      hψPu.2 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ⟨hpt.2, by
        rw [show h3BaseQ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl]
        exact Metric.mem_ball_self hρ2'_p, by simp [hρ2'_p], by simp [hρ2'_p], by simp [hρ2'_p]⟩]
    dsimp only
    rw [show (![0, pt.1.1, pt.1.2] : F1Coord) = ![0, (![pt.1.1, pt.1.2] : H3ModQ) 0, (![pt.1.1, pt.1.2] : H3ModQ) 1] from
        funext fun i => by fin_cases i <;> rfl,
      hΦ_L0 _ (hVt'_sub (hV2t hpt.1)) pt.2 hpt.2,
      hu_spec.2.1 pt ⟨hV2t hpt.1, hpt.2⟩]
    have hpt1 : ((χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1), lam ![pt.1.1, pt.1.2] * pt.2) ∈ W1b :=
      ⟨by show (![χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1] : H3ModQ) ∈ B1
          rw [show (![χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1] : H3ModQ) = χ ![pt.1.1, pt.1.2] from
            funext fun i => by fin_cases i <;> rfl]
          exact Metric.mem_ball_self hρ1_p,
       mul_ne_zero (hlam_ne _ (hVt'_sub (hV2t hpt.1))) hpt.2⟩
    have hS1_eq : (τInv opModGen0) 0 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)
        (lam ![pt.1.1, pt.1.2] * pt.2) =
        uInv 0 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)
        (lam ![pt.1.1, pt.1.2] * pt.2) := hS1.2 0 _ hpt1
    change (τInv opModGen0) 0 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)
        (lam ![pt.1.1, pt.1.2] * pt.2) * J ![pt.1.1, pt.1.2] = 1
    rw [hS1_eq]
    change opModPrincipal 0 uInv _ _ * _ = 1
    rw [huInv_spec.2.1 _ ⟨hV1s (hB1 hpt1.1), hpt1.2⟩]
    simp only [show (![χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1] : H3ModQ) = χ ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl,
      hχ_left _ (hVt'_sub (hV2t hpt.1))]
    exact inv_mul_cancel₀ (hJ_ne _ (hVt'_sub (hV2t hpt.1)))
/-- Step 7: Joint holomorphy of `τ μ v` on `Ω' ×ˢ W_t` for any `opModIsAnalytic d W_s v`. -/
private lemma h4b2b_step7_joint_holo
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω_μ Ω_b Ω_j Ω' : Set E_μ} {V_src V_tgt : Set H3ModQ} {q0 q_c : H3ModQ}
    {rZ_s rTh_s rZ_t rTh_t r_fin ρ_s ρ_t r_mid r_in r_out rZ' rTh' : ℝ}
    {Φ : E_μ → F1PhasePt → F1PhasePt} {χ : E_μ → H3ModQ → H3ModQ} {lam J : E_μ → H3ModQ → ℂ}
    {ψ : E_μ → F1ZSym → F1ZSym} {u1 : E_μ → OpModSec}
    (hOΩj : IsOpen Ω_j) (hOΩ' : IsOpen Ω') (hΩ'_j : Ω' ⊆ Ω_j) (hΩj_b : Ω_j ⊆ Ω_b) (hΩb_μ : Ω_b ⊆ Ω_μ)
    (hq0 : q0 ∈ V_tgt)
    (hrZs : 0 < rZ_s) (hrThs : 0 < rTh_s) (hrmid_p : 0 < r_mid) (hrin_p : 0 < r_in)
    (hrout_p : 0 < r_out) (hrZ'_p : 0 < rZ') (hrTh'_p : 0 < rTh')
    (hrZ'_out : rZ' ≤ r_out) (hrZ'_le : rZ' ≤ rZ_t) (hrTh'_out : rTh' ≤ r_out) (hrTh'_le : rTh' ≤ rTh_t)
    (hρt_out : ρ_t ≤ r_out) (hρt_fin : ρ_t ≤ r_fin)
    (hVs'_sub_src : Metric.ball q_c ρ_s ⊆ V_src) (hVt'_sub : Metric.ball q0 ρ_t ⊆ V_tgt)
    (hΦ_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ p.1 p.2) (Ω_μ ×ˢ h3Tube V_tgt rZ_t rTh_t))
    (hlam_ne : ∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt, lam μ q ≠ 0)
    (hPhase : ∀ μ ∈ Ω_μ,
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 → Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
      (∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 → Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0])))
    (hψ_sh : ∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) (ψ μ) (Φ μ))
    (hDetA : ∀ μ ∈ Ω_μ, (g2JacQ (χ μ) q0).det ≠ 0)
    (hq1_ana : AnalyticOnNhd ℂ (fun μ => χ μ q0) Ω_μ)
    (hJ0_ana : AnalyticOnNhd ℂ (fun μ => J μ q0) Ω_μ)
    (hM_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => h4b2bBlockMat (lam μ q0) (g2JacQ (χ μ) q0) i j) Ω_μ)
    (hMinv_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => h4b2bBlockMat (lam μ q0)⁻¹ (g2JacQ (χ μ) q0)⁻¹ i j) Ω_μ)
    (hTsrc_maps_mid : ∀ μ ∈ Ω_j, Set.MapsTo (h2ContactTransPhase (0, χ μ q0, 0))
      (h2ConicTube 0 r_mid) (h3Tube (Metric.ball q_c ρ_s) rZ_s rTh_s))
    (hM_maps_in : ∀ μ ∈ Ω_j, Set.MapsTo (h4LinearBasePhase (h4b2bBlockMat (lam μ q0) (g2JacQ (χ μ) q0)))
      (h2ConicTube 0 r_in) (h2ConicTube 0 r_mid))
    (hχ_maps_ts : ∀ μ ∈ Ω', Set.MapsTo (χ μ) (Metric.ball q0 ρ_t) (Metric.ball q_c ρ_s))
    (hu1_joint : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × ((ℂ × ℂ) × ℂ) => u1 p.1 (-(r : ℤ)) p.2.1 p.2.2)
      (Ω_b ×ˢ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball (0 : H3ModQ) r_fin ∧ pt.2 ≠ 0}))
    (hJoint_ψ1 : ∀ (m : ℤ) (P : E_μ → F1ZSym),
      h2FamilyIsAnalytic m Ω_j (h2ConicTube 0 r_in) P →
      ∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : E_μ × F1PhasePt =>
          h2ContactTransOpLift (0, q0, 0) (ψ p.1 (h2ContactTransOpLift (0, -(χ p.1 q0), 0)
            (h4LinearBaseOp (h4b2bBlockMat (lam p.1 q0)⁻¹ (g2JacQ (χ p.1) q0)⁻¹) (P p.1)))) (m - (l : ℤ)) p.2.1 p.2.2)
        (Ω_j ×ˢ h2ConicTube 0 r_out))
    (hu_ana : ∀ μ ∈ Ω', opModIsAnalytic 0 {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball q0 ρ_t ∧ pt.2 ≠ 0}
      (opModSmul (J μ q0) (opModOfH3Form 0 (h4TransModPull (-q0) (opModToH3Form 0 (u1 μ)))))) :
    let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball q_c ρ_s ∧ pt.2 ≠ 0}
    let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball q0 ρ_t ∧ pt.2 ≠ 0}
    let u : E_μ → OpModSec := fun μ => opModSmul (J μ q0) (opModOfH3Form 0 (h4TransModPull (-q0) (opModToH3Form 0 (u1 μ))))
    let τ : E_μ → OpModSec → OpModSec := fun μ v => h4GermStdModAct (ψ μ (fun d y p => v d (y 1, y 2) (p 0))) (u μ)
    ∀ d v, opModIsAnalytic d W_s v →
      ∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E_μ × ((ℂ × ℂ) × ℂ) => τ p.1 v (d - (r : ℤ)) p.2.1 p.2.2) (Ω' ×ˢ W_t) := by
  intro W_s W_t u τ d v hv r
  let q1 : E_μ → H3ModQ := fun μ => χ μ q0
  let A : E_μ → Matrix (Fin 2) (Fin 2) ℂ := fun μ => g2JacQ (χ μ) q0
  let lam0 : E_μ → ℂ := fun μ => lam μ q0
  let M : E_μ → Matrix (Fin 3) (Fin 3) ℂ := fun μ => h4b2bBlockMat (lam0 μ) (A μ)
  let Minv : E_μ → Matrix (Fin 3) (Fin 3) ℂ := fun μ => h4b2bBlockMat (lam0 μ)⁻¹ (A μ)⁻¹
  let ψ1 : E_μ → F1ZSym → F1ZSym := fun μ P =>
    h2ContactTransOpLift (0, q0, 0) (ψ μ (h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) P)))
  let V_fin : Set H3ModQ := Metric.ball (0 : H3ModQ) r_fin
  let V_s' : Set H3ModQ := Metric.ball q_c ρ_s
  let V_t' : Set H3ModQ := Metric.ball q0 ρ_t
  let W_fin : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_fin ∧ pt.2 ≠ 0}
  have hΩj_μ : Ω_j ⊆ Ω_μ := hΩj_b.trans hΩb_μ
  have hΩ'_b : Ω' ⊆ Ω_b := hΩ'_j.trans hΩj_b
  have hΩ'_μ : Ω' ⊆ Ω_μ := hΩ'_j.trans hΩj_μ
  have hWt_o : IsOpen W_t := h4b2b_isOpen_opModDom Metric.isOpen_ball
  have hOU_mid : IsOpen (h2ConicTube 0 r_mid) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hrmid_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r_mid r_mid
  have hCU_mid : f1IsConic (h2ConicTube 0 r_mid) := by
    rw [h4b2b_h2ConicTube_eq_h3Tube hrmid_p]; exact h4b2b_isConic_h3Tube _ r_mid r_mid
  have hTube_t'_sub : h3Tube V_t' rZ' rTh' ⊆ h3Tube V_tgt rZ_t rTh_t := fun _ h =>
    ⟨h.1, hVt'_sub h.2.1, h.2.2.1.trans_le hrZ'_le, h.2.2.2.1.trans_le hrTh'_le, h.2.2.2.2.trans_le hrTh'_le⟩
  let P_v : F1ZSym := fun k y p => v k (y 1, y 2) (p 0)
  have hPv_ana : f1ZIsAnalytic d (h3Tube V_s' rZ_s rTh_s) P_v :=
    h4b2b_opMod_to_sym_analytic Metric.isOpen_ball hrZs hrThs hv
  have hP1_fam : h2FamilyIsAnalytic d Ω_j (h2ConicTube 0 r_mid) (fun μ => h2ContactTransOpLift (0, q1 μ, 0) P_v) :=
    hB1.2.2.2.1 E_μ Ω_j (h3Tube V_s' rZ_s rTh_s) (h2ConicTube 0 r_mid) d (fun μ => (0, q1 μ, 0)) (fun _ => P_v)
      hOΩj (fun μ hμ => h4b2b_analyticAt_prod analyticAt_const (h4b2b_analyticAt_prod (hq1_ana μ (hΩj_μ hμ)) analyticAt_const))
      hOU_mid hCU_mid hTsrc_maps_mid (h4b2b_const_sym_fam hOΩj hPv_ana)
  let Q_v : E_μ → F1ZSym := fun μ => h4LinearBaseOp (M μ) (h2ContactTransOpLift (0, q1 μ, 0) P_v)
  have hQv_fam : h2FamilyIsAnalytic d Ω_j (h2ConicTube 0 r_in) Q_v :=
    hB1.2.2.1 E_μ Ω_j (h2ConicTube 0 r_mid) (h2ConicTube 0 r_in) d M Minv _
      hOΩj (fun i j => (hM_ana i j).mono hΩj_μ) (fun i j => (hMinv_ana i j).mono hΩj_μ)
      (fun μ hμ => (h4b2b_blockMat_inv (hlam_ne μ (hΩj_μ hμ) q0 hq0) (hDetA μ (hΩj_μ hμ))).1)
      (by rw [h4b2b_h2ConicTube_eq_h3Tube hrin_p]; exact h4b2b_isOpen_h3Tube Metric.isOpen_ball r_in r_in)
      (by rw [h4b2b_h2ConicTube_eq_h3Tube hrin_p]; exact h4b2b_isConic_h3Tube _ r_in r_in)
      hM_maps_in hP1_fam
  have hψ1Qv_joint := hJoint_ψ1 d Q_v hQv_fam
  have hψ1Qv_eq : ∀ μ ∈ Ω', ψ1 μ (Q_v μ) = h2ContactTransOpLift (0, q0, 0) (ψ μ P_v) := fun μ hμ => by
    have hlam0_ne := hlam_ne μ (hΩ'_μ hμ) q0 hq0
    have hdetA_ne := hDetA μ (hΩ'_μ hμ)
    have hcancel : h2ContactTransOpLift (0, -q1 μ, 0) (h4LinearBaseOp (Minv μ) (Q_v μ)) = P_v := by
      funext k y p
      simp only [Q_v, h2ContactTransOpLift, h4LinearBaseOp]
      change P_v k (h2ContactTransPhase (0, q1 μ, 0) (h4LinearBasePhase (M μ) (h4LinearBasePhase (Minv μ) (h2ContactTransPhase (0, -q1 μ, 0) (y, p))))).1
        (h2ContactTransPhase (0, q1 μ, 0) (h4LinearBasePhase (M μ) (h4LinearBasePhase (Minv μ) (h2ContactTransPhase (0, -q1 μ, 0) (y, p))))).2 = _
      dsimp only [M, Minv, lam0]
      rw [(h4b2b_linearBasePhase_inv hlam0_ne hdetA_ne _).1, h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id]
    simp only [ψ1, hcancel]
  have hψPv_joint : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun x : E_μ × F1PhasePt => ψ x.1 P_v (d - (l : ℤ)) x.2.1 x.2.2) (Ω' ×ˢ g1Tube V_t' rZ' rTh') := by
    intro l x hx
    have hTinv_mem : h2ContactTransPhase (0, -q0, 0) x.2 ∈ h2ConicTube 0 r_out := by
      rw [h4b2b_h2ConicTube_eq_h3Tube hrout_p]
      refine ⟨hx.2.1, Metric.mem_ball.mpr ?_, ?_, ?_, ?_⟩
      · have hsub : h3BaseQ (h2ContactTransPhase (0, -q0, 0) x.2) = h3BaseQ x.2 - q0 :=
          funext fun i => by fin_cases i <;> simp [h3BaseQ, h2ContactTransPhase, h2ContactTransBase, sub_eq_add_neg]
        rw [dist_zero_right, hsub, ← dist_eq_norm]; exact (Metric.mem_ball.mp hx.2.2.1).trans_le hρt_out
      · simpa [h2ContactTransPhase, h2ContactTransBase] using hx.2.2.2.1.trans_le hrZ'_out
      · simpa [h2ContactTransPhase] using hx.2.2.2.2.1.trans_le hrTh'_out
      · simpa [h2ContactTransPhase] using hx.2.2.2.2.2.trans_le hrTh'_out
    have hmap : AnalyticAt ℂ (fun z : E_μ × F1PhasePt => (z.1, h2ContactTransPhase (0, -q0, 0) z.2)) x := by
      have heq : (fun z : E_μ × F1PhasePt => (z.1, h2ContactTransPhase (0, -q0, 0) z.2)) =
          fun z => (z.1, (![z.2.1 0, z.2.1 1 + (-q0 0), z.2.1 2 + (-q0 1)], ![z.2.2 0, z.2.2 1, z.2.2 2])) :=
        funext fun z => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase])
          (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase]))
      rw [heq]
      exact h4b2b_analyticAt_prod analyticAt_fst
        (h4b2b_analyticAt_prod
          (h4b2b_analyticAt_fin3
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt x)
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (1 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt x).add analyticAt_const)
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (2 : Fin 3)).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt x).add analyticAt_const))
          (h4b2b_analyticAt_fin3
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt x)
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (1 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt x)
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (2 : Fin 3)).comp ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E_μ F1PhasePt))).analyticAt x)))
    have hcomp := AnalyticAt.comp (f := fun z : E_μ × F1PhasePt => (z.1, h2ContactTransPhase (0, -q0, 0) z.2))
      (hψ1Qv_joint l (x.1, h2ContactTransPhase (0, -q0, 0) x.2) ⟨hΩ'_j hx.1, hTinv_mem⟩) hmap
    refine hcomp.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω' ×ˢ g1Tube V_t' rZ' rTh', (hOΩ'.prod (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ' rTh')).mem_nhds hx, fun z hz => ?_⟩)
    dsimp only [Function.comp_apply]
    change ψ1 z.1 (Q_v z.1) (d - (l : ℤ)) (h2ContactTransPhase (0, -q0, 0) z.2).1 (h2ContactTransPhase (0, -q0, 0) z.2).2 = _
    rw [hψ1Qv_eq z.1 hz.1]
    simp only [h2ContactTransOpLift, Prod.mk.eta, h4b2b_contactTransPhase_zero_comp, add_neg_cancel, h4b2b_contactTransPhase_zero_id]
  have hu_joint : ∀ r0 : ℕ, AnalyticOnNhd ℂ
      (fun x : E_μ × G1ModPt => opModToH3Form 0 (u x.1) r0 x.2.1 x.2.2) (Ω' ×ˢ g1ConeDom V_t') := by
    intro r0 x hx
    have hq_fin : x.2.1 + (-q0) ∈ V_fin := by
      simp only [V_fin, Metric.mem_ball, dist_zero_right, ← sub_eq_add_neg, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hx.2.1).trans_le hρt_fin
    have hmap : AnalyticAt ℂ (fun z : E_μ × G1ModPt => (z.1, (((z.2.1 0 - q0 0, z.2.1 1 - q0 1) : ℂ × ℂ), z.2.2))) x :=
      h4b2b_analyticAt_prod analyticAt_fst
        (h4b2b_analyticAt_prod
          (h4b2b_analyticAt_prod
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp ((ContinuousLinearMap.fst ℂ G1Q ℂ).comp (ContinuousLinearMap.snd ℂ E_μ G1ModPt))).analyticAt x).sub analyticAt_const)
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp ((ContinuousLinearMap.fst ℂ G1Q ℂ).comp (ContinuousLinearMap.snd ℂ E_μ G1ModPt))).analyticAt x).sub analyticAt_const))
          (((ContinuousLinearMap.snd ℂ G1Q ℂ).comp (ContinuousLinearMap.snd ℂ E_μ G1ModPt)).analyticAt x))
    have hpt_fin : (x.1, ((x.2.1 0 - q0 0, x.2.1 1 - q0 1), x.2.2)) ∈ Ω_b ×ˢ W_fin :=
      ⟨hΩ'_b hx.1, by simpa [(show (![x.2.1 0 - q0 0, x.2.1 1 - q0 1] : H3ModQ) = x.2.1 + (-q0) from
        funext fun i => by fin_cases i <;> simp [sub_eq_add_neg])] using hq_fin, hx.2.2⟩
    have hprod := ((hJ0_ana x.1 (hΩ'_μ hx.1)).comp analyticAt_fst).mul
      (AnalyticAt.comp (f := fun z : E_μ × G1ModPt => (z.1, (((z.2.1 0 - q0 0, z.2.1 1 - q0 1) : ℂ × ℂ), z.2.2)))
        (hu1_joint r0 _ hpt_fin) hmap)
    refine hprod.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω' ×ˢ g1ConeDom V_t', (hOΩ'.prod ((Metric.isOpen_ball.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd))).mem_nhds hx, fun z _ => ?_⟩)
    dsimp only [Function.comp_apply]
    simp only [opModToH3Form, u, opModSmul, opModOfH3Form, h4TransModPull, zero_sub,
      show (-(r0 : ℤ)) ≤ 0 by omega, ↓reduceIte,
      show (![z.2.1 0, z.2.1 1] : H3ModQ) = z.2.1 from funext fun i => by fin_cases i <;> rfl]
    simp [sub_eq_add_neg]
  have hAct_joint := hB1.2.1 E_μ Ω' V_t' rZ' rTh' d (fun μ => ψ μ P_v) (fun μ => opModToH3Form 0 (u μ))
    hOΩ' Metric.isOpen_ball hrZ'_p hrTh'_p hψPv_joint hu_joint r
  intro p hp
  have hmap : AnalyticAt ℂ (fun z : E_μ × ((ℂ × ℂ) × ℂ) => (z.1, ((![z.2.1.1, z.2.1.2] : G1Q), z.2.2))) p :=
    h4b2b_analyticAt_prod analyticAt_fst (h4b2b_analyticAt_prod
      (h4b2b_analyticAt_fin2 (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd))
        (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)))
      (analyticAt_snd.comp analyticAt_snd))
  have hcomp := AnalyticAt.comp (f := fun z : E_μ × ((ℂ × ℂ) × ℂ) => (z.1, ((![z.2.1.1, z.2.1.2] : G1Q), z.2.2)))
    (hAct_joint (p.1, (![p.2.1.1, p.2.1.2], p.2.2)) ⟨hp.1, hp.2.1, hp.2.2⟩) hmap
  refine hcomp.congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ω' ×ˢ W_t, (hOΩ'.prod hWt_o).mem_nhds hp, fun z hz => ?_⟩)
  dsimp only [Function.comp_apply]
  let qz : H3ModQ := ![z.2.1.1, z.2.1.2]
  have hΦ_z : Φ z.1 (![0, qz 0, qz 1], ![1, 0, 0]) ∈ h3Tube V_s' rZ_s rTh_s := by
    rw [(hPhase z.1 (hΩ'_μ hz.1)).2 qz (hVt'_sub hz.2.1) 1 one_ne_zero]
    refine ⟨mul_ne_zero (hlam_ne z.1 (hΩ'_μ hz.1) qz (hVt'_sub hz.2.1)) one_ne_zero, ?_,
      by simp [hrZs], by simp [hrThs], by simp [hrThs]⟩
    rw [show h3BaseQ (![0, χ z.1 qz 0, χ z.1 qz 1], ![lam z.1 qz * 1, 0, 0]) = χ z.1 qz from
      funext fun i => by fin_cases i <;> rfl]
    exact hχ_maps_ts z.1 hz.1 hz.2.1
  have hΦz_cont : ContinuousAt (fun w : ℂ × F1PhasePt => Φ z.1 w.2) (0, (![0, qz 0, qz 1], ![1, 0, 0])) := by
    have hmem : (z.1, (![0, qz 0, qz 1], ![1, 0, 0])) ∈ Ω_μ ×ˢ h3Tube V_tgt rZ_t rTh_t :=
      ⟨hΩ'_μ hz.1, hTube_t'_sub ⟨one_ne_zero, by
        rw [show h3BaseQ (![0, qz 0, qz 1], ![1, 0, 0]) = qz from funext fun i => by fin_cases i <;> rfl]
        exact hz.2.1, by simp [hrZ'_p], by simp [hrTh'_p], by simp [hrTh'_p]⟩⟩
    exact ContinuousAt.comp (g := fun p : E_μ × F1PhasePt => Φ p.1 p.2)
      (f := fun w : ℂ × F1PhasePt => (z.1, w.2))
      (hΦ_ana _ hmem).continuousAt (continuousAt_const.prodMk continuousAt_snd)
  obtain ⟨_, ρ_z, _, h0_wz, _, hρz_p, hρz_Z, hρz_Th, hBz_sub, hΦ_loc⟩ := h4b2b_conic_tube_shrink (E := ℂ) (Ω := Set.univ) (μ0 := 0)
    (F := fun w : ℂ × F1PhasePt => Φ z.1 w.2)
    isOpen_univ Metric.isOpen_ball trivial hz.2.1 hrZ'_p hrTh'_p
    (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s) (h4b2b_isConic_h3Tube V_s' rZ_s rTh_s)
    hΦz_cont
    (fun _ _ pt hpt c hc => (hPhase z.1 (hΩ'_μ hz.1)).1 pt (hTube_t'_sub hpt) c hc) hΦ_z
  have hψPv_loc : f1ZIsAnalytic d (h3Tube (Metric.ball qz ρ_z) ρ_z ρ_z) (ψ z.1 P_v) :=
    ((hψ_sh z.1 (hΩ'_μ hz.1) (h3Tube V_s' rZ_s rTh_s) (h3Tube (Metric.ball qz ρ_z) ρ_z ρ_z)
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s) (h4b2b_isConic_h3Tube V_s' rZ_s rTh_s)
      (fun _ h => ⟨h.1, hVs'_sub_src h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball ρ_z ρ_z) (h4b2b_isConic_h3Tube _ ρ_z ρ_z)
      (fun _ h => hTube_t'_sub ⟨h.1, hBz_sub h.2.1, h.2.2.1.trans_le hρz_Z, h.2.2.2.1.trans_le hρz_Th, h.2.2.2.2.trans_le hρz_Th⟩)
      (hΦ_loc 0 h0_wz)).2.2.2.2.1 d P_v hPv_ana).1
  let Wz : Set ((ℂ × ℂ) × ℂ) := {w | (![w.1.1, w.1.2] : H3ModQ) ∈ Metric.ball qz ρ_z ∧ w.2 ≠ 0}
  have hu_Wz : opModIsAnalytic 0 Wz (u z.1) :=
    h4b2b_opMod_restr (W := W_t) (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom _)
      (fun _ h => ⟨hBz_sub h.1, h.2⟩) (hu_ana z.1 hz.1)
  have hStd := hA.1.2.2 (Metric.ball qz ρ_z) ρ_z ρ_z Wz d 0 (ψ z.1 P_v) (u z.1)
    Metric.isOpen_ball hρz_p hρz_p (h4b2b_isOpen_opModDom Metric.isOpen_ball) (fun _ h => ⟨h.2, h.1⟩)
    hψPv_loc hu_Wz (d - (r : ℤ)) z.2 ⟨Metric.mem_ball_self hρz_p, hz.2.2⟩
  simp only [opStdModAct, opModOfH3Form, add_zero, h4b2b_h3Act_eq_g1Act,
    show d - (r : ℤ) ≤ d by omega, ↓reduceIte, sub_sub_cancel, Int.toNat_natCast] at hStd
  exact hStd.symm

private theorem h4b2b_pull_normal_form_family
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V V' : Set G1Q} {f : E → G1ModForm}
    (G : E × G1ModPt → G1ModPt) (c : E → ℂ) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hG : AnalyticOnNhd ℂ G (Ω ×ˢ g1ConeDom V)) (hc : AnalyticOnNhd ℂ c Ω)
    (hMaps : Set.MapsTo G (Ω ×ˢ g1ConeDom V) (g1ConeDom V'))
    (hf : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E × G1ModPt => f x.1 r x.2.1 x.2.2) (Ω ×ˢ g1ConeDom V'))
    (hF : ∀ (K_μ : Set E) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω →
      IsCompact K → K ⊆ g1ConeDom V' → ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K f M A)
    (w : E → G1ModForm)
    (hEq : ∀ μ ∈ Ω, ∀ qt ∈ g1ConeDom V, ∀ r,
      w μ r qt.1 qt.2 = c μ * f μ r (G (μ, qt)).1 (G (μ, qt)).2) :
    (∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E × G1ModPt => w x.1 r x.2.1 x.2.2) (Ω ×ˢ g1ConeDom V)) ∧
    (∀ (K_μ : Set E) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω →
      IsCompact K → K ⊆ g1ConeDom V → ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K w M A) := by
  have hO : IsOpen (g1ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  constructor
  · intro r x hx
    have ha : AnalyticAt ℂ (fun y : E × G1ModPt => (y.1, G y)) x :=
      analyticAt_fst.prod (hG x hx)
    have hb := (hf r (x.1, G x) ⟨hx.1, hMaps hx⟩).comp_of_eq ha rfl
    refine (((hc x.1 hx.1).comp analyticAt_fst).mul hb).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr ?_)
    exact ⟨Ω ×ˢ g1ConeDom V, (hΩ.prod hO).mem_nhds hx, fun y hy => (hEq y.1 hy.1 y.2 hy.2 r).symm⟩
  · intro K_μ K hKμ hKμs hK hKs
    by_cases hne : K_μ.Nonempty
    · let L := G '' (K_μ ×ˢ K)
      have hsub : K_μ ×ˢ K ⊆ Ω ×ˢ g1ConeDom V := Set.prod_mono hKμs hKs
      obtain ⟨M, A, hM, hA, hbound⟩ := hF K_μ L hKμ hKμs
        ((hKμ.prod hK).image_of_continuousOn (hG.continuousOn.mono hsub))
        (by
          rintro _ ⟨x, hx, rfl⟩
          exact hMaps (hsub hx))
      obtain ⟨ν, _, hMax⟩ := hKμ.exists_isMaxOn hne ((hc.continuousOn.mono hKμs).norm)
      refine ⟨‖c ν‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun μ hμ =>
        ⟨mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩⟩
      rw [hEq μ (hKμs hμ) qt (hKs hqt) r, norm_mul]
      exact (mul_le_mul (hMax hμ) ((hbound μ hμ).2.2 r (G (μ, qt)) ⟨(μ, qt), ⟨hμ, hqt⟩, rfl⟩)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    · exact ⟨0, 1, le_rfl, zero_lt_one, fun μ hμ => (hne ⟨μ, hμ⟩).elim⟩

/-! ### Section 5: Main Theorem `S_h_4b2b_universal_intertwiner_uniform_v1_v1` -/

/-- Proof of Appendix H.4 Block B2b (`T_h_4b2b_universal_intertwiner_uniform_v1`). -/
theorem S_h_4b2b_universal_intertwiner_uniform_v1_v1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    (hB1Fam : T_h_4b2b1_norm_gen_uniform_v1) :
    T_h_4b2b_universal_intertwiner_uniform_v1 := by
  intro E_μ _ _ _ Ω_μ μ0 V_src V_tgt q0 rZ_s rTh_s rZ_t rTh_t Φ ΦInv χ χInv lam J ψ ψInv
    hOΩ hμ0 hOVs _hPConVs hOVt _hPConVt hq0 hrZs hrThs hrZt hrTht
    hΦ_ana hΦInv_ana hχ_ana hχInv_ana hlam_ana hJ_ana hBase hPhase hψ_sh hψInv_sh hψ_inv hψ_fam _hψInv_fam
  obtain ⟨Ω_r, ρ_r, rZ_r, rTh_r, hOΩr, hμ0r, hΩr_sub, hρr_p, hrZr_p, hrThr_p, hrZr_le, hrThr_le,
    hBr_sub_Vs, hχInv_r, hΦInv_r⟩ :=
    h4b2b_step1_right_inv hOΩ hμ0 hOVs hOVt hq0 hrZs hrThs hrZt hrTht
      hΦ_ana hΦInv_ana hχ_ana hχInv_ana hBase hPhase
  obtain ⟨hDetA, hq1_ana, hlam0_ana, hJ0_ana, _hA_ana, hAinv_ana, hM_ana, hMinv_ana, _hMinvT_ana,
    Ω_1, r0, ρVt, hOΩ1, hμ01, hΩ1_r, hr0_p, hρVt_p, _hr0_Vt, hρVt_sub,
    hTt_maps_0, hTM_maps_0, hψ1_coord,
    hΦ1_ana, hΦ1Inv_ana, hχ1_ana, hχ1Inv_ana, hlam1_ana, hJ1_ana, hNorm0, hBase1, hPhase1⟩ :=
    h4b2b_step2a_norm_setup hA hB1 hOΩ hμ0 hOVs hOVt hq0 hrZt hrTht
      hΦ_ana hΦInv_ana hχ_ana hχInv_ana hlam_ana hJ_ana hBase hPhase hψ_sh hψ_fam
      hOΩr hμ0r hΩr_sub hρr_p hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hχInv_r hΦInv_r
  have hΩ1_μ : Ω_1 ⊆ Ω_μ := hΩ1_r.trans hΩr_sub
  let Φ1 : E_μ → F1PhasePt → F1PhasePt := fun μ pt =>
    h4LinearBasePhase (h4b2bBlockMat (lam μ q0)⁻¹ (g2JacQ (χ μ) q0)⁻¹)
      (h2ContactTransPhase (0, -(χ μ q0), 0) (Φ μ (h2ContactTransPhase (0, q0, 0) pt)))
  let Φ1Inv : E_μ → F1PhasePt → F1PhasePt := fun μ pt =>
    h2ContactTransPhase (0, -q0, 0) (ΦInv μ (h2ContactTransPhase (0, χ μ q0, 0)
      (h4LinearBasePhase (h4b2bBlockMat (lam μ q0) (g2JacQ (χ μ) q0)) pt)))
  let χ1 : E_μ → H3ModQ → H3ModQ := fun μ q => (g2JacQ (χ μ) q0)⁻¹.mulVec (χ μ (q + q0) - χ μ q0)
  let χ1Inv : E_μ → H3ModQ → H3ModQ := fun μ q => χInv μ ((g2JacQ (χ μ) q0).mulVec q + χ μ q0) - q0
  let lam1 : E_μ → H3ModQ → ℂ := fun μ q => (lam μ q0)⁻¹ * lam μ (q + q0)
  let J1 : E_μ → H3ModQ → ℂ := fun μ q => (J μ q0)⁻¹ * J μ (q + q0)
  let ψ1 : E_μ → F1ZSym → F1ZSym := fun μ P =>
    h2ContactTransOpLift (0, q0, 0) (ψ μ (h2ContactTransOpLift (0, -(χ μ q0), 0)
      (h4LinearBaseOp (h4b2bBlockMat (lam μ q0)⁻¹ (g2JacQ (χ μ) q0)⁻¹) P)))
  let ψ1Inv : E_μ → F1ZSym → F1ZSym := fun μ Q =>
    h4LinearBaseOp (h4b2bBlockMat (lam μ q0) (g2JacQ (χ μ) q0))
      (h2ContactTransOpLift (0, χ μ q0, 0) (ψInv μ (h2ContactTransOpLift (0, -q0, 0) Q)))
  have hψ1_pack : ∀ μ ∈ Ω_1,
      f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1 μ) (Φ1 μ) ∧
      f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1Inv μ) (Φ1Inv μ) ∧
      (∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h2ConicTube 0 r0 →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h2ConicTube 0 r0 →
        Set.MapsTo (Φ1 μ) V2 V1 → Set.MapsTo (Φ1Inv μ) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψ1Inv μ (ψ1 μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ1 μ (ψ1Inv μ Q)) Q)) := fun μ hμ =>
    h4b2b_step2b_sh_inv hA hB1 hOVs hOVt
      (hΦ_ana.continuousOn.comp ((continuousOn_const (c := μ)).prodMk continuousOn_id) (fun z hz => ⟨hΩ1_μ hμ, hz⟩))
      (hΦInv_ana.continuousOn.comp ((continuousOn_const (c := μ)).prodMk continuousOn_id) (fun z hz => ⟨hΩ1_μ hμ, hz⟩))
      (hBase μ (hΩ1_μ hμ) q0 hq0).2.2.1 (hDetA μ (hΩ1_μ hμ)).2
      (hPhase μ (hΩ1_μ hμ)).1 (hPhase μ (hΩ1_μ hμ)).2.2.1
      (hψ_sh μ (hΩ1_μ hμ)) (hψInv_sh μ (hΩ1_μ hμ)) (hψ_inv μ (hΩ1_μ hμ))
      hrZr_le hrThr_le hBr_sub_Vs (hΦInv_r μ (hΩ1_r hμ)).1 (hΦInv_r μ (hΩ1_r hμ)).2.2.1
      hr0_p hTt_maps_0 (hTM_maps_0 μ hμ)
  obtain ⟨Ω_b, r_fin, u1, u1Inv, hOΩb, hμ0b, hΩb_1, hrfin_p, hrfin_0, hu1_spec, hu1_joint, hu1Inv_joint, hu1_uniform, hu1Inv_uniform, hJoint_in⟩ :=
    hB1Fam E_μ Ω_1 μ0 r0 Φ1 Φ1Inv χ1 χ1Inv lam1 J1 ψ1 ψ1Inv
      hOΩ1 hμ01 hr0_p hΦ1_ana hΦ1Inv_ana hχ1_ana hχ1Inv_ana hlam1_ana hJ1_ana
      hNorm0 hBase1 hPhase1
      (fun μ hμ => (hψ1_pack μ hμ).1) (fun μ hμ => (hψ1_pack μ hμ).2.1) (fun μ hμ => (hψ1_pack μ hμ).2.2) hψ1_coord
  have hΩb_μ : Ω_b ⊆ Ω_μ := hΩb_1.trans hΩ1_μ
  obtain ⟨hPull_cont, hTsrc_cont, hMphase_cont⟩ :=
    h4b2b_step3_cont hOΩ hμ0 hq0
      (fun μ hμ q hq => ⟨(hBase μ hμ q hq).1, (hBase μ hμ q hq).2.2.1, (hBase μ hμ q hq).2.2.2.1⟩)
      hDetA hq1_ana hAinv_ana hM_ana hMinv_ana
  obtain ⟨Ω_in, ρ_s, r_mid, r_in, hOin, hμin, hΩin_b, hρs_p, hrmid_p, hrin_p, hrin_le,
    hVs'_sub_r, hVs'_sub_src, hVs'_pull_in, hTsrc_maps_in, hM_maps_in'⟩ :=
    h4b2b_step3a_src_shrink hrZs hrThs (hBase μ0 hμ0 q0 hq0).2.2.1 (hDetA μ0 hμ0).2
      hρr_p hBr_sub_Vs hOΩb hμ0b hrfin_p hPull_cont hTsrc_cont hMphase_cont
  obtain ⟨Ω', Ω_j, ρ_t, r_out, rZ', rTh',
    hOΩ', hμ0', hΩ'_j, hOΩj, hΩj_in,
    hρt_p, hrout_p, hrZ'_p, hrTh'_p,
    hrZ'_out, hrZ'_le, hrTh'_out, hrTh'_le, hρt_out, hρt_fin,
    hVt'_sub, hχ_maps_ts, hJoint_ψ1⟩ :=
    h4b2b_step3b_tgt_shrink (Φ1 := Φ1) (ψ1 := ψ1) hμ0 hq0 hrZt hrTht hχ_ana
      hρVt_p hρVt_sub hOin hμin hΩin_b hρs_p hrin_p hrin_le hJoint_in
  have hΩj_b : Ω_j ⊆ Ω_b := hΩj_in.trans hΩin_b
  have hVs'_pull : ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (χ μ0 q0) ρ_s, (g2JacQ (χ μ) q0)⁻¹.mulVec (q - χ μ q0) ∈ Metric.ball (0 : H3ModQ) r_fin :=
    fun μ hμ => hVs'_pull_in μ (hΩj_in (hΩ'_j hμ))
  have hTsrc_maps_mid : ∀ μ ∈ Ω_j, Set.MapsTo (h2ContactTransPhase (0, χ μ q0, 0)) (h2ConicTube 0 r_mid) (h3Tube (Metric.ball (χ μ0 q0) ρ_s) rZ_s rTh_s) :=
    fun μ hμ => hTsrc_maps_in μ (hΩj_in hμ)
  have hM_maps_in : ∀ μ ∈ Ω_j, Set.MapsTo (h4LinearBasePhase (h4b2bBlockMat (lam μ q0) (g2JacQ (χ μ) q0))) (h2ConicTube 0 r_in) (h2ConicTube 0 r_mid) :=
    fun μ hμ => hM_maps_in' μ (hΩj_in hμ)
  have hΩ'_b : Ω' ⊆ Ω_b := hΩ'_j.trans hΩj_b
  have hΩ'_1 : Ω' ⊆ Ω_1 := hΩ'_b.trans hΩb_1
  have hΩ'_r : Ω' ⊆ Ω_r := hΩ'_1.trans hΩ1_r
  have hΩ'_μ : Ω' ⊆ Ω_μ := hΩ'_r.trans hΩr_sub
  let V_s' : Set H3ModQ := Metric.ball (χ μ0 q0) ρ_s
  let V_t' : Set H3ModQ := Metric.ball q0 ρ_t
  let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s' ∧ pt.2 ≠ 0}
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t' ∧ pt.2 ≠ 0}
  let u : E_μ → OpModSec := fun μ =>
    opModSmul (J μ q0) (opModOfH3Form 0 (h4TransModPull (-q0) (opModToH3Form 0 (u1 μ))))
  let uInv : E_μ → OpModSec := fun μ =>
    opModOfH3Form 0 (h4TransModPull (-(χ μ q0))
      (h4LinearModPull (g2JacQ (χ μ) q0)⁻¹ (lam μ q0)⁻¹ (J μ q0)⁻¹ (opModToH3Form 0 (u1Inv μ))))
  let τ : E_μ → OpModSec → OpModSec := fun μ v =>
    h4GermStdModAct (ψ μ (fun d y p => v d (y 1, y 2) (p 0))) (u μ)
  let τInv : E_μ → OpModSec → OpModSec := fun μ w =>
    h4GermStdModAct (ψInv μ (fun d y p => w d (y 1, y 2) (p 0))) (uInv μ)
  have hTube_t'_sub : h3Tube V_t' rZ' rTh' ⊆ h3Tube V_tgt rZ_t rTh_t := fun _ h =>
    ⟨h.1, hVt'_sub h.2.1, h.2.2.1.trans_le hrZ'_le, h.2.2.2.1.trans_le hrTh'_le, h.2.2.2.2.trans_le hrTh'_le⟩
  have hu_spec : ∀ μ ∈ Ω',
      opModIsAnalytic 0 W_t (u μ) ∧
      (∀ pt ∈ W_t, opModPrincipal 0 (u μ) pt.1 pt.2 = J μ ![pt.1.1, pt.1.2]) ∧
      opModEqOn W_t (h4GermStdModAct (ψ μ g1OpP0) (u μ)) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_t (h4GermStdModAct (ψ μ (g1OpDq i)) (u μ)) (fun _ _ _ => 0)) := fun μ hμ =>
    h4b2b_step4a_hu_spec hA hB1 hOVs hOVt hrfin_p hrfin_0 hr0_p hρt_fin hrZ'_p hrTh'_p hrZ'_le hrTh'_le
      hVt'_sub (hBase μ (hΩ'_μ hμ) q0 hq0).2.2.1 (hBase μ (hΩ'_μ hμ) q0 hq0).2.2.2.1 (hDetA μ (hΩ'_μ hμ)).2
      (hPhase μ (hΩ'_μ hμ)).1 (hψ_sh μ (hΩ'_μ hμ)) hTt_maps_0
      ⟨(hu1_spec μ (hΩ'_b hμ)).1, (hu1_spec μ (hΩ'_b hμ)).2.1,
       (hu1_spec μ (hΩ'_b hμ)).2.2.1, (hu1_spec μ (hΩ'_b hμ)).2.2.2.1⟩
  have huInv_spec : ∀ μ ∈ Ω',
      opModIsAnalytic 0 W_s (uInv μ) ∧
      (∀ pt ∈ W_s, opModPrincipal 0 (uInv μ) pt.1 pt.2 = (J μ (χInv μ ![pt.1.1, pt.1.2]))⁻¹) ∧
      opModEqOn W_s (h4GermStdModAct (ψInv μ g1OpP0) (uInv μ)) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_s (h4GermStdModAct (ψInv μ (g1OpDq i)) (uInv μ)) (fun _ _ _ => 0)) := fun μ hμ =>
    h4b2b_step4b_huInv_spec hA hB1 hOVt hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hr0_p hrfin_p hrfin_0
      hVs'_sub_r (hVs'_pull μ hμ) (hBase μ (hΩ'_μ hμ) q0 hq0).2.2.1 (hBase μ (hΩ'_μ hμ) q0 hq0).2.2.2.1
      (hDetA μ (hΩ'_μ hμ)).2 (hψInv_sh μ (hΩ'_μ hμ)) (hΦInv_r μ (hΩ'_r hμ)).1 (hTM_maps_0 μ (hΩ'_1 hμ))
      ⟨(hu1_spec μ (hΩ'_b hμ)).2.2.2.2.1, (hu1_spec μ (hΩ'_b hμ)).2.2.2.2.2.1,
       (hu1_spec μ (hΩ'_b hμ)).2.2.2.2.2.2.1, (hu1_spec μ (hΩ'_b hμ)).2.2.2.2.2.2.2⟩
  have hΦ_cont : ∀ μ ∈ Ω', ContinuousOn (Φ μ) (h3Tube V_tgt rZ_t rTh_t) := fun μ hμ =>
    hΦ_ana.continuousOn.comp ((continuousOn_const (c := μ)).prodMk continuousOn_id) (fun z hz => ⟨hΩ'_μ hμ, hz⟩)
  have hΦInv_cont : ∀ μ ∈ Ω', ContinuousOn (ΦInv μ) (h3Tube V_src rZ_s rTh_s) := fun μ hμ =>
    hΦInv_ana.continuousOn.comp ((continuousOn_const (c := μ)).prodMk continuousOn_id) (fun z hz => ⟨hΩ'_μ hμ, hz⟩)
  have hχ_cont : ∀ μ ∈ Ω', ContinuousOn (χ μ) V_tgt := fun μ hμ =>
    hχ_ana.continuousOn.comp ((continuousOn_const (c := μ)).prodMk continuousOn_id) (fun q hq => ⟨hΩ'_μ hμ, hq⟩)
  have hχInv_cont : ∀ μ ∈ Ω', ContinuousOn (χInv μ) V_src := fun μ hμ =>
    hχInv_ana.continuousOn.comp ((continuousOn_const (c := μ)).prodMk continuousOn_id) (fun q hq => ⟨hΩ'_μ hμ, hq⟩)
  have hGen_eq : ∀ μ ∈ Ω', opModEqOn W_t (τ μ opModGen0) (u μ) := by
    intro μ hμ
    exact (hA.2.2.2.1.1 (h3Tube V_src rZ_s rTh_s) (h3Tube V_t' rZ' rTh')
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_src ∧ pt.2 ≠ 0} W_t (Φ μ) (ψ μ) (u μ)
      (h4b2b_isOpen_h3Tube hOVs rZ_s rTh_s) (h4b2b_isConic_h3Tube V_src rZ_s rTh_s) (fun _ h => h.1)
      (h4b2b_isOpen_h3Tube Metric.isOpen_ball rZ' rTh') (h4b2b_isConic_h3Tube V_t' rZ' rTh')
      (h4b2b_isOpen_opModDom hOVs) (h4b2b_isConic_opModDom V_src)
      (h4b2b_isOpen_opModDom Metric.isOpen_ball) (h4b2b_isConic_opModDom V_t')
      ((hΦ_cont μ hμ).mono hTube_t'_sub)
      (fun q hq c hc => (hPhase μ (hΩ'_μ hμ)).2.2.1 q (hTube_t'_sub hq) c hc)
      (hTube_t'_sub.trans (hPhase μ (hΩ'_μ hμ)).1)
      (fun A B hAo hAc hAs hBo hBc hBs hM => hψ_sh μ (hΩ'_μ hμ) A B hAo hAc hAs hBo hBc (hBs.trans hTube_t'_sub) hM)
      (fun pt hpt => ⟨hpt.2, by
        rw [show h3BaseQ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl]
        exact hpt.1, by simp [hrZs], by simp [hrThs], by simp [hrThs]⟩)
      (fun pt hpt => ⟨hpt.2, by
        rw [show h3BaseQ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl]
        exact hpt.1, by simp [hrZ'_p], by simp [hrTh'_p], by simp [hrTh'_p]⟩)
      (fun pt hpt => ⟨(χ μ ![pt.1.1, pt.1.2] 0, χ μ ![pt.1.1, pt.1.2] 1), lam μ ![pt.1.1, pt.1.2] * pt.2,
        ⟨by show (![χ μ ![pt.1.1, pt.1.2] 0, χ μ ![pt.1.1, pt.1.2] 1] : H3ModQ) ∈ V_src
            rw [show (![χ μ ![pt.1.1, pt.1.2] 0, χ μ ![pt.1.1, pt.1.2] 1] : H3ModQ) = χ μ ![pt.1.1, pt.1.2] from funext fun i => by fin_cases i <;> rfl]
            exact (hBase μ (hΩ'_μ hμ) _ (hVt'_sub hpt.1)).1,
         mul_ne_zero (hBase μ (hΩ'_μ hμ) _ (hVt'_sub hpt.1)).2.2.1 hpt.2⟩,
        by rw [show (![0, pt.1.1, pt.1.2] : F1Coord) = ![0, (![pt.1.1, pt.1.2] : H3ModQ) 0, (![pt.1.1, pt.1.2] : H3ModQ) 1] from
              funext fun i => by fin_cases i <;> rfl]
           exact (hPhase μ (hΩ'_μ hμ)).2.2.2.2 _ (hVt'_sub hpt.1) pt.2 hpt.2⟩)
      (hu_spec μ hμ).1 (hu_spec μ hμ).2.2.1 (hu_spec μ hμ).2.2.2).2
  have hIGen_eq : ∀ μ ∈ Ω', opModEqOn W_s (τInv μ opModGen0) (uInv μ) := by
    intro μ hμ
    exact (h4b2b_step5_bwd hA hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hVs'_sub_r
      (V_t' := V_tgt) Set.Subset.rfl le_rfl le_rfl
      (V2 := V_tgt) Metric.isOpen_ball Set.Subset.rfl hOVt Set.Subset.rfl
      hrZr_p hrThr_p hrZt le_rfl hrTht le_rfl
      (hΦInv_cont μ hμ) (hΦInv_r μ (hΩ'_r hμ)).2.2.1 (hΦInv_r μ (hΩ'_r hμ)).2.2.2
      (fun q hq => (hBase μ (hΩ'_μ hμ) q hq).2.2.1) (hψInv_sh μ (hΩ'_μ hμ))
      (fun _ hq => (hχInv_r μ (hΩ'_r hμ) _ (hVs'_sub_r hq)).1)
      (fun _ hx => (hΦInv_r μ (hΩ'_r hμ)).1 ⟨hx.1, hVs'_sub_r hx.2.1, hx.2.2⟩)
      ⟨(huInv_spec μ hμ).1, (huInv_spec μ hμ).2.2.1, (huInv_spec μ hμ).2.2.2⟩).2
  let V_fin : Set G1Q := Metric.ball 0 r_fin
  let G_fwd : E_μ × G1ModPt → G1ModPt := fun x => (x.2.1 - q0, x.2.2)
  let G_rev : E_μ × G1ModPt → G1ModPt := fun x =>
    ((g2JacQ (χ x.1) q0)⁻¹.mulVec (x.2.1 - χ x.1 q0), (lam x.1 q0)⁻¹ * x.2.2)
  have hGf : AnalyticOnNhd ℂ G_fwd (Ω' ×ˢ g1ConeDom V_t') := by
    intro x _
    exact ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_const).prod
      (analyticAt_snd.comp analyticAt_snd)
  have hGr : AnalyticOnNhd ℂ G_rev (Ω' ×ˢ g1ConeDom V_s') := by
    intro x hx
    have hdiff : AnalyticAt ℂ (fun z : E_μ × G1ModPt => z.2.1 - χ z.1 q0) x :=
      (analyticAt_fst.comp analyticAt_snd).sub ((hq1_ana x.1 (hΩ'_μ hx.1)).comp analyticAt_fst)
    have hcoord : ∀ j : Fin 2, AnalyticAt ℂ (fun z : E_μ × G1ModPt => (z.2.1 - χ z.1 q0) j) x :=
      fun j => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt _).comp hdiff
    have hrow : ∀ i : Fin 2, AnalyticAt ℂ
        (fun z : E_μ × G1ModPt => (g2JacQ (χ z.1) q0)⁻¹.mulVec (z.2.1 - χ z.1 q0) i) x := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((hAinv_ana i 0 x.1 (hΩ'_μ hx.1)).comp analyticAt_fst).mul (hcoord 0)).add
        (((hAinv_ana i 1 x.1 (hΩ'_μ hx.1)).comp analyticAt_fst).mul (hcoord 1))
    have hform : (fun z : E_μ × G1ModPt => (g2JacQ (χ z.1) q0)⁻¹.mulVec (z.2.1 - χ z.1 q0)) =
        fun z => ![(g2JacQ (χ z.1) q0)⁻¹.mulVec (z.2.1 - χ z.1 q0) 0,
                  (g2JacQ (χ z.1) q0)⁻¹.mulVec (z.2.1 - χ z.1 q0) 1] :=
      funext fun z => funext fun j => by fin_cases j <;> rfl
    have hq : AnalyticAt ℂ (fun z : E_μ × G1ModPt => (g2JacQ (χ z.1) q0)⁻¹.mulVec (z.2.1 - χ z.1 q0)) x := by
      rw [hform]
      exact h4b2b_analyticAt_fin2 (hrow 0) (hrow 1)
    have hlamInv := (hlam0_ana x.1 (hΩ'_μ hx.1)).inv (hBase x.1 (hΩ'_μ hx.1) q0 hq0).2.2.1
    exact hq.prod ((hlamInv.comp analyticAt_fst).mul (analyticAt_snd.comp analyticAt_snd))
  have hGfm : Set.MapsTo G_fwd (Ω' ×ˢ g1ConeDom V_t') (g1ConeDom V_fin) := by
    intro x hx
    refine ⟨Metric.ball_subset_ball hρt_fin ?_, hx.2.2⟩
    simpa [G_fwd, V_t', Metric.mem_ball, dist_zero_right, dist_eq_norm] using hx.2.1
  have hGrm : Set.MapsTo G_rev (Ω' ×ˢ g1ConeDom V_s') (g1ConeDom V_fin) := fun x hx =>
    ⟨hVs'_pull x.1 hx.1 x.2.1 hx.2.1, mul_ne_zero
      (inv_ne_zero (hBase x.1 (hΩ'_μ hx.1) q0 hq0).2.2.1) hx.2.2⟩
  have hJ_inv_ana : AnalyticOnNhd ℂ (fun μ => (J μ q0)⁻¹) Ω' :=
    fun μ hμ => (hJ0_ana μ (hΩ'_μ hμ)).inv (hBase μ (hΩ'_μ hμ) q0 hq0).2.2.2.1
  have hEta : ∀ q : H3ModQ, (![q 0, q 1] : H3ModQ) = q :=
    fun q => funext fun i => by fin_cases i <;> rfl
  have hU1_joint : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E_μ × G1ModPt => opModToH3Form 0 (u1 x.1) r x.2.1 x.2.2)
      (Ω' ×ˢ g1ConeDom V_fin) := by
    intro r x hx
    have hcoord : ∀ j : Fin 2, AnalyticAt ℂ (fun y : E_μ × G1ModPt => y.2.1 j) x := fun j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt _).comp
        (analyticAt_fst.comp analyticAt_snd)
    have hmap : AnalyticAt ℂ (fun y : E_μ × G1ModPt => (y.1, ((y.2.1 0, y.2.1 1), y.2.2))) x :=
      analyticAt_fst.prod (((hcoord 0).prod (hcoord 1)).prod (analyticAt_snd.comp analyticAt_snd))
    have hm := hu1_joint r (x.1, ((x.2.1 0, x.2.1 1), x.2.2))
      ⟨hΩ'_b hx.1, by rw [hEta]; exact hx.2.1, hx.2.2⟩
    simpa only [opModToH3Form, zero_sub, Function.comp_def] using hm.comp_of_eq hmap rfl
  have hFwd := h4b2b_pull_normal_form_family G_fwd (fun μ => J μ q0) hOΩ'
    Metric.isOpen_ball hGf (hJ0_ana.mono hΩ'_μ) hGfm hU1_joint
    (fun K_μ K hKμ hKμs hK hKs => hu1_uniform K_μ K hKμ (hKμs.trans hΩ'_b) hK hKs)
    (fun μ => opModToH3Form 0 (τ μ opModGen0)) (by
      intro μ hμ qt hqt r
      have hw : ((qt.1 0, qt.1 1), qt.2) ∈ W_t := ⟨(hEta qt.1).symm ▸ hqt.1, hqt.2⟩
      have he := hGen_eq μ hμ (-(r : ℤ)) ((qt.1 0, qt.1 1), qt.2) hw
      simpa [G_fwd, u, opModToH3Form, opModOfH3Form, opModSmul, h4TransModPull, sub_eq_add_neg, hEta] using he)
  have hInv := h4b2b_pull_normal_form_family G_rev (fun μ => (J μ q0)⁻¹) hOΩ'
    Metric.isOpen_ball hGr hJ_inv_ana hGrm (fun r => (hu1Inv_joint r).mono (Set.prod_mono hΩ'_b Set.Subset.rfl))
    (fun K_μ K hKμ hKμs hK hKs => hu1Inv_uniform K_μ K hKμ (hKμs.trans hΩ'_b) hK hKs)
    (fun μ => opModToH3Form 0 (τInv μ opModGen0)) (by
      intro μ hμ qt hqt r
      have hw : ((qt.1 0, qt.1 1), qt.2) ∈ W_s := ⟨(hEta qt.1).symm ▸ hqt.1, hqt.2⟩
      have he := hIGen_eq μ hμ (-(r : ℤ)) ((qt.1 0, qt.1 1), qt.2) hw
      simpa [G_rev, uInv, opModToH3Form, opModOfH3Form, h4TransModPull, h4LinearModPull, sub_eq_add_neg, hEta] using he)
  refine ⟨Ω', V_t', V_s', rZ', rTh', τ, τInv,
    hOΩ', hμ0', hΩ'_μ,
    Metric.isOpen_ball, (convex_ball q0 ρ_t).isPreconnected, Metric.mem_ball_self hρt_p, hVt'_sub,
    Metric.isOpen_ball, (convex_ball (χ μ0 q0) ρ_s).isPreconnected, Metric.mem_ball_self hρs_p, hVs'_sub_src,
    hrZ'_p, hrZ'_le, hrTh'_p, hrTh'_le,
    hχ_maps_ts, fun μ hμ => hTube_t'_sub.trans (hPhase μ (hΩ'_μ hμ)).1,
    fun μ hμ => ⟨?_, ?_, ?_, ?_⟩, ?_, hFwd.1, hInv.1, hFwd.2, hInv.2⟩
  · intro pt hpt; exact (hGen_eq μ hμ 0 pt hpt).trans ((hu_spec μ hμ).2.1 pt hpt)
  · intro V1 V2 rZ1 rTh1 rZ2 rTh2 hOV1 hV1s hOV2 hV2t hrZ1 hrZ1s hrTh1 hrTh1s hrZ2 hrZ2' hrTh2 hrTh2' hMχ hMΦ
    exact (h4b2b_step5_fwd hA hVs'_sub_src hVt'_sub hrZ'_le hrTh'_le hOV1 hV1s hOV2 hV2t
      hrZ1 hrZ1s hrTh1 hrTh1s hrZ2 hrZ2' hrTh2 hrTh2'
      (hΦ_cont μ hμ) (hPhase μ (hΩ'_μ hμ)).2.2.1 (hPhase μ (hΩ'_μ hμ)).2.2.2.2
      (fun q hq => (hBase μ (hΩ'_μ hμ) q hq).2.2.1) (hψ_sh μ (hΩ'_μ hμ)) hMχ hMΦ
      ⟨(hu_spec μ hμ).1, (hu_spec μ hμ).2.2.1, (hu_spec μ hμ).2.2.2⟩).1
  · intro V1 V2 rZ1 rTh1 rZ2 rTh2 hOV1 hV1s hOV2 hV2t hrZ1 _ hrTh1 _ hrZ2 hrZ2' hrTh2 hrTh2' hMχI hMΦI
    exact (h4b2b_step5_bwd hA hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hVs'_sub_r hVt'_sub hrZ'_le hrTh'_le
      hOV1 hV1s hOV2 hV2t hrZ1 hrTh1 hrZ2 hrZ2' hrTh2 hrTh2'
      (hΦInv_cont μ hμ) (hΦInv_r μ (hΩ'_r hμ)).2.2.1 (hΦInv_r μ (hΩ'_r hμ)).2.2.2
      (fun q hq => (hBase μ (hΩ'_μ hμ) q hq).2.2.1) (hψInv_sh μ (hΩ'_μ hμ)) hMχI hMΦI
      ⟨(huInv_spec μ hμ).1, (huInv_spec μ hμ).2.2.1, (huInv_spec μ hμ).2.2.2⟩).1
  · intro V1 V2 hOV1 hV1s hOV2 hV2t hMχ hMχI
    exact ⟨h4b2b_step6a_left_inv hA hOVs hOVt hrZs hrThs hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hVs'_sub_r hVt'_sub
        hrZ'_p hrTh'_p hrZ'_le hrTh'_le hOV1 hV1s hOV2 hV2t
        (hΦ_cont μ hμ) (hΦInv_cont μ hμ) (hχ_cont μ hμ) (hχInv_cont μ hμ)
        (fun q hq => (hBase μ (hΩ'_μ hμ) q hq).2.2.1) (fun q hq => (hBase μ (hΩ'_μ hμ) q hq).2.2.2.1)
        (fun q hq => (hχInv_r μ (hΩ'_r hμ) q hq).2) (hPhase μ (hΩ'_μ hμ)).2.2.1 (hPhase μ (hΩ'_μ hμ)).2.2.2.2
        (hΦInv_r μ (hΩ'_r hμ)).2.1 (hΦInv_r μ (hΩ'_r hμ)).2.2.1 (hΦInv_r μ (hΩ'_r hμ)).2.2.2
        (hψ_sh μ (hΩ'_μ hμ)) (hψInv_sh μ (hΩ'_μ hμ))
        (fun U1 U2 h1o h1c h1s h2o h2c h2s hM1 hM2 => (hψ_inv μ (hΩ'_μ hμ) U1 U2 h1o h1c h1s h2o h2c h2s hM1 hM2).1)
        hMχI (hu_spec μ hμ) (huInv_spec μ hμ),
      h4b2b_step6b_right_inv hA hOVs hOVt hrZr_p hrThr_p hrZr_le hrThr_le hBr_sub_Vs hVs'_sub_r hVt'_sub
        hrZ'_p hrTh'_p hrZ'_le hrTh'_le hOV1 hV1s hOV2 hV2t
        (hΦ_cont μ hμ) (hΦInv_cont μ hμ) (hχ_cont μ hμ) (hχInv_cont μ hμ)
        (fun q hq => (hBase μ (hΩ'_μ hμ) q hq).2.2.1) (fun q hq => (hBase μ (hΩ'_μ hμ) q hq).2.2.2.1)
        (fun q hq => (hBase μ (hΩ'_μ hμ) q hq).2.1) (hPhase μ (hΩ'_μ hμ)).2.1
        (hPhase μ (hΩ'_μ hμ)).2.2.1 (hPhase μ (hΩ'_μ hμ)).2.2.2.2
        (hΦInv_r μ (hΩ'_r hμ)).2.2.1 (hΦInv_r μ (hΩ'_r hμ)).2.2.2
        (hψ_sh μ (hΩ'_μ hμ)) (hψInv_sh μ (hΩ'_μ hμ))
        (fun U1 U2 h1o h1c h1s h2o h2c h2s hM1 hM2 => (hψ_inv μ (hΩ'_μ hμ) U1 U2 h1o h1c h1s h2o h2c h2s hM1 hM2).2)
        hMχ (hu_spec μ hμ) (huInv_spec μ hμ)⟩
  · exact h4b2b_step7_joint_holo hA hB1 hOΩj hOΩ' hΩ'_j hΩj_b hΩb_μ hq0
      hrZs hrThs hrmid_p hrin_p hrout_p hrZ'_p hrTh'_p hrZ'_out hrZ'_le hrTh'_out hrTh'_le hρt_out hρt_fin
      hVs'_sub_src hVt'_sub hΦ_ana (fun μ hμ q hq => (hBase μ hμ q hq).2.2.1)
      (fun μ hμ => ⟨(hPhase μ hμ).2.2.1, (hPhase μ hμ).2.2.2.2⟩) hψ_sh
      (fun μ hμ => (hDetA μ hμ).2) hq1_ana hJ0_ana hM_ana hMinv_ana
      hTsrc_maps_mid hM_maps_in hχ_maps_ts hu1_joint hJoint_ψ1 (fun μ hμ => (hu_spec μ hμ).1)

end ProjectiveTwistorEinsteinGerms.Cards

end