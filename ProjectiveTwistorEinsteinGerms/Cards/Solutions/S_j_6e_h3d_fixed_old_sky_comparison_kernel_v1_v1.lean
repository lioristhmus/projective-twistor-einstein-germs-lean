module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_fixed_old_sky_comparison_kernel_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticSquareRoot
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Module.FiniteDimension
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
open scoped Topology BigOperators Matrix Classical Nat

private lemma h4c2_analyticAt_prodMk {E F G : Type*}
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

private lemma h4c2_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4c2_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4c2_p9ToH2_linear :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2
      right_inv := h4c2_p9ToH2_h2ToP9
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private lemma h4c2_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private lemma h4c2_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private lemma h4c2_continuousOn_f1PhaseToContact :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma h4c2_continuous_f1ContactToPhase :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4c2_an_fst (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_snd (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_q2 (k : Fin 2) (y : H3ModQ) : AnalyticAt ℂ (fun x : H3ModQ => x k) y :=
  (ContinuousLinearMap.proj (R := ℂ) k : H3ModQ →L[ℂ] ℂ).analyticAt y

private lemma h4c2_an_pair_fst (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private lemma h4c2_an_pair_snd (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private lemma h4c2_analyticAt_f1PhaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd 1 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd 2 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst 2 q

private lemma h4c2_analyticAt_c2p (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 3 p)

private lemma h4c2_isOpen_f1ConicSector : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)

private lemma h4c2_isOpen_h2ConicTube (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) := by
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  have hc : ContinuousOn (fun q : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact q) - a0‖)
      f1ConicSector := by
    have h1 : ContinuousOn (fun q : F1PhasePt => L (f1PhaseToContact q) - a0) f1ConicSector :=
      (L.continuous.continuousOn.comp h4c2_continuousOn_f1PhaseToContact (fun _ _ => Set.mem_univ _)).sub
        continuousOn_const
    simpa only [hL] using h1.norm
  exact hc.isOpen_inter_preimage h4c2_isOpen_f1ConicSector isOpen_Iio

private lemma h4c2_isConic_h2ConicTube (a0 : H2ContactPt) (r : ℝ) :
    f1IsConic (h2ConicTube a0 r) := by
  intro q ⟨hq0, hqr⟩ c hc
  refine ⟨mul_ne_zero hc hq0, ?_⟩
  simpa only [h4c2_f1PhaseToContact_smul _ hc] using hqr

private lemma h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private lemma h4c2_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private lemma h4c2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma h4c2_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (hj : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private lemma h4c2_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hsame2) hj

private lemma h4c2_isOpen_atlasInChart_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {D : Set E} {g : E → ι × P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) (hDo : IsOpen D) (hHol : IsAtlasHolOn O phi D g) (j : ι) :
    IsOpen {x ∈ D | AtlasInChart O (g x) j} ∧
      DifferentiableOn ℂ (fun x => atlasCoord phi (g x) j) {x ∈ D | AtlasInChart O (g x) j} := by
  have hloc : ∀ x ∈ D, AtlasInChart O (g x) j →
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ N ⊆ D ∧
        (∀ y ∈ N, AtlasInChart O (g y) j) ∧
        DifferentiableAt ℂ (fun y => atlasCoord phi (g y) j) x := by
    intro x hxD hxj
    obtain ⟨k, hk_ev, hk_diff⟩ := hHol x hxD
    have hk_x : AtlasInChart O (g x) k := hk_ev.self_of_nhds
    have hkx_in : atlasCoord phi (g x) k ∈ O k j :=
      (h4c2_atlasInChart_of_same hAt (h4c2_atlasSame_coord hk_x) hxj).1
    have hcont_k : ContinuousAt (fun y => atlasCoord phi (g y) k) x := hk_diff.continuousAt
    have hev_in : ∀ᶠ y in 𝓝 x, atlasCoord phi (g y) k ∈ O k j :=
      hcont_k.eventually ((hAt.2.1 k j).1.mem_nhds hkx_in)
    have hev_all : ∀ᶠ y in 𝓝 x, y ∈ D ∧ AtlasInChart O (g y) k ∧ atlasCoord phi (g y) k ∈ O k j :=
      (show ∀ᶠ y in 𝓝 x, y ∈ D from hDo.mem_nhds hxD).and (hk_ev.and hev_in)
    obtain ⟨N, hN_sub, hNo, hxN⟩ := mem_nhds_iff.mp hev_all
    have hN_j : ∀ y ∈ N, AtlasInChart O (g y) j ∧
        atlasCoord phi (g y) j = phi k j (atlasCoord phi (g y) k) := by
      intro y hy
      have ⟨_, hyk, hykj⟩ := hN_sub hy
      have h3 := hAt.2.2.2.2.2.2.1 (g y).1 k j (g y).2 hyk hykj
      exact ⟨h3.1, h3.2.symm⟩
    have hdiff_j : DifferentiableAt ℂ (fun y => atlasCoord phi (g y) j) x := by
      have hcomp : DifferentiableAt ℂ (fun y => phi k j (atlasCoord phi (g y) k)) x :=
        ((hAt.2.2.2.1 k j).differentiableAt ((hAt.2.1 k j).1.mem_nhds hkx_in)).comp x hk_diff
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hNo.mem_nhds hxN] with y hy
      exact (hN_j y hy).2
    exact ⟨N, hNo, hxN, fun y hy => (hN_sub hy).1, fun y hy => (hN_j y hy).1, hdiff_j⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun x ⟨hxD, hxj⟩ => ?_, fun x ⟨hxD, hxj⟩ => ?_⟩
  · obtain ⟨N, hNo, hxN, hND, hNj, _⟩ := hloc x hxD hxj
    exact Filter.mem_of_superset (hNo.mem_nhds hxN) fun y hy => ⟨hND hy, hNj y hy⟩
  · obtain ⟨_, _, _, _, _, hdiff⟩ := hloc x hxD hxj
    exact hdiff.differentiableWithinAt

private lemma h4c2_p1Same_trans {a b c : Bool} {z1 z2 z3 : ℂ}
    (h1 : P1Same a z1 b z2) (h2 : P1Same b z2 c z3) : P1Same a z1 c z3 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨h1ne, hz1, rfl⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨h2ne, _, rfl⟩
    · exact Or.inr ⟨h1ne, hz1, rfl⟩
    · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
      exact Or.inl ⟨hac, (inv_inv z1).symm⟩

private lemma h4c2_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h1 : P1P1Same a1 b1 z1 a2 b2 z2) (h2 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 :=
  ⟨h4c2_p1Same_trans h1.1 h2.1, h4c2_p1Same_trans h1.2 h2.2⟩

private lemma h4c2_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private lemma h4c2_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]

private lemma h4c2_f1ContactSymplect_analytic (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc : AnalyticOnNhd ℂ c B)
    (hc_ne : ∀ y ∈ B, c y ≠ 0) :
    AnalyticOnNhd ℂ (f1ContactSymplect Φ c) {q ∈ f1ConicSector | f1PhaseToContact q ∈ B} := by
  intro q ⟨hq0, hqB⟩
  have hp2c_an : AnalyticAt ℂ f1PhaseToContact q := h4c2_analyticAt_f1PhaseToContact hq0
  have hΦ_an : AnalyticAt ℂ (Φ ∘ f1PhaseToContact) q :=
    (hΦ _ hqB).comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    (((hc _ hqB).inv (hc_ne _ hqB)).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (Φ (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p _
  have _ := hBo
  exact hc2p_an.comp
    (f := fun p => (Φ (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk hΦ_an ht_an)

private lemma h4c2_f1ContactSymplect_1form
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc_ne : ∀ y ∈ B, c y ≠ 0)
    (hcont : ∀ y ∈ B, ∀ w : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y w) = c y * p81ContactForm y w)
    {q : F1PhasePt} (hq0 : q.2 0 ≠ 0) (hqB : f1PhaseToContact q ∈ B)
    (hSym_diff : DifferentiableAt ℂ (f1ContactSymplect Φ c) q) (v : F1PhasePt) :
    ∑ a : Fin 3, (f1ContactSymplect Φ c q).2 a * (fderiv ℂ (f1ContactSymplect Φ c) q v).1 a =
      ∑ a : Fin 3, q.2 a * v.1 a := by
  have hp2c_diff : DifferentiableAt ℂ f1PhaseToContact q :=
    (h4c2_analyticAt_f1PhaseToContact hq0).differentiableAt
  have hΦ_diff : DifferentiableAt ℂ Φ (f1PhaseToContact q) := (hΦ _ hqB).differentiableAt
  have hcomp_fd : fderiv ℂ (Φ ∘ f1PhaseToContact) q v =
      fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) := by
    rw [(hΦ_diff.hasFDerivAt.comp q hp2c_diff.hasFDerivAt).fderiv]; rfl
  have hfst_eq : ∀ a : Fin 3,
      (fderiv ℂ (f1ContactSymplect Φ c) q v).1 a =
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v) (if a = 0 then 0 else if a = 1 then 1 else 4) := by
    intro a
    let k : Fin 5 := if a = 0 then 0 else if a = 1 then 1 else 4
    have hEq : (fun x => (f1ContactSymplect Φ c x).1 a) = (fun x => (Φ ∘ f1PhaseToContact) x k) := by
      funext x; fin_cases a <;> rfl
    have hL1 : HasFDerivAt (fun x => (f1ContactSymplect Φ c x).1 a)
        (((ContinuousLinearMap.proj (R := ℂ) a : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).comp (fderiv ℂ (f1ContactSymplect Φ c) q)) q :=
      ((ContinuousLinearMap.proj (R := ℂ) a : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hSym_diff.hasFDerivAt
    have hR1 : HasFDerivAt (fun x => (Φ ∘ f1PhaseToContact) x k)
        ((ContinuousLinearMap.proj (R := ℂ) k : (Fin 5 → ℂ) →L[ℂ] ℂ).comp
          (fderiv ℂ (Φ ∘ f1PhaseToContact) q)) q :=
      (ContinuousLinearMap.proj (R := ℂ) k : (Fin 5 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp q
        (hΦ_diff.comp q hp2c_diff).hasFDerivAt
    rw [hEq] at hL1
    exact congrFun (congrArg DFunLike.coe (hL1.unique hR1)) v
  have hp2c_v : ∀ a : Fin 3,
      fderiv ℂ f1PhaseToContact q v (if a = 0 then 0 else if a = 1 then 1 else 4) = v.1 a := by
    intro a
    let k : Fin 5 := if a = 0 then 0 else if a = 1 then 1 else 4
    have hEq : (fun x => f1PhaseToContact x k) = (fun x : F1PhasePt => x.1 a) := by
      funext x; fin_cases a <;> rfl
    have hL1 : HasFDerivAt (fun x => f1PhaseToContact x k)
        ((ContinuousLinearMap.proj (R := ℂ) k : (Fin 5 → ℂ) →L[ℂ] ℂ).comp
          (fderiv ℂ f1PhaseToContact q)) q :=
      (ContinuousLinearMap.proj (R := ℂ) k : (Fin 5 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp q
        hp2c_diff.hasFDerivAt
    have hR1 : HasFDerivAt (fun x : F1PhasePt => x.1 a)
        ((ContinuousLinearMap.proj (R := ℂ) a : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
      ((ContinuousLinearMap.proj (R := ℂ) a : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    rw [hEq] at hL1
    exact congrFun (congrArg DFunLike.coe (hL1.unique hR1)) v
  have hc0 := hc_ne _ hqB
  have h1 := hcont (f1PhaseToContact q) hqB (fderiv ℂ f1PhaseToContact q v)
  rw [← hcomp_fd] at h1
  have h0 := hfst_eq 0; have h1' := hfst_eq 1; have h2 := hfst_eq 2
  have hv0 := hp2c_v 0; have hv1 := hp2c_v 1; have hv2 := hp2c_v 2
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at h0 h1' h2 hv0 hv1 hv2
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1', h2]
  have hform : p81ContactForm (Φ (f1PhaseToContact q)) (fderiv ℂ (Φ ∘ f1PhaseToContact) q v) =
      c (f1PhaseToContact q) *
        (v.1 0 + (q.2 1 / q.2 0) * v.1 1 + (q.2 2 / q.2 0) * v.1 2) := by
    rw [h1, p81ContactForm, hv0, hv1, hv2]; rfl
  have _ := hBo
  change (c (f1PhaseToContact q))⁻¹ * q.2 0 * (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 0) +
      ((c (f1PhaseToContact q))⁻¹ * q.2 0 * (Φ (f1PhaseToContact q) 2)) *
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 1) +
      ((c (f1PhaseToContact q))⁻¹ * q.2 0 * (Φ (f1PhaseToContact q) 3)) *
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 4) =
    q.2 0 * v.1 0 + q.2 1 * v.1 1 + q.2 2 * v.1 2
  have hfact : (c (f1PhaseToContact q))⁻¹ * q.2 0 * (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 0) +
      ((c (f1PhaseToContact q))⁻¹ * q.2 0 * (Φ (f1PhaseToContact q) 2)) *
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 1) +
      ((c (f1PhaseToContact q))⁻¹ * q.2 0 * (Φ (f1PhaseToContact q) 3)) *
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 4) =
      (c (f1PhaseToContact q))⁻¹ * q.2 0 *
        p81ContactForm (Φ (f1PhaseToContact q)) (fderiv ℂ (Φ ∘ f1PhaseToContact) q v) := by
    rw [p81ContactForm]; ring
  rw [hfact, hform]
  field_simp [hc0, hq0]

private lemma h4c2_opComp_good_props
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1o : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i))
    (hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector)
    (hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_d : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j})
    (hunit_c : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
        h.unit i j y * O1.alphaY i y w)
    (i : ι) (j : κ) :
    let Φ_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
    let ΦInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
    let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Φ_c y'))⁻¹
    IsOpen (opCompDgood O1 O2 h i j) ∧
    f1IsConic (opCompDgood O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (opCompDgood O1 O2 h i j) ∧
    (∀ q ∈ opCompDgood O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2)) ∧
    (∀ q ∈ opCompDgood O1 O2 h i j,
      let y' := f1PhaseToContact q
      let y := Φ_c y'
      AtlasInChart O2.OY (h.f (i, y)) j ∧ ΦInv_c y = y' ∧ h.unit i j y ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ opCompDgood O1 O2 h i j →
      ∀ q1 ∈ W,
        let y1 := f1PhaseToContact q1
        ∃ (r1 : ℝ), 0 < r1 ∧
          AnalyticOnNhd ℂ Φ_c (Metric.ball y1 r1) ∧
          AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y1) r1) ∧
          AnalyticOnNhd ℂ c_c (Metric.ball y1 r1) ∧
          c_c y1 ≠ 0 ∧
          (∀ y ∈ Metric.ball y1 r1, ∀ v : P9Pt,
            p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
          (∀ᶠ y in 𝓝 y1, ΦInv_c (Φ_c y) = y) ∧
          (∀ᶠ z in 𝓝 (Φ_c y1), Φ_c (ΦInv_c z) = z) ∧
          h2ConicTube (p9ToH2Pt y1) r1 ⊆ W ∧
          h2ConicTube (p9ToH2Pt (Φ_c y1)) r1 ⊆ O1.UOp i ∧
          ∀ q ∈ h2ConicTube (p9ToH2Pt y1) r1,
            opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q) := by
  intro Φ_c ΦInv_c c_c
  have hDomInv := h4c2_isOpen_atlasInChart_hol (g := fun y' => h.fInv (j, y')) hAt1 (hVtgt j).1
    (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4c2_isOpen_atlasInChart_hol (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Φ_c y' ∈ h.Vsrc i}
  let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ ΦInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1
  have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t,
      AtlasInChart O2.OY (h.f (i, Φ_c y')) j ∧ ΦInv_c (Φ_c y') = y' ∧ Φ_c y' ∈ B_s := by
    intro y' ⟨⟨hy'V, hy'In⟩, hyV⟩
    have hmInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y') (i, Φ_c y') :=
      ⟨(j, y'), h4c2_atlasSame_refl hAt2 ((hVtgt j).2 hy'V), hy'V, ⟨hy'In, rfl⟩⟩
    have hmFwd := (hbij (i, Φ_c y') (j, y')).mpr hmInv
    have hcoord := h4c2_atlasMapsTo_coord hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i, Φ_c y') i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      (by simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)]; exact hyV)
      (show AtlasInChart O2.OY (j, y') j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      hmFwd
    simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV),
      (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)] at hcoord
    exact ⟨hcoord.1, hcoord.2, ⟨⟨hyV, hcoord.1⟩, by dsimp only [ΦInv_c, atlasCoord]; rw [hcoord.2]; exact hy'V⟩⟩
  have hBs_inv : ∀ y ∈ B_s,
      AtlasInChart O1.OY (h.fInv (j, ΦInv_c y)) i ∧ Φ_c (ΦInv_c y) = y ∧ ΦInv_c y ∈ B_t := by
    intro y ⟨⟨hyV, hyIn⟩, hy'V⟩
    have hmFwd : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (i, y) (j, ΦInv_c y) :=
      ⟨(i, y), h4c2_atlasSame_refl hAt1 ((hVsrc i).2 hyV), hyV, ⟨hyIn, rfl⟩⟩
    have hmInv := (hbij (i, y) (j, ΦInv_c y)).mp hmFwd
    have hcoord := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv
      (show AtlasInChart O2.OY (j, ΦInv_c y) j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      (by simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)]; exact hy'V)
      (show AtlasInChart O1.OY (i, y) i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      hmInv
    simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V),
      (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)] at hcoord
    exact ⟨hcoord.1, hcoord.2, ⟨⟨hy'V, hcoord.1⟩, by dsimp only [Φ_c, atlasCoord]; rw [hcoord.2]; exact hyV⟩⟩
  have hΦ_an : AnalyticOnNhd ℂ Φ_c B_t :=
    hC2a.1.2.1 _ _ _ _ hBto (hDomInv.2.mono fun _ h => h.1)
  have hΦInv_an : AnalyticOnNhd ℂ ΦInv_c B_s :=
    hC2a.1.2.1 _ _ _ _ hBso (hDomFwd.2.mono fun _ h => h.1)
  have hunit_an : AnalyticOnNhd ℂ (h.unit i j) B_s :=
    hC2a.1.1 _ _ _ hBso ((hunit_d i j).mono fun _ h => h.1)
  have hc_ne : ∀ y' ∈ B_t, c_c y' ≠ 0 := fun y' hy' =>
    inv_ne_zero (hunit_c i (Φ_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hc_an : AnalyticOnNhd ℂ c_c B_t := fun y' hy' =>
    ((hunit_an _ (hBt_fwd y' hy').2.2).comp (f := Φ_c) (hΦ_an y' hy')).inv
      (hunit_c i (Φ_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hΦ_cont_eq : ∀ y' ∈ B_t, ∀ v : P9Pt,
      p81ContactForm (Φ_c y') (fderiv ℂ Φ_c y' v) = c_c y' * p81ContactForm y' v := by
    intro y' hy' v
    have ⟨hIn, hlr, hmem_s⟩ := hBt_fwd y' hy'
    have ⟨hu_ne, hu_c⟩ := hunit_c i (Φ_c y') j hy'.2 hIn
    have hcomp_id : ∀ᶠ w in 𝓝 y', ΦInv_c (Φ_c w) = w := by
      filter_upwards [hBto.mem_nhds hy'] with w hw
      exact (hBt_fwd w hw).2.1
    have hfd_comp : fderiv ℂ ΦInv_c (Φ_c y') (fderiv ℂ Φ_c y' v) = v := by
      have h1 : HasFDerivAt (ΦInv_c ∘ Φ_c)
          ((fderiv ℂ ΦInv_c (Φ_c y')).comp (fderiv ℂ Φ_c y')) y' :=
        (hΦInv_an _ hmem_s).differentiableAt.hasFDerivAt.comp y'
          (hΦ_an y' hy').differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (ΦInv_c ∘ Φ_c) (ContinuousLinearMap.id ℂ P9Pt) y' :=
        (hasFDerivAt_id y').congr_of_eventuallyEq hcomp_id
      exact congrFun (congrArg DFunLike.coe (h1.unique h2)) v
    have h2 := hu_c (fderiv ℂ Φ_c y' v)
    change O2.alphaY j (ΦInv_c (Φ_c y')) (fderiv ℂ ΦInv_c (Φ_c y') (fderiv ℂ Φ_c y' v)) =
      h.unit i j (Φ_c y') * O1.alphaY i (Φ_c y') (fderiv ℂ Φ_c y' v) at h2
    rw [hlr, hfd_comp, hDarb2 j y' ((hVtgt j).2 hy'.1.1),
      hDarb1 i (Φ_c y') ((hVsrc i).2 hy'.2)] at h2
    dsimp only [c_c]
    rw [h2]; field_simp [hu_ne]
  have hOp_eq : ∀ q : F1PhasePt, opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q := fun q => by
    simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
  have hQ_sub : {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ⊆
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ B_t} := fun q hq => ⟨(hUOp2o j).2.2 hq.1, hq.2⟩
  have hOp_cont_Bt : ContinuousOn (opCompPhaseMap O1 h i j) {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} := by
    have h1 := (h4c2_f1ContactSymplect_analytic hC2a hBto hΦ_an hc_an hc_ne).continuousOn.mono hQ_sub
    exact h1.congr fun q _ => hOp_eq q
  have hPre_open : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    (h4c2_continuousOn_f1PhaseToContact.mono (hUOp2o j).2.2).isOpen_inter_preimage (hUOp2o j).1 hBto
  have hDgood_eq : opCompDgood O1 O2 h i j =
      {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by
    ext q; simp only [opCompDgood, opCompDtgt, B_t, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]; tauto
  have hDgood_o : IsOpen (opCompDgood O1 O2 h i j) := by
    rw [hDgood_eq]; exact hOp_cont_Bt.isOpen_inter_preimage hPre_open (hUOp1o i).1
  have hDgood_c : f1IsConic (opCompDgood O1 O2 h i j) := fun q hq c hc => by
    refine ⟨⟨(hUOp2o j).2.1 q hq.1.1 c hc, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.1.2.1
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.1.2.2.1
    · rw [hOp_eq, h4c2_f1ContactSymplect_smul _ _ q hc, ← hOp_eq]
      exact (hUOp1o i).2 _ hq.1.2.2.2 c hc
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.2
  refine ⟨hDgood_o, hDgood_c,
    hOp_cont_Bt.mono (fun q hq => by rw [hDgood_eq] at hq; exact hq.1),
    fun q _ c hc => by rw [hOp_eq, h4c2_f1ContactSymplect_smul _ _ q hc, ← hOp_eq],
    fun q hq => by
      have hbt : f1PhaseToContact q ∈ B_t := ⟨⟨hq.1.2.1, hq.1.2.2.1⟩, hq.2⟩
      exact ⟨(hBt_fwd _ hbt).1, (hBt_fwd _ hbt).2.1,
        (hunit_c i _ j hbt.2 (hBt_fwd _ hbt).1).1⟩,
    fun W hWo hWc hWs q1 hq1 => ?_⟩
  have hq1g := hWs hq1
  have hy1_bt : f1PhaseToContact q1 ∈ B_t := ⟨⟨hq1g.1.2.1, hq1g.1.2.2.1⟩, hq1g.2⟩
  have hy1_bs : Φ_c (f1PhaseToContact q1) ∈ B_s := (hBt_fwd _ hy1_bt).2.2
  obtain ⟨r_bt, hr_bt, hr_bt_sub⟩ := Metric.isOpen_iff.mp hBto _ hy1_bt
  obtain ⟨r_bs, hr_bs, hr_bs_sub⟩ := Metric.isOpen_iff.mp hBso _ hy1_bs
  have hq1_0 : q1.2 0 ≠ 0 := (hUOp2o j).2.2 hq1g.1.1
  have hW_emb : f1ContactToPhase (f1PhaseToContact q1) 1 ∈ W := by
    have hsc := hWc _ hq1 (q1.2 0)⁻¹ (inv_ne_zero hq1_0)
    have h1 := h4c2_f1ContactToPhase_smul (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹
    rw [h4c2_f1ContactToPhase_phaseToContact hq1_0, inv_mul_cancel₀ hq1_0] at h1
    rw [h1] at hsc; exact hsc
  have hU1_emb : f1ContactToPhase (Φ_c (f1PhaseToContact q1)) 1 ∈ O1.UOp i := by
    have hmem := hq1g.1.2.2.2
    have hne : h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0 ≠ 0 :=
      mul_ne_zero (hunit_c i _ j hy1_bt.2 (hBt_fwd _ hy1_bt).1).1 hq1_0
    have hsc := (hUOp1o i).2 _ hmem (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)⁻¹ (inv_ne_zero hne)
    change ((f1ContactToPhase (Φ_c (f1PhaseToContact q1)) (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)).1,
      (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)⁻¹ •
        (f1ContactToPhase (Φ_c (f1PhaseToContact q1)) (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)).2) ∈
      O1.UOp i at hsc
    rw [h4c2_f1ContactToPhase_smul, inv_mul_cancel₀ hne] at hsc; exact hsc
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWo.preimage (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp
    ((hUOp1o i).1.preimage (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (Φ_c (f1PhaseToContact q1)) hU1_emb
  let r1 : ℝ := min (min r_bt r_bs) (min r_w r_u)
  have hr1 : 0 < r1 := by positivity
  have hr1_bt : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr_bt_sub
  have hr1_bs : Metric.ball (Φ_c (f1PhaseToContact q1)) r1 ⊆ B_s :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_bs_sub
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  refine ⟨r1, hr1, hΦ_an.mono hr1_bt, hΦInv_an.mono hr1_bs, hc_an.mono hr1_bt,
    hc_ne _ hy1_bt, fun y hy => hΦ_cont_eq y (hr1_bt hy), ?_, ?_, ?_, ?_, fun q _ => hOp_eq q⟩
  · filter_upwards [hBto.mem_nhds hy1_bt] with y hy; exact (hBt_fwd y hy).2.1
  · filter_upwards [hBso.mem_nhds hy1_bs] with z hz; exact (hBs_inv z hz).2.1
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ W :=
      hr_w_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqb)
    have hsc := hWc _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ O1.UOp i :=
      hr_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
    have hsc := (hUOp1o i).2 _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc

private lemma h4c2_sky_seq_patch_near {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hCompat : IsSkyChartCompatible O.OY O.phiY (O.Q x))
    (hEmb : IsSkyEmbedding O.OY O.phiY (O.Q x))
    (hHol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x ab1 ab2 z))
    {q0 : ℂ × ℂ} (hIn0 : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) i)
    {ε : ℝ} (hε : 0 < ε) :
    let σ := O.modPatch i
    let y0 := atlasCoord O.phiY (O.Q x σ.1 σ.2 q0) i
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (y : P9Pt),
        y ∈ Metric.ball y0 δ →
        AtlasSame O.OY O.phiY (O.Q x ab1 ab2 z) (i, y) →
        ∃ q : ℂ × ℂ, dist q q0 < ε ∧ P1P1Same ab1 ab2 z σ.1 σ.2 q := by
  intro σ y0
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ (a b : Bool) (w : ℂ × ℂ) (y : P9Pt),
      ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧
      y ∈ Metric.ball y0 (1 / ((n : ℝ) + 1)) ∧
      AtlasSame O.OY O.phiY (O.Q x a b w) (i, y) ∧
      ∀ q : ℂ × ℂ, P1P1Same a b w σ.1 σ.2 q → ε ≤ dist q q0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ab1, ab2, z, y, hyb, hsame, hfar⟩ := hno (1 / ((n : ℝ) + 1)) hpos
    -- Normalize (ab1, z.1) and (ab2, z.2) into closed unit discs
    have hnorm1 : ∃ (a : Bool) (w1 : ℂ), ‖w1‖ ≤ 1 ∧ P1Same ab1 z.1 a w1 := by
      by_cases h1 : ‖z.1‖ ≤ 1
      · exact ⟨ab1, z.1, h1, Or.inl ⟨rfl, rfl⟩⟩
      · have hgt : 1 < ‖z.1‖ := not_le.mp h1
        have hne : z.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        refine ⟨!ab1, z.1⁻¹, ?_, Or.inr ⟨by cases ab1 <;> decide, hne, rfl⟩⟩
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt.le
    have hnorm2 : ∃ (b : Bool) (w2 : ℂ), ‖w2‖ ≤ 1 ∧ P1Same ab2 z.2 b w2 := by
      by_cases h2 : ‖z.2‖ ≤ 1
      · exact ⟨ab2, z.2, h2, Or.inl ⟨rfl, rfl⟩⟩
      · have hgt : 1 < ‖z.2‖ := not_le.mp h2
        have hne : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        refine ⟨!ab2, z.2⁻¹, ?_, Or.inr ⟨by cases ab2 <;> decide, hne, rfl⟩⟩
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt.le
    obtain ⟨a, w1, hw1, hp1⟩ := hnorm1
    obtain ⟨b, w2, hw2, hp2⟩ := hnorm2
    have hps : P1P1Same ab1 ab2 z a b (w1, w2) := ⟨hp1, hp2⟩
    have hQs : AtlasSame O.OY O.phiY (O.Q x ab1 ab2 z) (O.Q x a b (w1, w2)) :=
      hCompat ab1 ab2 z a b (w1, w2) hps
    refine ⟨a, b, (w1, w2), y, hw1, hw2, hyb,
      h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hQs) hsame,
      fun q hq => le_of_not_gt fun hlt => hfar q hlt (h4c2_p1p1Same_trans hps hq)⟩
  choose a b w y hw1 hw2 hyb hsame hfar using hseq
  let K_ab : Set ((Bool × Bool) × (ℂ × ℂ)) :=
    Set.univ ×ˢ (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hK_c : IsCompact K_ab :=
    isCompact_univ.prod ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
  have hmemK : ∀ n : ℕ, ((a n, b n), w n) ∈ K_ab := fun n =>
    ⟨trivial, by simp [Metric.mem_closedBall, hw1 n], by simp [Metric.mem_closedBall, hw2 n]⟩
  obtain ⟨⟨⟨a0, b0⟩, w0⟩, _, sub, hsub_mono, hsub_lim⟩ := hK_c.tendsto_subseq hmemK
  have hab_ev : ∀ᶠ n in atTop, (a (sub n), b (sub n)) = (a0, b0) :=
    ((continuous_fst.tendsto _).comp hsub_lim |>.eventually
      (isOpen_discrete _ |>.mem_nhds rfl)).mono fun _ h => h.symm
  have hw_lim : Tendsto (fun n => w (sub n)) atTop (𝓝 w0) :=
    (continuous_snd.tendsto _).comp hsub_lim
  have hy_lim : Tendsto (fun n => y (sub n)) atTop (𝓝 y0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (y (sub n)) y0 < 1 / ((sub n : ℝ) + 1) := hyb (sub n)
    have h2 : (N : ℝ) + 1 ≤ (sub n : ℝ) + 1 := by
      have : N ≤ sub n := hn.trans (hsub_mono.id_le n)
      exact_mod_cast Nat.add_le_add_right this 1
    exact h1.trans_le ((one_div_le_one_div_of_le (by positivity) h2).trans hN.le)
  obtain ⟨k, hk_ev, hk_diff⟩ := hHol a0 b0 w0 trivial
  have hk_w0 : AtlasInChart O.OY (O.Q x a0 b0 w0) k := hk_ev.self_of_nhds
  have hk_ev_n : ∀ᶠ n in atTop, AtlasInChart O.OY (O.Q x a0 b0 (w (sub n))) k :=
    hw_lim.eventually hk_ev
  have hcoord_lim : Tendsto (fun n => atlasCoord O.phiY (O.Q x a0 b0 (w (sub n))) k) atTop
      (𝓝 (atlasCoord O.phiY (O.Q x a0 b0 w0) k)) :=
    hk_diff.continuousAt.tendsto.comp hw_lim
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hab_ev.and hk_ev_n)
  have hs_n : ∀ m : ℕ,
      let n := m + N0
      atlasCoord O.phiY (O.Q x a0 b0 (w (sub n))) k ∈ O.OY k i ∧
      O.phiY k i (atlasCoord O.phiY (O.Q x a0 b0 (w (sub n))) k) = y (sub n) := by
    intro m
    have ⟨hab_m, hk_m⟩ := hN0 (m + N0) (Nat.le_add_left N0 m)
    have ha_m : a (sub (m + N0)) = a0 := congrArg Prod.fst hab_m
    have hb_m : b (sub (m + N0)) = b0 := congrArg Prod.snd hab_m
    have hsm := hsame (sub (m + N0))
    rw [ha_m, hb_m] at hsm
    exact h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt (h4c2_atlasSame_coord hk_m)) hsm
  have hy0_Ui : y0 ∈ O.UY i := (hAt.2.1 i (O.Q x σ.1 σ.2 q0).1).2
    (hAt.2.2.2.2.1 (O.Q x σ.1 σ.2 q0).1 i hIn0)
  have hw0_Uk : atlasCoord O.phiY (O.Q x a0 b0 w0) k ∈ O.UY k := (hAt.2.1 k (O.Q x a0 b0 w0).1).2
    (hAt.2.2.2.2.1 (O.Q x a0 b0 w0).1 k hk_w0)
  have hHaus := hAt.2.2.2.2.2.2.2 k i _ hw0_Uk y0 hy0_Ui
    ⟨fun m => atlasCoord O.phiY (O.Q x a0 b0 (w (sub (m + N0)))) k,
      fun m => (hs_n m).1,
      hcoord_lim.comp (tendsto_add_atTop_nat N0),
      by
        have hEq : (fun m => O.phiY k i (atlasCoord O.phiY (O.Q x a0 b0 (w (sub (m + N0)))) k)) =
            fun m => y (sub (m + N0)) := funext fun m => (hs_n m).2
        rw [hEq]; exact hy_lim.comp (tendsto_add_atTop_nat N0)⟩
  have hsame_w0 : AtlasSame O.OY O.phiY (O.Q x a0 b0 w0) (O.Q x σ.1 σ.2 q0) :=
    h4c2_atlasSame_trans hAt
      (h4c2_atlasSame_trans hAt (h4c2_atlasSame_coord hk_w0)
        (show AtlasSame O.OY O.phiY (k, atlasCoord O.phiY (O.Q x a0 b0 w0) k) (i, y0) from hHaus))
      (h4c2_atlasSame_symm hAt (h4c2_atlasSame_coord hIn0))
  have hp_w0 : P1P1Same a0 b0 w0 σ.1 σ.2 q0 := hEmb.1 a0 b0 w0 σ.1 σ.2 q0 hsame_w0
  have ⟨h1_ne, h2_ne, hq0_eq⟩ := h4c2_p1p1Coord_of_same hp_w0
  have hcont_p1p1 : ContinuousAt (p1p1Coord (a0, b0) σ) w0 := by
    refine ContinuousAt.prodMk ?_ ?_
    · change ContinuousAt (fun z : ℂ × ℂ => p1FactorCoord a0 σ.1 z.1) w0
      by_cases h1 : a0 = σ.1
      · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuousAt_fst
      · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuousAt_fst.inv₀ (h1_ne h1)
    · change ContinuousAt (fun z : ℂ × ℂ => p1FactorCoord b0 σ.2 z.2) w0
      by_cases h2 : b0 = σ.2
      · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuousAt_snd
      · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuousAt_snd.inv₀ (h2_ne h2)
  have hlim_q : Tendsto (fun n => p1p1Coord (a0, b0) σ (w (sub n))) atTop (𝓝 q0) := by
    rw [← hq0_eq]; exact hcont_p1p1.tendsto.comp hw_lim
  have hev_nz1 : ∀ᶠ n in atTop, a0 ≠ σ.1 → (w (sub n)).1 ≠ 0 := by
    by_cases h1 : a0 = σ.1
    · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
    · exact ((continuous_fst.tendsto w0).comp hw_lim).eventually_ne (h1_ne h1) |>.mono fun _ hn _ => hn
  have hev_nz2 : ∀ᶠ n in atTop, b0 ≠ σ.2 → (w (sub n)).2 ≠ 0 := by
    by_cases h2 : b0 = σ.2
    · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
    · exact ((continuous_snd.tendsto w0).comp hw_lim).eventually_ne (h2_ne h2) |>.mono fun _ hn _ => hn
  have hev_close : ∀ᶠ n in atTop, dist (p1p1Coord (a0, b0) σ (w (sub n))) q0 < ε :=
    hlim_q.eventually (Metric.ball_mem_nhds q0 hε)
  obtain ⟨n, hab_n, hnz1, hnz2, hcl⟩ := (hab_ev.and (hev_nz1.and (hev_nz2.and hev_close))).exists
  have ha_n : a (sub n) = a0 := congrArg Prod.fst hab_n
  have hb_n : b (sub n) = b0 := congrArg Prod.snd hab_n
  have hps_n : P1P1Same (a (sub n)) (b (sub n)) (w (sub n)) σ.1 σ.2 (p1p1Coord (a0, b0) σ (w (sub n))) := by
    rw [ha_n, hb_n]; exact h4c2_p1p1Same_p1p1Coord (σ := (a0, b0)) (τ := σ) hnz1 hnz2
  exact not_lt.mpr (hfar (sub n) _ hps_n) hcl

theorem S_j_6e_h3d_fixed_old_sky_comparison_kernel_v1_v1 (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_j_6e_h3d_fixed_old_sky_comparison_kernel_v1 := by
  intro ι κ O1 O2 h i j q0 q0' V1 V2 rZ1 rTh1 rZ2 rTh2 U1 U2 phi1 phi1Inv phi2 phi2Inv
    hAt1 hAt2 hSky1 hHol1 hDarb1 hDarb2 hUOp1o hUOp2o hStd1 hStd2 hVsrc hVtgt hf hfInv hbij hunit_d hunit_c
    hV1o hq0V1 hrZ1 hrTh1 hU1o hU1c _hU1_sub hphi1_an hphi1Inv_an hphi1_maps hphi1Inv_maps
    hphi1_l hphi1_r hphi1_hom hphi1Inv_hom hphi1_1f hphi1_lam
    hV2o hq0'V2 hrZ2 hrTh2 hV2_dom hU2o hU2c hU2_sub hphi2_an hphi2Inv_an hphi2_maps _hphi2Inv_maps
    hphi2_l hphi2_r hphi2_hom _hphi2Inv_hom hphi2_1f hphi2_lam hdtgt0 hdsrc0 hmaps0 hnear
    x2 Φ_c ΦInv_c c_c ΦInv_op Φ_comp ΦInv_comp
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  let y0 : P9Pt := atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q0) i
  let y0' : P9Pt := atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q0') j
  have hIn1_0 : AtlasInChart O1.OY (O1.Q 0 σ.1 σ.2 q0) i := hdsrc0.2.1
  have hIn2_0 : AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 q0') j := hdtgt0.1.2.1
  have hy0_V : y0 ∈ h.Vsrc i := hdsrc0.2.2.1
  have hcoord_fwd0 : AtlasInChart O2.OY (h.f (i, y0)) j ∧ ΦInv_c y0 = y0' :=
    h4c2_atlasMapsTo_coord hAt1 hAt2 hf hIn1_0 hy0_V hIn2_0 hmaps0
  have hy0'_V : y0' ∈ h.Vtgt j := by
    have h1 := hdtgt0.1.2.2.2.1
    rwa [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at h1
  have hcoord_inv0 : AtlasInChart O1.OY (h.fInv (j, y0')) i ∧ Φ_c y0' = y0 :=
    h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hIn2_0 hy0'_V hIn1_0 ((hbij _ _).mp hmaps0)
  have hcoord_inv0_raw : atlasCoord O1.phiY (h.fInv (j, y0')) i = y0 := hcoord_inv0.2
  have hgood := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
    hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i j
  have hgood_o := hgood.1
  have hgood_c := hgood.2.1
  have hgood_cont := hgood.2.2.1
  have hgood_hom := hgood.2.2.2.1
  -- Central lifts in U1 and U2 ∩ opCompDgood
  let pt1_0 : F1PhasePt := (![0, q0.1, q0.2], ![1, 0, 0])
  let pt2_0 : F1PhasePt := (![0, q0'.1, q0'.2], ![1, 0, 0])
  have hpt1_0_T : pt1_0 ∈ h3Tube V1 rZ1 rTh1 :=
    ⟨one_ne_zero, hq0V1, by simp [pt1_0, hrZ1], by simp [pt1_0, hrTh1], by simp [pt1_0, hrTh1]⟩
  have hpt2_0_T : pt2_0 ∈ h3Tube V2 rZ2 rTh2 :=
    ⟨one_ne_zero, hq0'V2, by simp [pt2_0, hrZ2], by simp [pt2_0, hrTh2], by simp [pt2_0, hrTh2]⟩
  obtain ⟨t1_0, ht1_0, hphi1_0⟩ := hphi1_lam pt1_0 ⟨hpt1_0_T, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
  obtain ⟨t2_0, ht2_0, hphi2_0⟩ := hphi2_lam pt2_0 ⟨hpt2_0_T, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
  have hphi2_0_eq : phi2 pt2_0 = f1ContactToPhase y0' t2_0 := hphi2_0
  have hphi1_0_eq : phi1 pt1_0 = f1ContactToPhase y0 t1_0 := hphi1_0
  have hq0'_good : phi2 pt2_0 ∈ U2 ∩ opCompDgood O1 O2 h i j := by
    refine ⟨hphi2_maps hpt2_0_T, ?_, ?_⟩
    · rw [hphi2_0_eq]
      have hsc := hgood_c _ (show f1ContactToPhase y0' 1 ∈ opCompDgood O1 O2 h i j from
        ⟨hdtgt0.1.2.2, by rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]; exact hcoord_inv0_raw.symm ▸ hy0_V⟩)
        t2_0 ht2_0
      rw [h4c2_f1ContactToPhase_smul, mul_one] at hsc; exact hsc.1
    · rw [hphi2_0_eq, h4c2_f1PhaseToContact_contactToPhase _ ht2_0, hcoord_inv0_raw]; exact hy0_V
  obtain ⟨r_op0, hr_op0, hΦc_an, hΦInvc_an, hcc_an, hcc0, hΦc_cont, hlr_c, hrl_c,
    hTube_t_sub, hTube_s_sub, hOp_eq_tube⟩ :=
    hgood.2.2.2.2.2 (U2 ∩ opCompDgood O1 O2 h i j) (hU2o.inter hgood_o)
      (fun q hq c hc => ⟨hU2c q hq.1 c hc, hgood_c q hq.2 c hc⟩) Set.inter_subset_right
      (phi2 pt2_0) hq0'_good
  have hp2c_0 : f1PhaseToContact (phi2 pt2_0) = y0' := by
    rw [hphi2_0_eq]; exact h4c2_f1PhaseToContact_contactToPhase y0' ht2_0
  rw [hp2c_0] at hΦc_an hΦInvc_an hcc_an hcc0 hΦc_cont hlr_c hrl_c hTube_t_sub hTube_s_sub hOp_eq_tube
  dsimp only at hΦInvc_an hrl_c hTube_s_sub
  rw [hcoord_inv0_raw] at hΦInvc_an hrl_c hTube_s_sub
  -- Shrink balls around y0' and y0 where Φ_c and ΦInv_c are mutually inverse and analytic
  have hc_ne_ev : ∀ᶠ y' in 𝓝 y0', c_c y' ≠ 0 :=
    (hcc_an y0' (Metric.mem_ball_self hr_op0)).continuousAt.eventually_ne hcc0
  obtain ⟨r_a1, hr_a1, hr_a1_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0') hr_op0)) (hlr_c.and hc_ne_ev))
  obtain ⟨r_a2, hr_a2, hr_a2_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0) hr_op0)) hrl_c)
  -- Shrink r_b2 ≤ r_a2 so ΦInv_c maps ball y0 r_b2 into ball y0' r_a1
  obtain ⟨r_b2, hr_b2, hr_b2_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0) hr_a2))
      ((hΦInvc_an y0 (Metric.mem_ball_self hr_op0)).continuousAt.eventually
        (by
          change ∀ᶠ y : P9Pt in 𝓝 (ΦInv_c y0), y ∈ Metric.ball y0' r_a1
          rw [hcoord_fwd0.2]
          exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0') hr_a1))))
  -- Shrink r_b1 ≤ r_a1 so Φ_c maps ball y0' r_b1 into ball y0 r_b2
  obtain ⟨r_b1, hr_b1, hr_b1_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0') hr_a1))
      ((hΦc_an y0' (Metric.mem_ball_self hr_op0)).continuousAt.eventually
        (by
          change ∀ᶠ y : P9Pt in 𝓝 (Φ_c y0'), y ∈ Metric.ball y0 r_b2
          rw [hcoord_inv0.2]
          exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0) hr_b2))))
  have hΦ_op_an : AnalyticOnNhd ℂ (opCompPhaseMap O1 h i j) (h2ConicTube (p9ToH2Pt y0') r_b1) := by
    have h1 := h4c2_f1ContactSymplect_analytic hC2a Metric.isOpen_ball
      (hΦc_an.mono fun y' hy' => (hr_a1_sub (hr_b1_sub hy').1).1)
      (hcc_an.mono fun y' hy' => (hr_a1_sub (hr_b1_sub hy').1).1)
      (fun y' hy' => (hr_a1_sub (hr_b1_sub hy').1).2.2)
    obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
    have hsub : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0' r_b1} := fun q hq => by
      refine ⟨hq.1, ?_⟩
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
    have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun q hq =>
      ⟨hq.1, by
        have hb := (hr_a1_sub (hr_b1_sub (hsub hq).2).1).1
        have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
          rw [← hL, map_sub, hL, hL]
        rw [← h2, h4c2_norm_p9ToH2]; simpa only [Metric.mem_ball, dist_eq_norm] using hb⟩
    intro q hq
    refine (h1 q (hsub hq)).congr ?_
    filter_upwards [(h4c2_isOpen_h2ConicTube _ _).mem_nhds hq] with z hz
    exact (hOp_eq_tube z (hsub0 hz)).symm
  have hΦInv_op_an : AnalyticOnNhd ℂ ΦInv_op (h2ConicTube (p9ToH2Pt y0) r_b2) := by
    have hc_inv_an : AnalyticOnNhd ℂ (fun y => (c_c (ΦInv_c y))⁻¹) (Metric.ball y0 r_b2) := fun y hy =>
      ((hcc_an _ (hr_a1_sub (hr_b2_sub hy).2).1).comp (f := ΦInv_c)
        (hΦInvc_an y (hr_a2_sub (hr_b2_sub hy).1).1)).inv (hr_a1_sub (hr_b2_sub hy).2).2.2
    have hc_inv_ne : ∀ y ∈ Metric.ball y0 r_b2, (c_c (ΦInv_c y))⁻¹ ≠ 0 := fun y hy =>
      inv_ne_zero (hr_a1_sub (hr_b2_sub hy).2).2.2
    have h1 := h4c2_f1ContactSymplect_analytic hC2a Metric.isOpen_ball
      (hΦInvc_an.mono fun y hy => (hr_a2_sub (hr_b2_sub hy).1).1) hc_inv_an hc_inv_ne
    obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
    refine h1.mono fun q hq => ⟨hq.1, ?_⟩
    have h2 : p9ToH2Pt (f1PhaseToContact q - y0) = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0 := by
      rw [← hL, map_sub, hL, hL]
    rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
  -- Bijection identities for opCompPhaseMap and ΦInv_op on tubes
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  have hOp_maps_b : Set.MapsTo (opCompPhaseMap O1 h i j)
      (h2ConicTube (p9ToH2Pt y0') r_b1) (h2ConicTube (p9ToH2Pt y0) r_b2) := fun q hq => by
    have hqb : f1PhaseToContact q ∈ Metric.ball y0' r_b1 := by
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
    have hne : (c_c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hr_a1_sub (hr_b1_sub hqb).1).2.2) hq.1
    have hOp_q : opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q := by
      simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
    rw [hOp_q]
    refine ⟨hne, ?_⟩
    rw [f1ContactSymplect, h4c2_f1PhaseToContact_contactToPhase _ hne]
    have h2 : p9ToH2Pt (Φ_c (f1PhaseToContact q) - y0) =
        p9ToH2Pt (Φ_c (f1PhaseToContact q)) - p9ToH2Pt y0 := by rw [← hL, map_sub, hL, hL]
    rw [← h2, h4c2_norm_p9ToH2]
    have h3 : Φ_c (f1PhaseToContact q) ∈ Metric.ball y0 r_b2 := (hr_b1_sub hqb).2
    simpa only [Metric.mem_ball, dist_eq_norm] using h3
  have hOp_lr : ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r_b1,
      ΦInv_op (opCompPhaseMap O1 h i j q) = q := fun q hq => by
    have hqb : f1PhaseToContact q ∈ Metric.ball y0' r_b1 := by
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
    have hcne := (hr_a1_sub (hr_b1_sub hqb).1).2.2
    have hlr : ΦInv_c (Φ_c (f1PhaseToContact q)) = f1PhaseToContact q := (hr_a1_sub (hr_b1_sub hqb).1).2.1
    have hOp_q : opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q := by
      simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
    rw [hOp_q]
    dsimp only [ΦInv_op, f1ContactSymplect]
    rw [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcne) hq.1), hlr]
    simp only [inv_inv]
    change f1ContactToPhase (f1PhaseToContact q)
      (c_c (f1PhaseToContact q) * ((c_c (f1PhaseToContact q))⁻¹ * q.2 0)) = q
    have hmul : c_c (f1PhaseToContact q) * ((c_c (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 :=
      mul_inv_cancel_left₀ hcne _
    rw [hmul]
    exact h4c2_f1ContactToPhase_phaseToContact hq.1
  have hOp_rl : ∀ z ∈ h2ConicTube (p9ToH2Pt y0) r_b2,
      opCompPhaseMap O1 h i j (ΦInv_op z) = z := fun z hz => by
    have hzb : f1PhaseToContact z ∈ Metric.ball y0 r_b2 := by
      have h2 : p9ToH2Pt (f1PhaseToContact z - y0) = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0 := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
    have hcne := (hr_a1_sub (hr_b2_sub hzb).2).2.2
    have hrl : Φ_c (ΦInv_c (f1PhaseToContact z)) = f1PhaseToContact z := (hr_a2_sub (hr_b2_sub hzb).1).2
    have hOp_q : opCompPhaseMap O1 h i j (ΦInv_op z) = f1ContactSymplect Φ_c c_c (ΦInv_op z) := by
      simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
    rw [hOp_q]
    dsimp only [ΦInv_op, f1ContactSymplect]
    have hne : ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0 ≠ 0 := by
      rw [inv_inv]; exact mul_ne_zero hcne hz.1
    rw [h4c2_f1PhaseToContact_contactToPhase _ hne, hrl]
    change f1ContactToPhase (f1PhaseToContact z)
      ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹ * (((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0)) = z
    simp only [inv_inv]
    have hmul : (c_c (ΦInv_c (f1PhaseToContact z)))⁻¹ * (c_c (ΦInv_c (f1PhaseToContact z)) * z.2 0) = z.2 0 :=
      inv_mul_cancel_left₀ hcne _
    rw [hmul]
    exact h4c2_f1ContactToPhase_phaseToContact hz.1
  -- Pull back tubes into h3Tube V1 and h3Tube V2
  have hΦ_comp_0 : opCompPhaseMap O1 h i j (phi2 pt2_0) ∈ U1 := by
    have hu0 : h.unit i j y0 ≠ 0 := (hunit_c i y0 j hy0_V hcoord_fwd0.1).1
    have h1 : opCompPhaseMap O1 h i j (phi2 pt2_0) =
        f1ContactToPhase y0 (h.unit i j y0 * t2_0) := by
      rw [hphi2_0_eq, opCompPhaseMap, h4c2_f1PhaseToContact_contactToPhase y0' ht2_0]
      change f1ContactToPhase (Φ_c y0') (h.unit i j (Φ_c y0') * t2_0) = _
      rw [hcoord_inv0.2]
    rw [h1]
    have hsc := hU1c _ (hphi1_maps hpt1_0_T) (h.unit i j y0 * t2_0 * t1_0⁻¹)
      (mul_ne_zero (mul_ne_zero hu0 ht2_0) (inv_ne_zero ht1_0))
    rw [hphi1_0_eq, h4c2_f1ContactToPhase_smul] at hsc
    have hm : h.unit i j y0 * t2_0 * t1_0⁻¹ * t1_0 = h.unit i j y0 * t2_0 := by field_simp [ht1_0]
    rwa [hm] at hsc
  have hphi1_0_tube : phi1 pt1_0 ∈ h2ConicTube (p9ToH2Pt y0) r_b2 := by
    rw [hphi1_0_eq]
    refine ⟨ht1_0, ?_⟩
    rw [h4c2_f1PhaseToContact_contactToPhase y0 ht1_0, sub_self, norm_zero]; exact hr_b2
  have hphi2_0_tube : phi2 pt2_0 ∈ h2ConicTube (p9ToH2Pt y0') r_b1 := by
    rw [hphi2_0_eq]
    refine ⟨ht2_0, ?_⟩
    rw [h4c2_f1PhaseToContact_contactToPhase y0' ht2_0, sub_self, norm_zero]; exact hr_b1
  -- Open neighborhood of pt1_0 in h3Tube V1 mapped into U1 ∩ h2ConicTube y0 r_b2 ∩ ΦInv_op⁻¹' U2
  have hS1_open : IsOpen (h3Tube V1 rZ1 rTh1 ∩
      phi1 ⁻¹' (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2 ∩ ΦInv_op ⁻¹' U2)) := by
    have hT_open : IsOpen (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2 ∩ ΦInv_op ⁻¹' U2) := by
      have h1 : IsOpen (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2) :=
        hU1o.inter (h4c2_isOpen_h2ConicTube _ _)
      exact (hΦInv_op_an.continuousOn.mono Set.inter_subset_right).isOpen_inter_preimage h1 hU2o
    exact hphi1_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h3Tube hV1o rZ1 rTh1) hT_open
  have hpt1_0_S1 : pt1_0 ∈ h3Tube V1 rZ1 rTh1 ∩
      phi1 ⁻¹' (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2 ∩ ΦInv_op ⁻¹' U2) := by
    refine ⟨hpt1_0_T, ⟨hphi1_maps hpt1_0_T, hphi1_0_tube⟩, ?_⟩
    change ΦInv_op (phi1 pt1_0) ∈ U2
    have hu0 : h.unit i j y0 ≠ 0 := (hunit_c i y0 j hy0_V hcoord_fwd0.1).1
    have hsc : ΦInv_op (phi1 pt1_0) =
        f1ContactToPhase y0' ((h.unit i j y0)⁻¹ * t1_0) := by
      rw [hphi1_0_eq]
      dsimp only [ΦInv_op, f1ContactSymplect]
      rw [h4c2_f1PhaseToContact_contactToPhase y0 ht1_0, hcoord_fwd0.2]
      dsimp only [c_c]; rw [hcoord_inv0.2, inv_inv]; rfl
    rw [hsc]
    have h2 := hU2c _ (hphi2_maps hpt2_0_T) ((h.unit i j y0)⁻¹ * t1_0 * t2_0⁻¹)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hu0) ht1_0) (inv_ne_zero ht2_0))
    rw [hphi2_0_eq, h4c2_f1ContactToPhase_smul] at h2
    have hm : (h.unit i j y0)⁻¹ * t1_0 * t2_0⁻¹ * t2_0 = (h.unit i j y0)⁻¹ * t1_0 := by field_simp [ht2_0]
    rwa [hm] at h2
  obtain ⟨r_s0, hr_s0, hr_s0_sub⟩ := Metric.isOpen_iff.mp hS1_open pt1_0 hpt1_0_S1
  obtain ⟨r_v1, hr_v1, hr_v1_sub⟩ := Metric.isOpen_iff.mp hV1o (![q0.1, q0.2] : H3ModQ) hq0V1
  let r_sa : ℝ := min (min r_s0 r_v1) (min rZ1 rTh1)
  have hr_sa : 0 < r_sa := by positivity
  have hTsa_sub : h3Tube (Metric.ball (![q0.1, q0.2] : H3ModQ) r_sa) r_sa r_sa ⊆
      h3Tube V1 rZ1 rTh1 ∩ phi1 ⁻¹' (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2 ∩ ΦInv_op ⁻¹' U2) := by
    intro q hq
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt1_0 < r_s0 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_s0]
        intro k; fin_cases k
        · simpa [pt1_0] using hq.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 0).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt1_0] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 1).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt1_0] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · rw [dist_eq_norm, pi_norm_lt_iff hr_s0]
        intro k; fin_cases k
        · simp [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_s0]
        · simpa [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · simpa [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h1 := hr_s0_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hphi1_hom _ h1.1 (q.2 0) hq.1
    rw [hEq] at hhom
    refine ⟨⟨hq.1, hr_v1_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq.2.1),
      hq.2.2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hq.2.2.2.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      hq.2.2.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩, ?_⟩
    change (phi1 q ∈ U1 ∧ phi1 q ∈ h2ConicTube (p9ToH2Pt y0) r_b2) ∧ ΦInv_op (phi1 q) ∈ U2
    rw [hhom]
    refine ⟨⟨hU1c _ h1.2.1.1 (q.2 0) hq.1, h4c2_isConic_h2ConicTube _ _ _ h1.2.1.2 (q.2 0) hq.1⟩, ?_⟩
    dsimp only [ΦInv_op]
    rw [h4c2_f1ContactSymplect_smul _ _ _ hq.1]
    exact hU2c _ h1.2.2 (q.2 0) hq.1
  -- Open neighborhood of pt2_0 mapped into h2ConicTube y0' r_b1 and via Φ_comp into T_sa
  let T_sa : Set F1PhasePt := h3Tube (Metric.ball (![q0.1, q0.2] : H3ModQ) r_sa) r_sa r_sa
  have hTsa_o : IsOpen T_sa := h4c2_isOpen_h3Tube Metric.isOpen_ball r_sa r_sa
  have hTsa_c : f1IsConic T_sa := h4c2_isConic_h3Tube _ r_sa r_sa
  let U_sa : Set F1PhasePt := U1 ∩ phi1Inv ⁻¹' T_sa
  have hUsa_o : IsOpen U_sa := hphi1Inv_an.continuousOn.isOpen_inter_preimage hU1o hTsa_o
  have hUsa_c : f1IsConic U_sa := fun z ⟨h1, h2⟩ c hc =>
    ⟨hU1c z h1 c hc, by change phi1Inv (z.1, c • z.2) ∈ T_sa; rw [hphi1Inv_hom z h1 c hc]; exact hTsa_c _ h2 c hc⟩
  have hS2_open : IsOpen (h3Tube V2 rZ2 rTh2 ∩
      phi2 ⁻¹' (h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' U_sa)) := by
    have h1 : IsOpen (h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' U_sa) :=
      hΦ_op_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h2ConicTube _ _) hUsa_o
    exact hphi2_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h3Tube hV2o rZ2 rTh2) h1
  have hpt2_0_S2 : pt2_0 ∈ h3Tube V2 rZ2 rTh2 ∩
      phi2 ⁻¹' (h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' U_sa) := by
    refine ⟨hpt2_0_T, hphi2_0_tube, hΦ_comp_0, ?_⟩
    change phi1Inv (opCompPhaseMap O1 h i j (phi2 pt2_0)) ∈ T_sa
    have hu0 : h.unit i j y0 ≠ 0 := (hunit_c i y0 j hy0_V hcoord_fwd0.1).1
    have hEq : opCompPhaseMap O1 h i j (phi2 pt2_0) =
        ((phi1 pt1_0).1, (h.unit i j y0 * t2_0 * t1_0⁻¹) • (phi1 pt1_0).2) := by
      rw [hphi2_0_eq, hphi1_0_eq, opCompPhaseMap, h4c2_f1PhaseToContact_contactToPhase y0' ht2_0,
        h4c2_f1ContactToPhase_smul]
      change f1ContactToPhase (Φ_c y0') (h.unit i j (Φ_c y0') * t2_0) = _
      rw [hcoord_inv0.2]
      have hm : h.unit i j y0 * t2_0 * t1_0⁻¹ * t1_0 = h.unit i j y0 * t2_0 := by field_simp [ht1_0]
      rw [hm]
    rw [hEq, hphi1Inv_hom _ (hphi1_maps hpt1_0_T) _ (mul_ne_zero (mul_ne_zero hu0 ht2_0) (inv_ne_zero ht1_0)),
      hphi1_l _ hpt1_0_T]
    exact hTsa_c pt1_0
      ⟨one_ne_zero, Metric.mem_ball_self hr_sa, by simp [pt1_0, hr_sa], by simp [pt1_0, hr_sa], by simp [pt1_0, hr_sa]⟩
      _ (mul_ne_zero (mul_ne_zero hu0 ht2_0) (inv_ne_zero ht1_0))
  obtain ⟨r_t0, hr_t0, hr_t0_sub⟩ := Metric.isOpen_iff.mp hS2_open pt2_0 hpt2_0_S2
  obtain ⟨r_v2, hr_v2, hr_v2_sub⟩ := Metric.isOpen_iff.mp hV2o (![q0'.1, q0'.2] : H3ModQ) hq0'V2
  -- Sequential sky patch lemma to ensure Φ_comp maps Λ_0 into Λ_0 near q0'
  obtain ⟨δ_sky, hδ_sky, hδ_sky_prop⟩ := h4c2_sky_seq_patch_near O1 0 i hAt1 hSky1.1 hSky1.2.1 hHol1 hIn1_0 hr_sa
  let gQ2 : ℂ × ℂ → P9Pt := fun q' => f1PhaseToContact (phi2 (![0, q'.1, q'.2], ![1, 0, 0]))
  have hQ2_v2_ev : ∀ᶠ q' in 𝓝 q0', (![q'.1, q'.2] : H3ModQ) ∈ V2 := by
    have hc : Continuous (fun q' : ℂ × ℂ => (![q'.1, q'.2] : H3ModQ)) :=
      continuous_pi fun k => by fin_cases k <;> [exact continuous_fst; exact continuous_snd]
    exact hc.continuousAt.eventually (hV2o.mem_nhds hq0'V2)
  have hQ2_eq_ev : ∀ᶠ q' in 𝓝 q0',
      AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 q') j ∧
      atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j = gQ2 q' := by
    filter_upwards [hQ2_v2_ev] with q' hq'
    have hIn : AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 q') j :=
      ((hStd2.2.1 j q' 1).mp (hV2_dom ![q'.1, q'.2] hq' 1 one_ne_zero)).2
    have hT : ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V2 rZ2 rTh2 ∩ h3Lambda0Set :=
      ⟨⟨one_ne_zero, by simpa [h3BaseQ] using hq', by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩,
        ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    obtain ⟨t', ht', heq⟩ := hphi2_lam ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt) hT
    refine ⟨hIn, ?_⟩
    change atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j = f1PhaseToContact (phi2 (![0, q'.1, q'.2], ![1, 0, 0]))
    have heq' : phi2 (![0, q'.1, q'.2], ![1, 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j) t' := heq
    rw [heq', h4c2_f1PhaseToContact_contactToPhase _ ht']
  have hgQ2_cont : ContinuousAt gQ2 q0' := by
    have hpt_c : Continuous (fun q' : ℂ × ℂ => ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt)) :=
      Continuous.prodMk
        (continuous_pi fun k => by fin_cases k <;> [exact continuous_const; exact continuous_fst; exact continuous_snd])
        continuous_const
    have hphi_c : ContinuousAt phi2 ((fun q' : ℂ × ℂ => ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt)) q0') :=
      (hphi2_an pt2_0 hpt2_0_T).continuousAt
    have hp2c_c : ContinuousAt f1PhaseToContact (phi2 pt2_0) :=
      h4c2_continuousOn_f1PhaseToContact.continuousAt
        (h4c2_isOpen_f1ConicSector.mem_nhds ((hUOp2o j).2.2 (hU2_sub (hphi2_maps hpt2_0_T))))
    exact ContinuousAt.comp (g := f1PhaseToContact)
      (f := phi2 ∘ fun q' : ℂ × ℂ => ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt))
      hp2c_c (ContinuousAt.comp (g := phi2)
        (f := fun q' : ℂ × ℂ => ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt))
        hphi_c (hpt_c.continuousAt (x := q0')))
  have hQ2_cont_y : ContinuousAt (fun q' : ℂ × ℂ => atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j) q0' :=
    hgQ2_cont.congr (hQ2_eq_ev.mono fun _ h => h.2.symm)
  have hQ2_cont : ContinuousAt (fun q' : ℂ × ℂ => Φ_c (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j)) q0' :=
    (hΦc_an y0' (Metric.mem_ball_self hr_op0)).continuousAt.comp
      (f := fun q' : ℂ × ℂ => atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j) hQ2_cont_y
  have hnear_all : ∀ᶠ q' in 𝓝 q0',
      AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 q') j ∧
      atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j ∈ Metric.ball y0' r_b1 ∧
      Φ_c (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j) ∈ Metric.ball y0 δ_sky ∧
      (∃ ab1 ab2 z, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 ab1 ab2 z) (O2.Q x2 τ.1 τ.2 q')) := by
    have h1 := hQ2_eq_ev.mono fun _ h => h.1
    have h2 := hQ2_cont_y.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_b1))
    have h3 := hQ2_cont.eventually (by
      change ∀ᶠ y : P9Pt in 𝓝 (Φ_c y0'), y ∈ Metric.ball y0 δ_sky
      rw [hcoord_inv0.2]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_sky))
    filter_upwards [h1, h2, h3, hnear] with q' hq1 hq2 hq3 hq4
    exact ⟨hq1, hq2, hq3, hq4⟩
  obtain ⟨r_sky, hr_sky, hr_sky_sub⟩ := Metric.mem_nhds_iff.mp hnear_all
  let r_ta : ℝ := min (min r_t0 r_v2) (min (min rZ2 rTh2) r_sky)
  have hr_ta : 0 < r_ta := by positivity
  let V_ta : Set H3ModQ := Metric.ball (![q0'.1, q0'.2] : H3ModQ) r_ta
  let T_ta : Set F1PhasePt := h3Tube V_ta r_ta r_ta
  have hTta_sub : T_ta ⊆ h3Tube V2 rZ2 rTh2 ∩
      phi2 ⁻¹' (h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' U_sa) := by
    intro q hq
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt2_0 < r_t0 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_t0]
        intro k; fin_cases k
        · simpa [pt2_0] using hq.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 0).trans_lt
            (by simpa [V_ta, Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 1).trans_lt
            (by simpa [V_ta, Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · rw [dist_eq_norm, pi_norm_lt_iff hr_t0]
        intro k; fin_cases k
        · simp [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_t0]
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h1 := hr_t0_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hphi2_hom _ h1.1 (q.2 0) hq.1
    rw [hEq] at hhom
    refine ⟨⟨hq.1, hr_v2_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq.2.1),
      hq.2.2.1.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hq.2.2.2.1.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hq.2.2.2.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩, ?_⟩
    change phi2 q ∈ h2ConicTube (p9ToH2Pt y0') r_b1 ∧ opCompPhaseMap O1 h i j (phi2 q) ∈ U_sa
    rw [hhom]
    have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
      refine ⟨hz.1, ?_⟩
      have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
      rw [← h2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
    refine ⟨h4c2_isConic_h2ConicTube _ _ _ h1.2.1 (q.2 0) hq.1, ?_⟩
    rw [hgood_hom _ (hTube_t_sub (hsub0 h1.2.1)).2 (q.2 0) hq.1]
    exact hUsa_c _ h1.2.2 (q.2 0) hq.1
  -- Analyticity and mutual inverse of Φ_comp, ΦInv_comp on T_ta and T_sa
  have hΦ_comp_an : AnalyticOnNhd ℂ Φ_comp T_ta := fun q hq => by
    have h1 := hTta_sub hq
    exact (hphi1Inv_an _ h1.2.2.1).comp (f := opCompPhaseMap O1 h i j ∘ phi2)
      ((hΦ_op_an _ h1.2.1).comp (f := phi2) (hphi2_an q h1.1))
  have hΦInv_comp_an : AnalyticOnNhd ℂ ΦInv_comp T_sa := fun q hq => by
    have h1 := hTsa_sub hq
    exact (hphi2Inv_an _ h1.2.2).comp (f := ΦInv_op ∘ phi1)
      ((hΦInv_op_an _ h1.2.1.2).comp (f := phi1) (hphi1_an q h1.1))
  have hΦ_comp_maps : Set.MapsTo Φ_comp T_ta T_sa := fun q hq => (hTta_sub hq).2.2.2
  have hΦ_comp_lr : ∀ q ∈ T_ta, ΦInv_comp (Φ_comp q) = q := fun q hq => by
    have h1 := hTta_sub hq
    dsimp only [ΦInv_comp, Φ_comp]
    rw [hphi1_r _ h1.2.2.1, hOp_lr _ h1.2.1, hphi2_l _ h1.1]
  have hΦ_comp_rl : ∀ z ∈ T_sa, Φ_comp (ΦInv_comp z) = z := fun z hz => by
    have h1 := hTsa_sub hz
    dsimp only [Φ_comp, ΦInv_comp]
    rw [hphi2_r _ h1.2.2, hOp_rl _ h1.2.1.2, hphi1_l _ h1.1]
  have hΦ_comp_hom : ∀ q ∈ T_ta, ∀ c : ℂ, c ≠ 0 →
      Φ_comp (q.1, c • q.2) = ((Φ_comp q).1, c • (Φ_comp q).2) := fun q hq c hc => by
    have h1 := hTta_sub hq
    have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
      refine ⟨hz.1, ?_⟩
      have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
      rw [← h2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
    dsimp only [Φ_comp]
    rw [hphi2_hom q h1.1 c hc, hgood_hom _ (hTube_t_sub (hsub0 h1.2.1)).2 c hc,
      hphi1Inv_hom _ h1.2.2.1 c hc]
  -- 1-form preservation of Φ_comp on T_ta
  have hΦ_comp_1f : ∀ q ∈ T_ta, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Φ_comp q).2 a * (fderiv ℂ Φ_comp q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a := by
    intro q hq v
    have h1 := hTta_sub hq
    have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
      refine ⟨hz.1, ?_⟩
      have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
      rw [← h2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
    have hphi1Inv_1f : ∀ z ∈ U1, ∀ w : F1PhasePt,
        ∑ a : Fin 3, (phi1Inv z).2 a * (fderiv ℂ phi1Inv z w).1 a = ∑ a : Fin 3, z.2 a * w.1 a := by
      intro z hz w
      have hfd : fderiv ℂ phi1 (phi1Inv z) (fderiv ℂ phi1Inv z w) = w := by
        have hcomp : HasFDerivAt (phi1 ∘ phi1Inv)
            ((fderiv ℂ phi1 (phi1Inv z)).comp (fderiv ℂ phi1Inv z)) z :=
          (hphi1_an _ (hphi1Inv_maps hz)).differentiableAt.hasFDerivAt.comp z
            (hphi1Inv_an z hz).differentiableAt.hasFDerivAt
        have hid : HasFDerivAt (phi1 ∘ phi1Inv) (ContinuousLinearMap.id ℂ F1PhasePt) z :=
          (hasFDerivAt_id z).congr_of_eventuallyEq (by
            filter_upwards [hU1o.mem_nhds hz] with u hu; exact hphi1_r u hu)
        exact congrFun (congrArg DFunLike.coe (hcomp.unique hid)) w
      have h1f := hphi1_1f (phi1Inv z) (hphi1Inv_maps hz) (fderiv ℂ phi1Inv z w)
      rw [hphi1_r z hz, hfd] at h1f
      exact h1f.symm
    have hOp_1f : ∀ z ∈ h2ConicTube (p9ToH2Pt y0') r_b1, ∀ w : F1PhasePt,
        ∑ a : Fin 3, (opCompPhaseMap O1 h i j z).2 a * (fderiv ℂ (opCompPhaseMap O1 h i j) z w).1 a =
          ∑ a : Fin 3, z.2 a * w.1 a := by
      intro z hz w
      have hEq : opCompPhaseMap O1 h i j = f1ContactSymplect Φ_c c_c := funext fun u => by
        simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
      have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
        have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
          rw [← hL, map_sub, hL, hL]
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
      have hdiff := (hΦ_op_an z hz).differentiableAt
      rw [hEq] at hdiff ⊢
      exact h4c2_f1ContactSymplect_1form Metric.isOpen_ball
        (hΦc_an.mono fun u hu => (hr_a1_sub (hr_b1_sub hu).1).1)
        (fun u hu => (hr_a1_sub (hr_b1_sub hu).1).2.2)
        (fun u hu => hΦc_cont u (hr_a1_sub (hr_b1_sub hu).1).1) hz.1 hzb hdiff w
    have hfd_comp : fderiv ℂ Φ_comp q v =
        fderiv ℂ phi1Inv (opCompPhaseMap O1 h i j (phi2 q))
          (fderiv ℂ (opCompPhaseMap O1 h i j) (phi2 q) (fderiv ℂ phi2 q v)) := by
      have hc1 := ((hΦ_op_an _ h1.2.1).differentiableAt.hasFDerivAt).comp q
        (hphi2_an q h1.1).differentiableAt.hasFDerivAt
      have hc2 := ((hphi1Inv_an _ h1.2.2.1).differentiableAt.hasFDerivAt).comp q hc1
      have hEq : Φ_comp = phi1Inv ∘ opCompPhaseMap O1 h i j ∘ phi2 := rfl
      rw [hEq, hc2.fderiv]; rfl
    rw [hfd_comp]
    exact (hphi1Inv_1f _ h1.2.2.1 _).trans ((hOp_1f _ h1.2.1 _).trans (hphi2_1f q h1.1 v))
  -- Define χ and lam directly from Φ_comp on h3Lambda0Set
  let χ : H3ModQ → H3ModQ := fun q => h3BaseQ (Φ_comp (![0, q 0, q 1], ![1, 0, 0]))
  let lam : H3ModQ → ℂ := fun q => (Φ_comp (![0, q 0, q 1], ![1, 0, 0])).2 0
  have hinc_an : ∀ q : H3ModQ, AnalyticAt ℂ (fun w : H3ModQ => ((![0, w 0, w 1], ![1, 0, 0]) : F1PhasePt)) q := by
    intro q
    refine h4c2_analyticAt_prodMk ?_ analyticAt_const
    refine AnalyticAt.pi (f := fun (k : Fin 3) (w : H3ModQ) => (![0, w 0, w 1] : F1Coord) k) (fun k => ?_)
    fin_cases k
    · change AnalyticAt ℂ (fun _ : H3ModQ => (0 : ℂ)) q; exact analyticAt_const
    · change AnalyticAt ℂ (fun w : H3ModQ => w 0) q; exact h4c2_an_q2 0 q
    · change AnalyticAt ℂ (fun w : H3ModQ => w 1) q; exact h4c2_an_q2 1 q
  have hbase_clm : ∃ L_b : F1PhasePt →L[ℂ] H3ModQ, ∀ pt : F1PhasePt, L_b pt = h3BaseQ pt := by
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := h3BaseQ
        map_add' := fun u v => funext fun k => by fin_cases k <;> rfl
        map_smul' := fun c u => funext fun k => by fin_cases k <;> rfl }, fun _ => rfl⟩
  obtain ⟨L_b, hL_b⟩ := hbase_clm
  have hinc_Tta : ∀ q ∈ V_ta, ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ T_ta := fun q hq => by
    have hq_eq : (![q 0, q 1] : H3ModQ) = q := funext fun k => by fin_cases k <;> rfl
    exact ⟨one_ne_zero, by change (![q 0, q 1] : H3ModQ) ∈ V_ta; rwa [hq_eq],
      by simp [hr_ta], by simp [hr_ta], by simp [hr_ta]⟩
  have hχ_an : AnalyticOnNhd ℂ χ V_ta := fun q hq => by
    have hcomp_q : AnalyticAt ℂ (fun w : H3ModQ => Φ_comp (![0, w 0, w 1], ![1, 0, 0])) q :=
      AnalyticAt.comp (g := Φ_comp) (f := fun w : H3ModQ => ((![0, w 0, w 1], ![1, 0, 0]) : F1PhasePt))
        (hΦ_comp_an _ (hinc_Tta q hq)) (hinc_an q)
    have hEq : χ = fun w => L_b (Φ_comp (![0, w 0, w 1], ![1, 0, 0])) := funext fun w => (hL_b _).symm
    rw [hEq]
    exact AnalyticAt.comp (g := L_b) (f := fun w : H3ModQ => Φ_comp (![0, w 0, w 1], ![1, 0, 0]))
      (L_b.analyticAt _) hcomp_q
  have hlam_an : AnalyticOnNhd ℂ lam V_ta := fun q hq => by
    have hcomp_q : AnalyticAt ℂ (fun w : H3ModQ => Φ_comp (![0, w 0, w 1], ![1, 0, 0])) q :=
      AnalyticAt.comp (g := Φ_comp) (f := fun w : H3ModQ => ((![0, w 0, w 1], ![1, 0, 0]) : F1PhasePt))
        (hΦ_comp_an _ (hinc_Tta q hq)) (hinc_an q)
    exact AnalyticAt.comp
      (g := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
      (f := fun w : H3ModQ => Φ_comp (![0, w 0, w 1], ![1, 0, 0]))
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _) hcomp_q
  -- Exact sky-matching and Λ_0-preservation on V_ta
  have hVta_sky : ∀ q ∈ V_ta,
      let q2' : ℂ × ℂ := (q 0, q 1)
      let q2 : ℂ × ℂ := (χ q 0, χ q 1)
      lam q ≠ 0 ∧ χ q ∈ Metric.ball (![q0.1, q0.2] : H3ModQ) r_sa ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 σ.1 σ.2 q2) (O2.Q x2 τ.1 τ.2 q2') ∧
      (q2', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j ∧
      (q2, (1 : ℂ)) ∈ opCompModDsrcV2 O1 O2 h i j ∧
      (∀ t : ℂ, t ≠ 0 →
        Φ_comp (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0])) := by
    intro q hq
    have hq_sky : (q 0, q 1) ∈ Metric.ball q0' r_sky := by
      have h1 : ‖q - ![q0'.1, q0'.2]‖ < r_ta := by simpa [V_ta, Metric.mem_ball, dist_eq_norm] using hq
      have h2 := h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [dist_eq_norm]
      exact ⟨(norm_le_pi_norm (q - ![q0'.1, q0'.2]) 0).trans_lt h2,
        (norm_le_pi_norm (q - ![q0'.1, q0'.2]) 1).trans_lt h2⟩
    obtain ⟨hIn2_q, hy'_b1, hy_dsky, ab1, ab2, z, hm_q⟩ := hr_sky_sub hq_sky
    let y' := atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 (q 0, q 1)) j
    let y := Φ_c y'
    have hq'_tube : f1ContactToPhase y' 1 ∈ h2ConicTube (p9ToH2Pt y0') r_op0 := by
      refine ⟨one_ne_zero, ?_⟩
      rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]
      have h2 : p9ToH2Pt (y' - y0') = p9ToH2Pt y' - p9ToH2Pt y0' := by rw [← hL, map_sub, hL, hL]
      rw [← h2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hy'_b1).1).1
    have hq'_good' := (hTube_t_sub hq'_tube).2
    have hy'_Vtgt : y' ∈ h.Vtgt j := by
      simpa only [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] using hq'_good'.1.2.1
    have hIn1_inv : AtlasInChart O1.OY (h.fInv (j, y')) i := by
      simpa only [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] using hq'_good'.1.2.2.1
    have hy_Vsrc : y ∈ h.Vsrc i := by
      simpa only [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] using hq'_good'.2
    have hInv_maps := (hbij _ _).mp hm_q
    have hsame_inv : AtlasSame O1.OY O1.phiY (h.fInv (j, y')) (O1.Q 0 ab1 ab2 z) := by
      rcases hInv_maps with ⟨p0, hp0s, hp0V, hfp0⟩
      have hsame2 : AtlasSame O2.OY O2.phiY (O2.Q x2 τ.1 τ.2 (q 0, q 1)) (j, y') := ⟨hIn2_q, rfl⟩
      have hs1 := h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hsame2) hp0s
      exact h4c2_atlasSame_trans hAt1 (hfInv.1 _ _ hy'_Vtgt hp0V hs1) hfp0
    have hsame_y : AtlasSame O1.OY O1.phiY (O1.Q 0 ab1 ab2 z) (i, y) :=
      h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hsame_inv) ⟨hIn1_inv, rfl⟩
    obtain ⟨q1, hq1_dist, hq1_p1p1⟩ := hδ_sky_prop ab1 ab2 z y hy_dsky hsame_y
    have hsame_q1 : AtlasSame O1.OY O1.phiY (O1.Q 0 σ.1 σ.2 q1) (i, y) :=
      h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 (hSky1.1 ab1 ab2 z σ.1 σ.2 q1 hq1_p1p1)) hsame_y
    have hIn1_q1 : AtlasInChart O1.OY (O1.Q 0 σ.1 σ.2 q1) i := hsame_q1.1
    have hy_eq_q1 : atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q1) i = y := hsame_q1.2
    have hm_q1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 σ.1 σ.2 q1) (O2.Q x2 τ.1 τ.2 (q 0, q 1)) := by
      rcases hm_q with ⟨p0, hp0s, hp0V, hfp0⟩
      exact ⟨p0, h4c2_atlasSame_trans hAt1
        (h4c2_atlasSame_symm hAt1 (hSky1.1 ab1 ab2 z σ.1 σ.2 q1 hq1_p1p1)) hp0s, hp0V, hfp0⟩
    have hq1_Vsa : (![q1.1, q1.2] : H3ModQ) ∈ Metric.ball (![q0.1, q0.2] : H3ModQ) r_sa := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr_sa]
      rw [Prod.dist_eq, max_lt_iff] at hq1_dist
      intro k; fin_cases k
      · change ‖q1.1 - q0.1‖ < r_sa; simpa only [dist_eq_norm] using hq1_dist.1
      · change ‖q1.2 - q0.2‖ < r_sa; simpa only [dist_eq_norm] using hq1_dist.2
    -- Compute Φ_comp (![0, q 0, q 1], ![1, 0, 0]) via hphi2_lam and hphi1_lam
    have hpt_Tta := hinc_Tta q hq
    have hpt_T2 := (hTta_sub hpt_Tta).1
    obtain ⟨t2, ht2, hphi2_q⟩ := hphi2_lam (![0, q 0, q 1], ![1, 0, 0]) ⟨hpt_T2, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hpt1_Tsa : ((![0, q1.1, q1.2], ![1, 0, 0]) : F1PhasePt) ∈ T_sa :=
      ⟨one_ne_zero, hq1_Vsa, by simp [hr_sa], by simp [hr_sa], by simp [hr_sa]⟩
    obtain ⟨t1, ht1, hphi1_q1⟩ := hphi1_lam (![0, q1.1, q1.2], ![1, 0, 0])
      ⟨(hTsa_sub hpt1_Tsa).1, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hu_ne : h.unit i j y ≠ 0 := by
      have hcc := (hr_a1_sub (hr_b1_sub hy'_b1).1).2.2
      exact fun h0 => hcc (by change (h.unit i j y)⁻¹ = 0; rw [h0, inv_zero])
    have hOp_eq_s : opCompPhaseMap O1 h i j (phi2 (![0, q 0, q 1], ![1, 0, 0])) =
        ((phi1 (![0, q1.1, q1.2], ![1, 0, 0])).1, (h.unit i j y * t2 * t1⁻¹) • (phi1 (![0, q1.1, q1.2], ![1, 0, 0])).2) := by
      rw [hphi2_q, hphi1_q1, opCompPhaseMap, h4c2_f1PhaseToContact_contactToPhase _ ht2,
        h4c2_f1ContactToPhase_smul]
      change f1ContactToPhase y (h.unit i j y * t2) =
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q1) i) (h.unit i j y * t2 * t1⁻¹ * t1)
      rw [hy_eq_q1]
      have hm : h.unit i j y * t2 * t1⁻¹ * t1 = h.unit i j y * t2 := by field_simp [ht1]
      rw [hm]
    have hΦ_val : Φ_comp (![0, q 0, q 1], ![1, 0, 0]) = (![0, q1.1, q1.2], ![h.unit i j y * t2 * t1⁻¹, 0, 0]) := by
      dsimp only [Φ_comp]
      rw [hOp_eq_s, hphi1Inv_hom _ (hphi1_maps (hTsa_sub hpt1_Tsa).1) _
        (mul_ne_zero (mul_ne_zero hu_ne ht2) (inv_ne_zero ht1)), hphi1_l _ (hTsa_sub hpt1_Tsa).1]
      refine Prod.ext rfl (funext fun k => by fin_cases k <;> simp)
    have hχ_eq : χ q = ![q1.1, q1.2] := by
      dsimp only [χ]; rw [hΦ_val]; funext k; fin_cases k <;> rfl
    have hlam_eq : lam q = h.unit i j y * t2 * t1⁻¹ := by
      dsimp only [lam]; rw [hΦ_val]; rfl
    have hq2_eq : (χ q 0, χ q 1) = q1 := by rw [hχ_eq]; rfl
    have hq'_dtgt : ((q 0, q 1), (1 : ℂ)) ∈ opCompModDtgt O1 O2 h i j := by
      refine ⟨(hStd2.2.1 j (q 0, q 1) 1).mpr ⟨one_ne_zero, hIn2_q⟩, hIn2_q, ?_⟩
      have hmem_t : phi2 (![0, q 0, q 1], ![1, 0, 0]) ∈ opCompDgood O1 O2 h i j := by
        have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
          refine ⟨hz.1, ?_⟩
          have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
            rw [← hL, map_sub, hL, hL]
          have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
            rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
          rw [← h2, h4c2_norm_p9ToH2]
          simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
        exact (hTube_t_sub (hsub0 (hTta_sub hpt_Tta).2.1)).2
      have hsc := hgood_c _ hmem_t t2⁻¹ (inv_ne_zero ht2)
      rw [hphi2_q, h4c2_f1ContactToPhase_smul, inv_mul_cancel₀ ht2] at hsc
      exact hsc.1
    have hq1_dsrc : (q1, (1 : ℂ)) ∈ opCompModDsrc O1 O2 h i j := by
      have hfwd_q := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hIn1_q1 (by rwa [hy_eq_q1]) hIn2_q hm_q1
      refine ⟨(hStd1.2.1 i q1 1).mpr ⟨one_ne_zero, hIn1_q1⟩, hIn1_q1, by rwa [hy_eq_q1], hfwd_q.1, ?_⟩
      rw [hfwd_q.2, hy_eq_q1]
      have hsc := hgood_c _ ⟨hq'_dtgt.2.2, by
        rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]; exact hy_Vsrc⟩
        (h.unit i j y)⁻¹ (inv_ne_zero hu_ne)
      rw [h4c2_f1ContactToPhase_smul] at hsc; exact hsc.1
    refine ⟨by rw [hlam_eq]; exact mul_ne_zero (mul_ne_zero hu_ne ht2) (inv_ne_zero ht1),
      by rw [hχ_eq]; exact hq1_Vsa,
      by rw [hq2_eq]; exact hm_q1,
      ⟨hq'_dtgt, q1, hq1_dsrc, hm_q1⟩,
      by rw [hq2_eq]; exact ⟨hq1_dsrc, (q 0, q 1), hq'_dtgt, hm_q1⟩,
      fun t ht => ?_⟩
    have hhom := hΦ_comp_hom (![0, q 0, q 1], ![1, 0, 0]) hpt_Tta t ht
    have hsc1 : ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt).2 = ![1, 0, 0] := rfl
    have hLhs : ((![0, q 0, q 1], t • ![1, 0, 0]) : F1PhasePt) = (![0, q 0, q 1], ![t, 0, 0]) :=
      Prod.ext rfl (funext fun k => by fin_cases k <;> simp)
    rw [hLhs, hΦ_val] at hhom
    rw [hhom, hχ_eq, hlam_eq]
    refine Prod.ext (funext fun k => by fin_cases k <;> rfl) (funext fun k => by fin_cases k <;> simp [mul_comm])
  -- Invert χ locally at q0'v using injectivity of fderiv ℂ Φ_comp pt2_0
  have hχ_0 : χ ![q0'.1, q0'.2] = ![q0.1, q0.2] := by
    have h1 := (hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).2.2.1
    have hinv1 := (hbij _ _).mp h1
    have hinv0 := (hbij _ _).mp hmaps0
    rcases hinv1 with ⟨p1, hp1s, hp1V, hfp1⟩
    rcases hinv0 with ⟨p0, hp0s, hp0V, hfp0⟩
    have hs_t : AtlasSame O2.OY O2.phiY p1 p0 :=
      h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp1s) hp0s
    have hs_s : AtlasSame O1.OY O1.phiY
        (O1.Q 0 σ.1 σ.2 (χ ![q0'.1, q0'.2] 0, χ ![q0'.1, q0'.2] 1)) (O1.Q 0 σ.1 σ.2 q0) :=
      h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp1)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p1 p0 hp1V hp0V hs_t) hfp0)
    have hp := h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hs_s)
    have hq_eq : (χ ![q0'.1, q0'.2] 0, χ ![q0'.1, q0'.2] 1) = q0 := by
      simpa [p1p1Coord, p1FactorCoord] using hp.2.2
    funext k; fin_cases k
    · exact congrArg Prod.fst hq_eq
    · exact congrArg Prod.snd hq_eq
  have hdχ_inj : Function.Injective (fderiv ℂ χ ![q0'.1, q0'.2]) := by
    let g : H3ModQ × ℂ → F1PhasePt := fun qt => (![0, qt.1 0, qt.1 1], ![qt.2, 0, 0])
    have hg_clm : ∃ Lg : H3ModQ × ℂ →L[ℂ] F1PhasePt, ∀ qt, Lg qt = g qt :=
      ⟨LinearMap.toContinuousLinearMap
        { toFun := g
          map_add' := fun u v => Prod.ext (funext fun k => by fin_cases k <;> simp [g])
            (funext fun k => by fin_cases k <;> simp [g])
          map_smul' := fun c u => Prod.ext (funext fun k => by fin_cases k <;> simp [g])
            (funext fun k => by fin_cases k <;> simp [g]) }, fun _ => rfl⟩
    obtain ⟨Lg, hLg⟩ := hg_clm
    have hpt2_Tta : pt2_0 ∈ T_ta := by
      simpa only [pt2_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
        hinc_Tta ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)
    have hΦ_inj : Function.Injective (fderiv ℂ Φ_comp pt2_0) := by
      have h1 : HasFDerivAt (ΦInv_comp ∘ Φ_comp)
          ((fderiv ℂ ΦInv_comp (Φ_comp pt2_0)).comp (fderiv ℂ Φ_comp pt2_0)) pt2_0 :=
        (hΦInv_comp_an _ (hΦ_comp_maps hpt2_Tta)).differentiableAt.hasFDerivAt.comp
          pt2_0 (hΦ_comp_an pt2_0 hpt2_Tta).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (ΦInv_comp ∘ Φ_comp) (ContinuousLinearMap.id ℂ F1PhasePt) pt2_0 :=
        (hasFDerivAt_id pt2_0).congr_of_eventuallyEq (by
          filter_upwards [(h4c2_isOpen_h3Tube Metric.isOpen_ball r_ta r_ta).mem_nhds hpt2_Tta] with u hu
          exact hΦ_comp_lr u hu)
      have hcomp := h1.unique h2
      intro v1 v2 hv
      have h3 := congrFun (congrArg DFunLike.coe hcomp) (v1 - v2)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub, hv, sub_self] at h3
      exact sub_eq_zero.mp h3.symm
    let p0 : H3ModQ × ℂ := (![q0'.1, q0'.2], 1)
    have hlam0_ne := (hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).1
    have hRHS_diff : HasFDerivAt (fun qt : H3ModQ × ℂ => g (χ qt.1, lam qt.1 * qt.2))
        (Lg.comp (ContinuousLinearMap.prod
          ((fderiv ℂ χ p0.1).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ))
          ((1 : ℂ) • ((fderiv ℂ lam p0.1).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ)) +
            lam p0.1 • (ContinuousLinearMap.snd ℂ H3ModQ ℂ)))) p0 := by
      have hχ_d := (hχ_an p0.1 (Metric.mem_ball_self hr_ta)).differentiableAt.hasFDerivAt.comp p0
        (ContinuousLinearMap.fst ℂ H3ModQ ℂ).hasFDerivAt
      have hlam_d := (hlam_an p0.1 (Metric.mem_ball_self hr_ta)).differentiableAt.hasFDerivAt.comp p0
        (ContinuousLinearMap.fst ℂ H3ModQ ℂ).hasFDerivAt
      have hmul_d : HasFDerivAt (fun qt : H3ModQ × ℂ => lam qt.1 * qt.2)
          (lam p0.1 • ContinuousLinearMap.snd ℂ H3ModQ ℂ +
            (1 : ℂ) • ((fderiv ℂ lam p0.1).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ))) p0 :=
        hlam_d.mul (ContinuousLinearMap.snd ℂ H3ModQ ℂ).hasFDerivAt
      rw [add_comm] at hmul_d
      have hEq : (fun qt : H3ModQ × ℂ => g (χ qt.1, lam qt.1 * qt.2)) =
          fun qt => Lg (χ qt.1, lam qt.1 * qt.2) := funext fun qt => (hLg _).symm
      rw [hEq]
      exact Lg.hasFDerivAt.comp p0 (hχ_d.prodMk hmul_d)
    have hLHS_diff : HasFDerivAt (fun qt : H3ModQ × ℂ => Φ_comp (g qt))
        ((fderiv ℂ Φ_comp pt2_0).comp Lg) p0 := by
      have hEq : (fun qt : H3ModQ × ℂ => Φ_comp (g qt)) = Φ_comp ∘ Lg := funext fun qt => by simp [hLg]
      have hLg_p0 : Lg p0 = pt2_0 := by
        rw [hLg]; exact Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl
      rw [hEq, ← hLg_p0]
      exact (hΦ_comp_an (Lg p0) (by rw [hLg_p0]; exact hpt2_Tta)).differentiableAt.hasFDerivAt.comp
        p0 Lg.hasFDerivAt
    have hEv : (fun qt : H3ModQ × ℂ => Φ_comp (g qt)) =ᶠ[𝓝 p0]
        fun qt => g (χ qt.1, lam qt.1 * qt.2) := by
      filter_upwards [(Metric.isOpen_ball.prod isOpen_ne).mem_nhds
        ⟨Metric.mem_ball_self hr_ta, one_ne_zero⟩] with qt ⟨hqt1, hqt2⟩
      exact (hVta_sky qt.1 hqt1).2.2.2.2.2 qt.2 hqt2
    have hDerEq := (hLHS_diff.congr_of_eventuallyEq hEv.symm).unique hRHS_diff
    intro v1 v2 hv
    have hv0 : fderiv ℂ χ p0.1 (v1 - v2) = 0 := by rw [map_sub, hv, sub_self]
    let dt : ℂ := -(lam p0.1)⁻¹ * (fderiv ℂ lam p0.1 (v1 - v2))
    have h0 := congrFun (congrArg DFunLike.coe hDerEq) (v1 - v2, dt)
    have h0' : fderiv ℂ Φ_comp pt2_0 (Lg (v1 - v2, dt)) =
        Lg (fderiv ℂ χ p0.1 (v1 - v2), (1 : ℂ) * fderiv ℂ lam p0.1 (v1 - v2) + lam p0.1 * dt) := h0
    rw [one_mul, hv0] at h0'
    have hdt0 : fderiv ℂ lam p0.1 (v1 - v2) + lam p0.1 * dt = 0 := by
      dsimp only [dt, p0]; field_simp [hlam0_ne]; ring
    rw [hdt0, show ((0 : H3ModQ), (0 : ℂ)) = 0 from rfl, map_zero] at h0'
    have hLg0 : Lg (v1 - v2, dt) = 0 := hΦ_inj (h0'.trans (map_zero _).symm)
    rw [hLg] at hLg0
    have hfst := congrArg Prod.fst hLg0
    have hv_sub : v1 - v2 = 0 := funext fun k => by
      fin_cases k
      · exact congrFun hfst 1
      · exact congrFun hfst 2
    exact sub_eq_zero.mp hv_sub
  -- Construct local analytic inverse χInv and analytic square root J of det Dχ
  let Lχ := fderiv ℂ χ ![q0'.1, q0'.2]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Lχ.toLinearMap) rfl).mp hdχ_inj
  let eχ : H3ModQ ≃L[ℂ] H3ModQ :=
    (LinearEquiv.ofBijective Lχ.toLinearMap ⟨hdχ_inj, hsurj⟩).toContinuousLinearEquiv
  have heχ_eq : (eχ : H3ModQ →L[ℂ] H3ModQ) = Lχ :=
    ContinuousLinearMap.ext fun v =>
      congrFun (LinearEquiv.coe_toContinuousLinearEquiv'
        (LinearEquiv.ofBijective Lχ.toLinearMap ⟨hdχ_inj, hsurj⟩)) v
  have hstrict : HasStrictFDerivAt χ (eχ : H3ModQ →L[ℂ] H3ModQ) ![q0'.1, q0'.2] := by
    rw [heχ_eq]; exact (hχ_an _ (Metric.mem_ball_self hr_ta)).hasStrictFDerivAt
  let chart := hstrict.toOpenPartialHomeomorph (f' := eχ) χ
  have hsrc0 : (![q0'.1, q0'.2] : H3ModQ) ∈ chart.source := hstrict.mem_toOpenPartialHomeomorph_source (f' := eχ)
  have htgt0 : (![q0.1, q0.2] : H3ModQ) ∈ chart.target := by rw [← hχ_0]; exact chart.map_source hsrc0
  have hχInv_an0 : AnalyticAt ℂ chart.symm ![q0.1, q0.2] := by
    rw [← hχ_0]; exact chart.analyticAt_symm' (i := eχ) hsrc0 (hχ_an _ (Metric.mem_ball_self hr_ta)) heχ_eq.symm
  -- Jacobian determinant det_χ
  let det_χ : H3ModQ → ℂ := fun q =>
    fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
    fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0]
  have hdet_an : AnalyticOnNhd ℂ det_χ V_ta := by
    have hχ0_an : AnalyticOnNhd ℂ (fun w => χ w 0) V_ta := fun q hq =>
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (f := χ) (hχ_an q hq)
    have hχ1_an : AnalyticOnNhd ℂ (fun w => χ w 1) V_ta := fun q hq =>
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (f := χ) (hχ_an q hq)
    have hd_ev : ∀ (f : H3ModQ → ℂ) (v : H3ModQ), AnalyticOnNhd ℂ f V_ta →
        AnalyticOnNhd ℂ (fun q => fderiv ℂ f q v) V_ta := fun f v hf q hq =>
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (f := fderiv ℂ f) (hf.fderiv q hq)
    exact ((hd_ev _ ![1, 0] hχ0_an).mul (hd_ev _ ![0, 1] hχ1_an)).sub
      ((hd_ev _ ![0, 1] hχ0_an).mul (hd_ev _ ![1, 0] hχ1_an))
  have hdet0_ne : det_χ ![q0'.1, q0'.2] ≠ 0 := by
    have hcomp_fd : ∀ (k : Fin 2) (v : H3ModQ),
        fderiv ℂ (fun w => χ w k) ![q0'.1, q0'.2] v = Lχ v k := fun k v => by
      have h1 := ((ContinuousLinearMap.proj (R := ℂ) k : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp
        ![q0'.1, q0'.2] (hχ_an _ (Metric.mem_ball_self hr_ta)).differentiableAt.hasFDerivAt).fderiv
      exact congrFun (congrArg DFunLike.coe h1) v
    let a := Lχ ![1, 0] 0; let b := Lχ ![0, 1] 0
    let c := Lχ ![1, 0] 1; let d := Lχ ![0, 1] 1
    have hdeq : det_χ ![q0'.1, q0'.2] = a * d - b * c := by
      simp only [det_χ, hcomp_fd, a, b, c, d]
    rw [hdeq]; intro h0
    have hlin : ∀ u : H3ModQ, Lχ u = u 0 • Lχ ![1, 0] + u 1 • Lχ ![0, 1] := fun u => by
      have hu : u = u 0 • (![1, 0] : H3ModQ) + u 1 • (![0, 1] : H3ModQ) :=
        funext fun k => by fin_cases k <;> simp
      conv_lhs => rw [hu]
      rw [map_add, map_smul, map_smul]
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · have hL10 : Lχ ![1, 0] = 0 := funext fun k => by fin_cases k <;> assumption
        have := hdχ_inj (hL10.trans (map_zero Lχ).symm)
        exact one_ne_zero (congrFun this 0)
      · have hLv : Lχ ![-d, c] = 0 := by
          rw [hlin ![-d, c]]; funext k; fin_cases k
          · change -d * a + c * b = 0; linear_combination -h0
          · change -d * c + c * d = 0; ring
        have := hdχ_inj (hLv.trans (map_zero Lχ).symm)
        exact hc (congrFun this 1)
    · have hLv : Lχ ![-b, a] = 0 := by
        rw [hlin ![-b, a]]; funext k; fin_cases k
        · change -b * a + a * b = 0; ring
        · change -b * c + a * d = 0; linear_combination h0
      have := hdχ_inj (hLv.trans (map_zero Lχ).symm)
      exact ha (congrFun this 1)
  let s0 : ℂ := Complex.exp (Complex.log (det_χ ![q0'.1, q0'.2]) / 2)
  have hs0_sq : s0 ^ 2 = det_χ ![q0'.1, q0'.2] := by
    dsimp only [s0]; rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log (det_χ ![q0'.1, q0'.2]) / 2) = Complex.log (det_χ ![q0'.1, q0'.2]) := by
      push_cast; ring
    rw [h2, Complex.exp_log hdet0_ne]
  have hs0_ne : s0 ≠ 0 := Complex.exp_ne_zero _
  let J : H3ModQ → ℂ := fun q => s0 * AnalyticSquareRoot.branch ((det_χ ![q0'.1, q0'.2])⁻¹ * det_χ q)
  have hJ_ev : ∀ᶠ q in 𝓝 (![q0'.1, q0'.2] : H3ModQ),
      (det_χ ![q0'.1, q0'.2])⁻¹ * det_χ q ∈ AnalyticSquareRoot.domain :=
    (((hdet_an _ (Metric.mem_ball_self hr_ta)).continuousAt.const_mul _).eventually (by
      change ∀ᶠ y in 𝓝 ((det_χ ![q0'.1, q0'.2])⁻¹ * det_χ ![q0'.1, q0'.2]), y ∈ AnalyticSquareRoot.domain
      rw [inv_mul_cancel₀ hdet0_ne]
      exact AnalyticSquareRoot.isOpen_domain.mem_nhds AnalyticSquareRoot.one_mem_domain))
  -- Choose final nested radii r_s and r_t
  have hEv_s : ∀ᶠ q in 𝓝 (![q0.1, q0.2] : H3ModQ),
      q ∈ Metric.ball ![q0.1, q0.2] r_sa ∧ q ∈ chart.target ∧
      AnalyticAt ℂ chart.symm q ∧ chart.symm q ∈ Metric.ball ![q0'.1, q0'.2] r_ta :=
    (show ∀ᶠ q in 𝓝 (![q0.1, q0.2] : H3ModQ), q ∈ Metric.ball ![q0.1, q0.2] r_sa from
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_sa)).and
      ((show ∀ᶠ q in 𝓝 (![q0.1, q0.2] : H3ModQ), q ∈ chart.target from
        chart.open_target.mem_nhds htgt0).and
        (hχInv_an0.eventually_analyticAt.and
          (hχInv_an0.continuousAt.eventually (by
            have h1 : chart.symm ![q0.1, q0.2] = ![q0'.1, q0'.2] := by
              rw [← hχ_0]; exact chart.left_inv hsrc0
            rw [h1]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_ta)))))
  obtain ⟨r_s, hr_s, hr_s_sub⟩ := Metric.mem_nhds_iff.mp hEv_s
  have hEv_t : ∀ᶠ q in 𝓝 (![q0'.1, q0'.2] : H3ModQ),
      q ∈ Metric.ball ![q0'.1, q0'.2] r_ta ∧ q ∈ chart.source ∧
      (det_χ ![q0'.1, q0'.2])⁻¹ * det_χ q ∈ AnalyticSquareRoot.domain ∧
      χ q ∈ Metric.ball ![q0.1, q0.2] r_s :=
    (show ∀ᶠ q in 𝓝 (![q0'.1, q0'.2] : H3ModQ), q ∈ Metric.ball ![q0'.1, q0'.2] r_ta from
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_ta)).and
      ((show ∀ᶠ q in 𝓝 (![q0'.1, q0'.2] : H3ModQ), q ∈ chart.source from
        chart.open_source.mem_nhds hsrc0).and
        (hJ_ev.and ((hχ_an _ (Metric.mem_ball_self hr_ta)).continuousAt.eventually
          (by rw [hχ_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_s)))))
  obtain ⟨r_t, hr_t, hr_t_sub⟩ := Metric.mem_nhds_iff.mp hEv_t
  -- Also ensure Φ_comp(h3Tube V_t rZ_t rTh_t) ⊆ h3Tube V_s r_s r_s and ΦInv_op maps U_s_loc into U_t_loc!
  let V_s : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s
  let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
  have hVs_sub_sa : V_s ⊆ Metric.ball ![q0.1, q0.2] r_sa := fun q hq => (hr_s_sub hq).1
  have hVt_sub_ta : V_t ⊆ V_ta := fun q hq => (hr_t_sub hq).1
  have hn10 : ‖(![1, 0] : H3ModQ)‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; fin_cases k <;> simp
    · simpa using norm_le_pi_norm (![1, 0] : H3ModQ) 0
  have hr_s_le : r_s ≤ r_sa := by
    by_contra hlt; push Not at hlt
    have hmem : (![q0.1, q0.2] : H3ModQ) + (r_sa : ℂ) • (![1, 0] : H3ModQ) ∈ V_s := by
      simp only [V_s, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr_sa.le]
      rw [hn10, mul_one]; exact hlt
    have h2 := hVs_sub_sa hmem
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr_sa.le] at h2
    rw [hn10, mul_one] at h2; exact lt_irrefl _ h2
  have hr_t_le : r_t ≤ r_ta := by
    by_contra hlt; push Not at hlt
    have hmem : (![q0'.1, q0'.2] : H3ModQ) + (r_ta : ℂ) • (![1, 0] : H3ModQ) ∈ V_t := by
      simp only [V_t, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr_ta.le]
      rw [hn10, mul_one]; exact hlt
    have h2 := hVt_sub_ta hmem
    simp only [V_ta, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr_ta.le] at h2
    rw [hn10, mul_one] at h2; exact lt_irrefl _ h2
  -- Shrink r_t' ≤ r_t and rZ_t' so Φ_comp(h3Tube (ball q0' r_t') rZ_t' rZ_t') ⊆ h3Tube V_s r_s r_s
  let T_s_fin : Set F1PhasePt := h3Tube V_s r_s r_s
  have hTs_fin_o : IsOpen T_s_fin := h4c2_isOpen_h3Tube Metric.isOpen_ball r_s r_s
  have hTs_fin_c : f1IsConic T_s_fin := h4c2_isConic_h3Tube V_s r_s r_s
  have hPre_fin_o : IsOpen (T_ta ∩ Φ_comp ⁻¹' T_s_fin) :=
    hΦ_comp_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h3Tube Metric.isOpen_ball r_ta r_ta) hTs_fin_o
  have hpt2_fin : pt2_0 ∈ T_ta ∩ Φ_comp ⁻¹' T_s_fin := by
    have hpt2_Tta : pt2_0 ∈ T_ta := by
      simpa only [pt2_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
        hinc_Tta ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)
    refine ⟨hpt2_Tta, ?_⟩
    change Φ_comp (![0, ![q0'.1, q0'.2] 0, ![q0'.1, q0'.2] 1], ![1, 0, 0]) ∈ T_s_fin
    have h1 := (hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).2.2.2.2.2 1 one_ne_zero
    rw [h1, hχ_0, mul_one]
    exact ⟨(hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).1, Metric.mem_ball_self hr_s,
      by simp [hr_s], by simp [hr_s], by simp [hr_s]⟩
  obtain ⟨r_fin0, hr_fin0, hr_fin0_sub⟩ := Metric.isOpen_iff.mp hPre_fin_o pt2_0 hpt2_fin
  let r_t' : ℝ := min r_t r_fin0
  have hr_t' : 0 < r_t' := lt_min hr_t hr_fin0
  let V_t' : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t'
  let T_t_fin : Set F1PhasePt := h3Tube V_t' r_t' r_t'
  have hVt'_sub_t : V_t' ⊆ V_t := Metric.ball_subset_ball (min_le_left _ _)
  have hTt_maps_Ts : Set.MapsTo Φ_comp T_t_fin T_s_fin := fun q hq => by
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt2_0 < r_fin0 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_fin0]
        intro k; fin_cases k
        · simpa [pt2_0] using hq.2.2.1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 0).trans_lt
            (by simpa [V_t', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 1).trans_lt
            (by simpa [V_t', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le (min_le_right _ _)
      · rw [dist_eq_norm, pi_norm_lt_iff hr_fin0]
        intro k; fin_cases k
        · simp [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_fin0]
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.1.trans_le (min_le_right _ _)
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.2.trans_le (min_le_right _ _)
    have h1 := hr_fin0_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hΦ_comp_hom _ h1.1 (q.2 0) hq.1
    rw [hEq] at hhom
    rw [hhom]; exact hTs_fin_c _ h1.2 (q.2 0) hq.1
  have hTt_sub_ta : T_t_fin ⊆ T_ta := fun q hq =>
    ⟨hq.1, hVt_sub_ta (hVt'_sub_t hq.2.1),
      hq.2.2.1.trans_le ((min_le_left _ _).trans hr_t_le),
      hq.2.2.2.1.trans_le ((min_le_left _ _).trans hr_t_le),
      hq.2.2.2.2.trans_le ((min_le_left _ _).trans hr_t_le)⟩
  have hTs_sub_sa : T_s_fin ⊆ T_sa := fun q hq =>
    ⟨hq.1, hVs_sub_sa hq.2.1, hq.2.2.1.trans_le hr_s_le,
      hq.2.2.2.1.trans_le hr_s_le, hq.2.2.2.2.trans_le hr_s_le⟩
  -- Define matched open conic U_s_loc and U_t_loc
  let U_t_loc : Set F1PhasePt := h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2)
  let U_s_loc : Set F1PhasePt := (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2) ∩ ΦInv_op ⁻¹' U_t_loc
  have hUt_loc_o : IsOpen U_t_loc :=
    hΦ_op_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h2ConicTube _ _) (hU1o.inter (h4c2_isOpen_h2ConicTube _ _))
  have hUs_loc_o : IsOpen U_s_loc :=
    (hΦInv_op_an.continuousOn.mono Set.inter_subset_right).isOpen_inter_preimage
      (hU1o.inter (h4c2_isOpen_h2ConicTube _ _)) hUt_loc_o
  have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
    refine ⟨hz.1, ?_⟩
    have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
      rw [← hL, map_sub, hL, hL]
    have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
    rw [← h2, h4c2_norm_p9ToH2]
    simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
  have hUt_loc_c : f1IsConic U_t_loc := fun q ⟨h1, h2⟩ c hc =>
    ⟨h4c2_isConic_h2ConicTube _ _ q h1 c hc, by
      change opCompPhaseMap O1 h i j (q.1, c • q.2) ∈ U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2
      rw [hgood_hom q (hTube_t_sub (hsub0 h1)).2 c hc]
      exact ⟨hU1c _ h2.1 c hc, h4c2_isConic_h2ConicTube _ _ _ h2.2 c hc⟩⟩
  have hUs_loc_c : f1IsConic U_s_loc := fun z ⟨h1, h2⟩ c hc =>
    ⟨⟨hU1c z h1.1 c hc, h4c2_isConic_h2ConicTube _ _ z h1.2 c hc⟩, by
      change ΦInv_op (z.1, c • z.2) ∈ U_t_loc
      dsimp only [ΦInv_op]; rw [h4c2_f1ContactSymplect_smul _ _ z hc]
      exact hUt_loc_c _ h2 c hc⟩
  -- Shrink r_s further so phi1(T_s_fin) ⊆ U_s_loc (at pt1_0, ΦInv_op(phi1 pt1_0) ∈ U_t_loc)
  have hpt1_Us : pt1_0 ∈ T_s_fin ∩ phi1 ⁻¹' U_s_loc := by
    refine ⟨⟨one_ne_zero, Metric.mem_ball_self hr_s, by simp [pt1_0, hr_s], by simp [pt1_0, hr_s], by simp [pt1_0, hr_s]⟩,
      ⟨hphi1_maps hpt1_0_T, hphi1_0_tube⟩, ?_⟩
    change ΦInv_op (phi1 pt1_0) ∈ U_t_loc
    have h1 : ΦInv_op (phi1 pt1_0) = f1ContactToPhase y0' ((h.unit i j y0)⁻¹ * t1_0) := by
      rw [hphi1_0_eq]; dsimp only [ΦInv_op, f1ContactSymplect]
      rw [h4c2_f1PhaseToContact_contactToPhase y0 ht1_0]
      change f1ContactToPhase (ΦInv_c y0) (((c_c (ΦInv_c y0))⁻¹)⁻¹ * t1_0) = _
      rw [hcoord_fwd0.2, inv_inv]
      dsimp only [c_c]; rw [hcoord_inv0.2]
    have hu0 : h.unit i j y0 ≠ 0 := (hunit_c i y0 j hy0_V hcoord_fwd0.1).1
    refine ⟨?_, ?_⟩
    · rw [h1]; refine ⟨mul_ne_zero (inv_ne_zero hu0) ht1_0, ?_⟩
      rw [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hu0) ht1_0), sub_self, norm_zero]
      exact hr_b1
    · change opCompPhaseMap O1 h i j (ΦInv_op (phi1 pt1_0)) ∈ U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2
      rw [hOp_rl _ hphi1_0_tube]; exact ⟨hphi1_maps hpt1_0_T, hphi1_0_tube⟩
  have hPre_s_o : IsOpen (T_s_fin ∩ phi1 ⁻¹' U_s_loc) :=
    (hphi1_an.continuousOn.mono (hTs_sub_sa.trans fun _ h => (hTsa_sub h).1)).isOpen_inter_preimage hTs_fin_o hUs_loc_o
  obtain ⟨r_s_u, hr_s_u, hr_s_u_sub⟩ := Metric.isOpen_iff.mp hPre_s_o pt1_0 hpt1_Us
  let rZ_s' : ℝ := min r_s r_s_u
  have hrZ_s' : 0 < rZ_s' := lt_min hr_s hr_s_u
  -- Also shrink r_t'' so χ(V_t'') ⊆ ball q0 rZ_s' and Φ_comp(h3Tube V_t'' r_t'' r_t'') ⊆ h3Tube (ball q0 rZ_s') rZ_s' rZ_s'
  let V_s' : Set H3ModQ := Metric.ball ![q0.1, q0.2] rZ_s'
  let T_s' : Set F1PhasePt := h3Tube V_s' rZ_s' rZ_s'
  have hTs'_maps_Us : Set.MapsTo phi1 T_s' U_s_loc := fun q hq => by
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt1_0 < r_s_u := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_s_u]
        intro k; fin_cases k
        · simpa [pt1_0] using hq.2.2.1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 0).trans_lt
            (by simpa [V_s', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt1_0] using h1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 1).trans_lt
            (by simpa [V_s', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt1_0] using h1.trans_le (min_le_right _ _)
      · rw [dist_eq_norm, pi_norm_lt_iff hr_s_u]
        intro k; fin_cases k
        · simp [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_s_u]
        · simpa [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.1.trans_le (min_le_right _ _)
        · simpa [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.2.trans_le (min_le_right _ _)
    have h1 := hr_s_u_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hphi1_hom _ (hTsa_sub (hTs_sub_sa h1.1)).1 (q.2 0) hq.1
    rw [hEq] at hhom; rw [hhom]; exact hUs_loc_c _ h1.2 (q.2 0) hq.1
  have hPre_t2_o : IsOpen (T_t_fin ∩ Φ_comp ⁻¹' T_s') :=
    (hΦ_comp_an.continuousOn.mono hTt_sub_ta).isOpen_inter_preimage
      (h4c2_isOpen_h3Tube Metric.isOpen_ball r_t' r_t') (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s' rZ_s')
  have hpt2_t2 : pt2_0 ∈ T_t_fin ∩ Φ_comp ⁻¹' T_s' := by
    refine ⟨⟨one_ne_zero, Metric.mem_ball_self hr_t', by simp [pt2_0, hr_t'], by simp [pt2_0, hr_t'], by simp [pt2_0, hr_t']⟩, ?_⟩
    change Φ_comp (![0, ![q0'.1, q0'.2] 0, ![q0'.1, q0'.2] 1], ![1, 0, 0]) ∈ T_s'
    have h1 := (hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).2.2.2.2.2 1 one_ne_zero
    rw [h1, hχ_0, mul_one]
    exact ⟨(hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).1, Metric.mem_ball_self hrZ_s',
      by simp [hrZ_s'], by simp [hrZ_s'], by simp [hrZ_s']⟩
  obtain ⟨r_t_u, hr_t_u, hr_t_u_sub⟩ := Metric.isOpen_iff.mp hPre_t2_o pt2_0 hpt2_t2
  let r_t'' : ℝ := min r_t' r_t_u
  have hr_t'' : 0 < r_t'' := lt_min hr_t' hr_t_u
  let V_t'' : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t''
  let T_t'' : Set F1PhasePt := h3Tube V_t'' r_t'' r_t''
  have hVt''_sub_t : V_t'' ⊆ V_t := (Metric.ball_subset_ball (min_le_left _ _)).trans hVt'_sub_t
  have hTt''_sub_ta : T_t'' ⊆ T_ta := fun q hq =>
    hTt_sub_ta ⟨hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2.1,
      hq.2.2.1.trans_le (min_le_left _ _), hq.2.2.2.1.trans_le (min_le_left _ _),
      hq.2.2.2.2.trans_le (min_le_left _ _)⟩
  have hTs'_sub_sa : T_s' ⊆ T_sa := fun q hq =>
    hTs_sub_sa ⟨hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2.1,
      hq.2.2.1.trans_le (min_le_left _ _), hq.2.2.2.1.trans_le (min_le_left _ _),
      hq.2.2.2.2.trans_le (min_le_left _ _)⟩
  have hTt''_maps_Ts' : Set.MapsTo Φ_comp T_t'' T_s' := fun q hq => by
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt2_0 < r_t_u := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_t_u]
        intro k; fin_cases k
        · simpa [pt2_0] using hq.2.2.1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 0).trans_lt
            (by simpa [V_t'', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 1).trans_lt
            (by simpa [V_t'', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le (min_le_right _ _)
      · rw [dist_eq_norm, pi_norm_lt_iff hr_t_u]
        intro k; fin_cases k
        · simp [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_t_u]
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.1.trans_le (min_le_right _ _)
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.2.trans_le (min_le_right _ _)
    have h1 := hr_t_u_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hΦ_comp_hom _ (hTt_sub_ta h1.1) (q.2 0) hq.1
    rw [hEq] at hhom; rw [hhom]
    exact h4c2_isConic_h3Tube V_s' rZ_s' rZ_s' _ h1.2 (q.2 0) hq.1
  refine ⟨rZ_s', r_t'', rZ_s', rZ_s', r_t'', r_t'', U_s_loc, U_t_loc, χ, chart.symm, lam, J,
    hrZ_s', hr_t'',
    hrZ_s', ((min_le_left _ _).trans hr_s_le).trans ((min_le_right _ _).trans (min_le_left _ _)),
    hrZ_s', ((min_le_left _ _).trans hr_s_le).trans ((min_le_right _ _).trans (min_le_right _ _)),
    hr_t'', ((min_le_left _ _).trans ((min_le_left _ _).trans hr_t_le)).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
    hr_t'', ((min_le_left _ _).trans ((min_le_left _ _).trans hr_t_le)).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hVs_sub_sa.trans ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_v1_sub)),
    hVt''_sub_t.trans (hVt_sub_ta.trans ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_v2_sub)),
    hUs_loc_o, hUs_loc_c, Set.inter_subset_left.trans Set.inter_subset_left,
    hUt_loc_o, hUt_loc_c, Set.inter_subset_left.trans (hsub0.trans hTube_t_sub),
    hTs'_maps_Us,
    fun q hq => ⟨(hTta_sub (hTt''_sub_ta hq)).2.1, (hTta_sub (hTt''_sub_ta hq)).2.2.1, hOp_maps_b (hTta_sub (hTt''_sub_ta hq)).2.1⟩,
    fun q hq => ⟨hq.2, by change ΦInv_op (opCompPhaseMap O1 h i j q) ∈ U_t_loc; rw [hOp_lr q hq.1]; exact hq⟩,
    fun _ hz => hz.2,
    fun q hq => hOp_lr q hq.1,
    fun z hz => hOp_rl z hz.1.2,
    hΦ_comp_an.mono hTt''_sub_ta,
    hΦInv_comp_an.mono hTs'_sub_sa,
    hχ_an.mono (hVt''_sub_t.trans hVt_sub_ta),
    fun q hq => (hr_s_sub (Metric.ball_subset_ball (min_le_left _ _) hq)).2.2.1,
    hlam_an.mono (hVt''_sub_t.trans hVt_sub_ta),
    fun q hq =>
      analyticAt_const.mul ((AnalyticSquareRoot.analyticAt_branch (hr_t_sub (hVt''_sub_t hq)).2.2.1).comp
        (f := fun w => (det_χ ![q0'.1, q0'.2])⁻¹ * det_χ w)
        (analyticAt_const.mul (hdet_an q (hVt_sub_ta (hVt''_sub_t hq))))),
    fun q hq => ?_,
    fun q hq => ?_,
    hTt''_maps_Ts',
    fun pt hpt => hΦ_comp_lr pt (hTt''_sub_ta hpt),
    fun pt hpt => hΦ_comp_rl pt (hTs'_sub_sa hpt),
    fun pt hpt c hc => hΦ_comp_hom pt (hTt''_sub_ta hpt) c hc,
    fun pt hpt v => hΦ_comp_1f pt (hTt''_sub_ta hpt) v,
    fun q hq t ht => (hVta_sky q (hVt_sub_ta (hVt''_sub_t hq))).2.2.2.2.2 t ht⟩
  · have hsky := hVta_sky q (hVt_sub_ta (hVt''_sub_t hq))
    have hq_t := hr_t_sub (hVt''_sub_t hq)
    have hχ_mem : χ q ∈ V_s' := by
      have h1 := hTt''_maps_Ts' (show ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ T_t'' from
        ⟨one_ne_zero, by change ![q 0, q 1] ∈ V_t''; convert hq using 1; funext k; fin_cases k <;> rfl,
          by simp [hr_t''], by simp [hr_t''], by simp [hr_t'']⟩)
      have h2 := hsky.2.2.2.2.2 1 one_ne_zero
      rw [h2] at h1
      convert h1.2.1 using 1; funext k; fin_cases k <;> rfl
    have hJ_sq : (J q) ^ 2 = det_χ q := by
      dsimp only [J]
      rw [mul_pow, hs0_sq, sq, AnalyticSquareRoot.branch_mul_branch hq_t.2.2.1]
      exact mul_inv_cancel_left₀ hdet0_ne _
    exact ⟨hχ_mem, chart.left_inv hq_t.2.1, hsky.1,
      mul_ne_zero hs0_ne (AnalyticSquareRoot.branch_ne_zero hq_t.2.2.1),
      hJ_sq, hsky.2.2.2.1, hsky.2.2.2.2.1, hsky.2.2.1⟩
  · have hqs := hr_s_sub (Metric.ball_subset_ball (min_le_left _ _) hq)
    exact ⟨hr_v2_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hqs.2.2.2),
      chart.right_inv hqs.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
