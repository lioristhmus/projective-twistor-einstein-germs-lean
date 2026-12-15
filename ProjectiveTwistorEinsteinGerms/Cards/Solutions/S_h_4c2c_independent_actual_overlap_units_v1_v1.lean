module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_actual_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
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
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticSquareRoot
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5a_physical_triple_liouville_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat
open scoped Topology BigOperators Matrix

/-- The two specified physical phase legs on the actual triple overlap and
their common middle domain, with preservation of the Liouville form. -/
private def T_h_4c2c_independent_actual_triple_liouville_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k →
    ∀ (i1 i2 i3 : ι) (j1 j2 j3 : κ),
      let W := opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3
      let V := opCompDtgt O1 O2 h i3 j3
      let χ := f1ContactSymplect (O2.phiY j1 j3) (O2.cY j1 j3)
      let Ψ := opCompPhaseMap O1 h i3 j3
      let Φ := Ψ ∘ χ
      IsOpen W ∧ f1IsConic W ∧ W ⊆ f1ConicSector ∧
      IsOpen V ∧ f1IsConic V ∧ Set.MapsTo χ W V ∧ Set.MapsTo Ψ V (O1.UOp i3) ∧
      (∀ q ∈ W, DifferentiableAt ℂ χ q) ∧ AnalyticOnNhd ℂ Ψ V ∧
      (∀ q ∈ W, ∀ v : F1PhasePt,
        ∑ i : Fin 3, (χ q).2 i * (fderiv ℂ χ q v).1 i = ∑ i : Fin 3, q.2 i * v.1 i) ∧
      (∀ q ∈ V, ∀ v : F1PhasePt,
        ∑ i : Fin 3, (Ψ q).2 i * (fderiv ℂ Ψ q v).1 i = ∑ i : Fin 3, q.2 i * v.1 i) ∧
      (∀ q ∈ W, ∀ v : F1PhasePt,
        ∑ i : Fin 3, (Φ q).2 i * fderiv ℂ (fun z => (Φ z).1 i) q v = ∑ i : Fin 3, q.2 i * v.1 i)

private theorem h4c2_analyticAt_prodMk_triplePhase {E F G : Type*}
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

private lemma h4c2_h2ToP9_p9ToH2_triplePhase (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4c2_p9ToH2_h2ToP9_triplePhase (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4c2_p9ToH2_linear_triplePhase :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2_triplePhase
      right_inv := h4c2_p9ToH2_h2ToP9_triplePhase
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private lemma h4c2_norm_p9ToH2_triplePhase (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private theorem h4c2_f1PhaseToContact_contactToPhase_triplePhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact_triplePhase {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul_triplePhase (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_triplePhase (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_f1ContactSymplect_smul_triplePhase (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul_triplePhase _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul_triplePhase]
  congr 1; ring

private lemma h4c2_continuousOn_f1PhaseToContact_triplePhase :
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

private lemma h4c2_continuous_f1ContactToPhase_triplePhase :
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

private lemma h4c2_an_fst_triplePhase (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_snd_triplePhase (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_pair_fst_triplePhase (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private lemma h4c2_an_pair_snd_triplePhase (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private lemma h4c2_analyticAt_f1PhaseToContact_triplePhase {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst_triplePhase 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst_triplePhase 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd_triplePhase 1 q).fun_div (h4c2_an_snd_triplePhase 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd_triplePhase 2 q).fun_div (h4c2_an_snd_triplePhase 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst_triplePhase 2 q

private lemma h4c2_analyticAt_c2p_triplePhase (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk_triplePhase ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst_triplePhase 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst_triplePhase 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst_triplePhase 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd_triplePhase p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd_triplePhase p).fun_mul (h4c2_an_pair_fst_triplePhase 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd_triplePhase p).fun_mul (h4c2_an_pair_fst_triplePhase 3 p)

private lemma h4c2_atlasSame_refl_triplePhase {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private theorem h4c2_atlasSame_symm_triplePhase {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans_triplePhase {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same_triplePhase {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans_triplePhase hAt (h4c2_atlasSame_symm_triplePhase hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma h4c2_atlasSame_coord_triplePhase {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (hj : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private theorem h4c2_atlasMapsTo_coord_triplePhase {ι κ : Type}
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
    h4c2_atlasSame_trans_triplePhase hAt1 (h4c2_atlasSame_symm_triplePhase hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans_triplePhase hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same_triplePhase hAt2 (h4c2_atlasSame_symm_triplePhase hAt2 hsame2) hj

private theorem h4c2_isOpen_atlasInChart_hol_triplePhase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
      (h4c2_atlasInChart_of_same_triplePhase hAt (h4c2_atlasSame_coord_triplePhase hk_x) hxj).1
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

private theorem h4c2_f1ContactSymplect_analytic_triplePhase (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc : AnalyticOnNhd ℂ c B)
    (hc_ne : ∀ y ∈ B, c y ≠ 0) :
    AnalyticOnNhd ℂ (f1ContactSymplect Φ c) {q ∈ f1ConicSector | f1PhaseToContact q ∈ B} := by
  intro q ⟨hq0, hqB⟩
  have hp2c_an : AnalyticAt ℂ f1PhaseToContact q := h4c2_analyticAt_f1PhaseToContact_triplePhase hq0
  have hΦ_an : AnalyticAt ℂ (Φ ∘ f1PhaseToContact) q :=
    (hΦ _ hqB).comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    (((hc _ hqB).inv (hc_ne _ hqB)).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (Φ (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p_triplePhase _
  have _ := hBo
  exact hc2p_an.comp
    (f := fun p => (Φ (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk_triplePhase hΦ_an ht_an)

private def opCompDgood_triplePhase {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private theorem h4c2_opComp_good_props_triplePhase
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
    IsOpen (opCompDgood_triplePhase O1 O2 h i j) ∧
    f1IsConic (opCompDgood_triplePhase O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (opCompDgood_triplePhase O1 O2 h i j) ∧
    (∀ q ∈ opCompDgood_triplePhase O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2)) ∧
    (∀ q ∈ opCompDgood_triplePhase O1 O2 h i j,
      let y' := f1PhaseToContact q
      let y := Φ_c y'
      AtlasInChart O2.OY (h.f (i, y)) j ∧ ΦInv_c y = y' ∧ h.unit i j y ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ opCompDgood_triplePhase O1 O2 h i j →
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
  have hDomInv := h4c2_isOpen_atlasInChart_hol_triplePhase (g := fun y' => h.fInv (j, y')) hAt1 (hVtgt j).1
    (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4c2_isOpen_atlasInChart_hol_triplePhase (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Φ_c y' ∈ h.Vsrc i}
  let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ ΦInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1
  have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t,
      AtlasInChart O2.OY (h.f (i, Φ_c y')) j ∧ ΦInv_c (Φ_c y') = y' ∧ Φ_c y' ∈ B_s := by
    intro y' ⟨⟨hy'V, hy'In⟩, hyV⟩
    have hmInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y') (i, Φ_c y') :=
      ⟨(j, y'), h4c2_atlasSame_refl_triplePhase hAt2 ((hVtgt j).2 hy'V), hy'V, ⟨hy'In, rfl⟩⟩
    have hmFwd := (hbij (i, Φ_c y') (j, y')).mpr hmInv
    have hcoord := h4c2_atlasMapsTo_coord_triplePhase hAt1 hAt2 hf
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
      ⟨(i, y), h4c2_atlasSame_refl_triplePhase hAt1 ((hVsrc i).2 hyV), hyV, ⟨hyIn, rfl⟩⟩
    have hmInv := (hbij (i, y) (j, ΦInv_c y)).mp hmFwd
    have hcoord := h4c2_atlasMapsTo_coord_triplePhase hAt2 hAt1 hfInv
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
    have h1 := (h4c2_f1ContactSymplect_analytic_triplePhase hC2a hBto hΦ_an hc_an hc_ne).continuousOn.mono hQ_sub
    exact h1.congr fun q _ => hOp_eq q
  have hPre_open : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    (h4c2_continuousOn_f1PhaseToContact_triplePhase.mono (hUOp2o j).2.2).isOpen_inter_preimage (hUOp2o j).1 hBto
  have hDgood_eq : opCompDgood_triplePhase O1 O2 h i j =
      {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by
    ext q; simp only [opCompDgood_triplePhase, opCompDtgt, B_t, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]; tauto
  have hDgood_o : IsOpen (opCompDgood_triplePhase O1 O2 h i j) := by
    rw [hDgood_eq]; exact hOp_cont_Bt.isOpen_inter_preimage hPre_open (hUOp1o i).1
  have hDgood_c : f1IsConic (opCompDgood_triplePhase O1 O2 h i j) := fun q hq c hc => by
    refine ⟨⟨(hUOp2o j).2.1 q hq.1.1 c hc, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [h4c2_f1PhaseToContact_smul_triplePhase _ hc] using hq.1.2.1
    · simpa only [h4c2_f1PhaseToContact_smul_triplePhase _ hc] using hq.1.2.2.1
    · rw [hOp_eq, h4c2_f1ContactSymplect_smul_triplePhase _ _ q hc, ← hOp_eq]
      exact (hUOp1o i).2 _ hq.1.2.2.2 c hc
    · simpa only [h4c2_f1PhaseToContact_smul_triplePhase _ hc] using hq.2
  refine ⟨hDgood_o, hDgood_c,
    hOp_cont_Bt.mono (fun q hq => by rw [hDgood_eq] at hq; exact hq.1),
    fun q _ c hc => by rw [hOp_eq, h4c2_f1ContactSymplect_smul_triplePhase _ _ q hc, ← hOp_eq],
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
    have h1 := h4c2_f1ContactToPhase_smul_triplePhase (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹
    rw [h4c2_f1ContactToPhase_phaseToContact_triplePhase hq1_0, inv_mul_cancel₀ hq1_0] at h1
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
    rw [h4c2_f1ContactToPhase_smul_triplePhase, inv_mul_cancel₀ hne] at hsc; exact hsc
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWo.preimage (h4c2_continuous_f1ContactToPhase_triplePhase.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp
    ((hUOp1o i).1.preimage (h4c2_continuous_f1ContactToPhase_triplePhase.comp (continuous_id.prodMk continuous_const)))
    (Φ_c (f1PhaseToContact q1)) hU1_emb
  let r1 : ℝ := min (min r_bt r_bs) (min r_w r_u)
  have hr1 : 0 < r1 := by positivity
  have hr1_bt : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr_bt_sub
  have hr1_bs : Metric.ball (Φ_c (f1PhaseToContact q1)) r1 ⊆ B_s :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_bs_sub
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear_triplePhase
  refine ⟨r1, hr1, hΦ_an.mono hr1_bt, hΦInv_an.mono hr1_bs, hc_an.mono hr1_bt,
    hc_ne _ hy1_bt, fun y hy => hΦ_cont_eq y (hr1_bt hy), ?_, ?_, ?_, ?_, fun q _ => hOp_eq q⟩
  · filter_upwards [hBto.mem_nhds hy1_bt] with y hy; exact (hBt_fwd y hy).2.1
  · filter_upwards [hBso.mem_nhds hy1_bs] with z hz; exact (hBs_inv z hz).2.1
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2_triplePhase, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ W :=
      hr_w_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqb)
    have hsc := hWc _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul_triplePhase, mul_one, h4c2_f1ContactToPhase_phaseToContact_triplePhase hq.1] at hsc
    exact hsc
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2_triplePhase, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ O1.UOp i :=
      hr_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
    have hsc := (hUOp1o i).2 _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul_triplePhase, mul_one, h4c2_f1ContactToPhase_phaseToContact_triplePhase hq.1] at hsc
    exact hsc

private theorem h4c2_opCompPhaseMap_overlap_triplePhase
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hq : q ∈ opCompDov O1 O2 h i1 i2 j1 j2)
    (hg1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hg2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2)
    (hu1 : h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1) ≠ 0) :
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) =
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  let y1' := f1PhaseToContact q
  let y2' := O2.phiY j1 j2 y1'
  let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, y2')) i2
  have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1
  have hy1'_oy : y1' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1
  have hcy2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y1' hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
    rw [hCon2.1.2.1 j1 y1' ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hsame_t : AtlasSame O2.OY O2.phiY (j1, y1') (j2, y2') := ⟨hy1'_oy, rfl⟩
  have hsame_s : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) := by
    have hfI := hfInv.1 (j1, y1') (j2, y2') hq.2.1 hq.2.2.1 hsame_t
    exact h4c2_atlasSame_trans_triplePhase hAt1
      (h4c2_atlasSame_symm_triplePhase hAt1 ⟨hq.2.2.2.1, rfl⟩)
      (h4c2_atlasSame_trans_triplePhase hAt1 hfI ⟨hq.2.2.2.2.1, rfl⟩)
  have hcy1_ne : O1.cY i1 i2 y1 ≠ 0 := by
    have hmul := hCon1.1.2.2 i1 i2 i1 y1 hsame_s.1 (hAt1.2.2.2.2.1 i1 i2 hsame_s.1)
    rw [hCon1.1.2.1 i1 y1 ((hAt1.2.1 i1 i2).2 hsame_s.1)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hg1' : y1 ∈ h.Vsrc i1 := hg1
  have hg2' : y2 ∈ h.Vsrc i2 := hg2
  have hy1_id : O1.phiY i1 i1 y1 = y1 := (hAt1.2.2.1 i1).2 y1 (hVsrc i1 hg1')
  have hy2_id : O1.phiY i2 i2 y2 = y2 := (hAt1.2.2.1 i2).2 y2 (hVsrc i2 hg2')
  have hy1'_id : O2.phiY j1 j1 y1' = y1' := (hAt2.2.2.1 j1).2 y1' (hVtgt j1 hq.2.1)
  have hy2'_id : O2.phiY j2 j2 y2' = y2' := (hAt2.2.2.1 j2).2 y2' (hVtgt j2 hq.2.2.1)
  have hfwd1 : AtlasInChart O2.OY (h.f (i1, y1)) j1 ∧ atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' := by
    have hm := (hbij (i1, y1) (j1, y1')).mpr
      ⟨(j1, y1'), h4c2_atlasSame_refl_triplePhase hAt2 (hVtgt j1 hq.2.1), hq.2.1, ⟨hq.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_triplePhase hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i1, y1) i1 from by rw [AtlasInChart, (hAt1.2.2.1 i1).1]; exact hVsrc i1 hg1')
      (by simp only [atlasCoord, hy1_id]; exact hg1')
      (show AtlasInChart O2.OY (j1, y1') j1 from by rw [AtlasInChart, (hAt2.2.2.1 j1).1]; exact hVtgt j1 hq.2.1)
      hm
    simpa only [atlasCoord, hy1_id, hy1'_id] using hc
  have hfwd2 : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by
    have hm := (hbij (i2, y2) (j2, y2')).mpr
      ⟨(j2, y2'), h4c2_atlasSame_refl_triplePhase hAt2 (hVtgt j2 hq.2.2.1), hq.2.2.1, ⟨hq.2.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_triplePhase hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i2, y2) i2 from by rw [AtlasInChart, (hAt1.2.2.1 i2).1]; exact hVsrc i2 hg2')
      (by simp only [atlasCoord, hy2_id]; exact hg2')
      (show AtlasInChart O2.OY (j2, y2') j2 from by rw [AtlasInChart, (hAt2.2.2.1 j2).1]; exact hVtgt j2 hq.2.2.1)
      hm
    simpa only [atlasCoord, hy2_id] using hc.1
  have hcoc := hunit_coc i1 i2 j1 j2 y1 y2 hg1' hg2' hsame_s hfwd1.1 hfwd2
  rw [hfwd1.2] at hcoc
  have hphi2_p2c : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = y2' :=
    h4c2_f1PhaseToContact_contactToPhase_triplePhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
  have h1_p2c : f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q) = y1 :=
    h4c2_f1PhaseToContact_contactToPhase_triplePhase _ (mul_ne_zero hu1 hq0)
  have hscal : (O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0) =
      h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0) := by
    field_simp [hcy1_ne, hcy2_ne]
    calc h.unit i1 j1 y1 * O2.cY j1 j2 y1'
        = O2.cY j1 j2 y1' * h.unit i1 j1 y1 := mul_comm _ _
      _ = h.unit i2 j2 y2 * O1.cY i1 i2 y1 := hcoc.symm
      _ = O1.cY i1 i2 y1 * h.unit i2 j2 y2 := mul_comm _ _
  change f1ContactToPhase (O1.phiY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))
      ((O1.cY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))⁻¹ *
        (opCompPhaseMap O1 h i1 j1 q).2 0) =
    f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2
        (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2 0)
  rw [h1_p2c, hphi2_p2c, hsame_s.2]
  exact congrArg (f1ContactToPhase y2) hscal

private lemma h4c2c_ov_continuousOn_f1PhaseToContact_triplePhase :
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

private lemma h4c2c_ov_continuous_f1ContactToPhase_triplePhase :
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

private theorem h4c2c_transition_phase_laws_triplePhase {Lam : ℂ} {κ : Type} {O : IndependentOperatorTuple κ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : κ) :
    let χ := f1ContactSymplect (O.phiY i j) (O.cY i j)
    ContinuousOn χ (O.OOp i j) ∧
    (∀ q ∈ O.OOp i j, f1PhaseToContact (χ q) = O.phiY i j (f1PhaseToContact q)) ∧
    (∀ q ∈ O.OOp i j, ∀ s : ℂ, s ≠ 0 → χ (q.1, s • q.2) = ((χ q).1, s • (χ q).2)) := by
  intro χ
  obtain ⟨hSQ, _, _, _, hSector, hOverlap, _, _, _, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hMaps := (hOverlap i j).1
  have hSub : O.OOp i j ⊆ f1ConicSector := ((hSQ.2.1 i j).2.2).trans (hSector i).1
  have hc : ∀ y ∈ O.OY i j, O.cY i j y ≠ 0 := by
    intro y hy
    have h := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 _ _ hy)
    rw [hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h
    intro h0
    rw [h0, mul_zero] at h
    exact one_ne_zero h.symm
  have hqCont := h4c2c_ov_continuousOn_f1PhaseToContact_triplePhase.mono hSub
  have hPhi := (hAt.2.2.2.1 i j).continuousOn.comp hqCont hMaps
  have hUnit := (hCon.1.1 i j).continuousOn.comp hqCont hMaps
  have ht : ContinuousOn (fun q : F1PhasePt => (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)
      (O.OOp i j) :=
    (hUnit.inv₀ fun _ hq => hc _ (hMaps hq)).mul (((continuous_apply 0).comp continuous_snd).continuousOn)
  refine ⟨h4c2c_ov_continuous_f1ContactToPhase_triplePhase.comp_continuousOn (hPhi.prodMk ht), ?_, ?_⟩
  · intro q hq
    exact h4c2_f1PhaseToContact_contactToPhase_triplePhase _
      (mul_ne_zero (inv_ne_zero (hc _ (hMaps hq))) (hSub hq))
  · exact fun q _ s hs => h4c2_f1ContactSymplect_smul_triplePhase _ _ q hs

private theorem h4c2c_pair_overlap_domain_triplePhase
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (hAllGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_triplePhase O1 O2 h i j)
    (i1 i2 : ι) (j1 j2 : κ) :
    let D := opCompDov O1 O2 h i1 i2 j1 j2
    let χ1 := f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)
    let χ2 := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
    D ⊆ opCompDgood_triplePhase O1 O2 h i1 j1 ∧
    Set.MapsTo χ2 D (opCompDgood_triplePhase O1 O2 h i2 j2) ∧
    Set.MapsTo (opCompPhaseMap O1 h i1 j1) D (O1.OOp i1 i2) ∧
    IsOpen D ∧ f1IsConic D ∧ D ⊆ f1ConicSector ∧
    Set.EqOn (fun q => χ1 (opCompPhaseMap O1 h i1 j1 q))
      (fun q => opCompPhaseMap O1 h i2 j2 (χ2 q)) D := by
  intro D χ1 χ2
  have hχ2 := h4c2c_transition_phase_laws_triplePhase hO2 j1 j2
  obtain ⟨hSQ1, _, _, hDarb1, _, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
  obtain ⟨hSQ2, _, _, hDarb2, hSec2, hOverlap2, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hForward, hReverse, hDiff, hContact, hUnit, _⟩ := hArr
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hCal1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hCal2.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hCal1.1.2.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hCal2.1.2.1
  have hBij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p := fun p q =>
    ⟨hForward p q, hReverse p q⟩
  have hGO := h4c2_opComp_good_props_triplePhase hC2a hAt1 hAt2 hDarb1 hDarb2 hSQ1.1
    (fun j => ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩)
    hS.1 hT.1 hF hI hBij (fun i j => (hDiff i j).1) hContact
  have hSector : O2.OOp j1 j2 ⊆ f1ConicSector := ((hSQ2.2.1 j1 j2).2.2).trans (hSec2 j1).1
  have hIncl1 : D ⊆ opCompDgood_triplePhase O1 O2 h i1 j1 := by
    intro q hq
    exact hAllGood i1 j1 ⟨(hSQ2.2.1 j1 j2).2.2 hq.1, hq.2.1, hq.2.2.2.1,
      (hSQ1.2.1 i1 i2).2.2 hq.2.2.2.2.2.1⟩
  have hIncl2 : Set.MapsTo χ2 D (opCompDgood_triplePhase O1 O2 h i2 j2) := by
    intro q hq
    apply hAllGood
    refine ⟨(hSQ2.2.1 j2 j1).2.2 ((hOverlap2 j1 j2).2 hq.1), ?_, ?_, hq.2.2.2.2.2.2⟩
    · rw [hχ2.2.1 q hq.1]; exact hq.2.2.1
    · rw [hχ2.2.1 q hq.1]; exact hq.2.2.2.2.1
  have hInclS : Set.MapsTo (opCompPhaseMap O1 h i1 j1) D (O1.OOp i1 i2) :=
    fun _ hq => hq.2.2.2.2.2.1
  let G := O2.OOp j1 j2 ∩ opCompDgood_triplePhase O1 O2 h i1 j1
  let G' := G ∩ (χ2 ⁻¹' opCompDgood_triplePhase O1 O2 h i2 j2)
  have hSet : D = G' ∩ opCompPhaseMap O1 h i1 j1 ⁻¹' O1.OOp i1 i2 := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨⟨hq.1, hIncl1 hq⟩, hIncl2 hq⟩, hInclS hq⟩
    · rintro ⟨⟨⟨hq, hq1⟩, hq2⟩, hs⟩
      refine ⟨hq, hq1.1.2.1, ?_, hq1.1.2.2.1, ?_, hs, hq2.1.2.2.2⟩
      · have h := hq2.1.2.1
        rw [hχ2.2.1 q hq] at h
        exact h
      · have h := hq2.1.2.2.1
        rw [hχ2.2.1 q hq] at h
        exact h
  have hGo : IsOpen G := (hSQ2.2.1 j1 j2).1.inter (hGO i1 j1).1
  have hG'o : IsOpen G' :=
    (hχ2.1.mono inter_subset_left).isOpen_inter_preimage hGo (hGO i2 j2).1
  have hDopen : IsOpen D := by
    rw [hSet]
    exact ((hGO i1 j1).2.2.1.mono
      (inter_subset_left.trans inter_subset_right)).isOpen_inter_preimage hG'o (hSQ1.2.1 i1 i2).1
  have hDconic : f1IsConic D := by
    intro q hq s hs
    rw [hSet] at hq ⊢
    refine ⟨⟨⟨(hSQ2.2.1 j1 j2).2.1 q hq.1.1.1 s hs, (hGO i1 j1).2.1 q hq.1.1.2 s hs⟩, ?_⟩, ?_⟩
    · change χ2 (q.1, s • q.2) ∈ opCompDgood_triplePhase O1 O2 h i2 j2
      have hScale : χ2 (q.1, s • q.2) = ((χ2 q).1, s • (χ2 q).2) := hχ2.2.2 q hq.1.1.1 s hs
      rw [hScale]
      exact (hGO i2 j2).2.1 _ hq.1.2 s hs
    · change opCompPhaseMap O1 h i1 j1 (q.1, s • q.2) ∈ O1.OOp i1 i2
      rw [(hGO i1 j1).2.2.2.1 q hq.1.1.2 s hs]
      exact (hSQ1.2.1 i1 i2).2.1 _ hq.2 s hs
  refine ⟨hIncl1, hIncl2, hInclS, hDopen, hDconic, fun _ hq => hSector hq.1, ?_⟩
  intro q hq
  have hy2 := (hIncl2 hq).2
  rw [hχ2.2.1 q hq.1] at hy2
  exact h4c2_opCompPhaseMap_overlap_triplePhase hAt1 hAt2 hCon1 hCon2
    (fun j k => ⟨((hSQ2.2.1 j k).2.2).trans (hSec2 j).1, (hOverlap2 j k).1⟩)
    (fun i => (hS.1 i).2) (fun j => (hT.1 j).2) hF hI hBij
    (fun i i' j j' x x' hx hx' hs hj hj' => (hUnit i i' j j' x x' hx hx' hs hj hj').1)
    hq (hIncl1 hq).2 hy2 ((hGO i1 j1).2.2.2.2.1 _ (hIncl1 hq)).2.2

private lemma h4c2c_triple_atlasSame_refl_triplePhase {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private theorem h4c2c_phase_square_on_contact_domain_triplePhase
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hq : q ∈ O2.OOp j1 j2 ∧ f1PhaseToContact q ∈ h.Vtgt j1 ∧
      O2.phiY j1 j2 (f1PhaseToContact q) ∈ h.Vtgt j2 ∧
      AtlasInChart O1.OY (h.fInv (j1, f1PhaseToContact q)) i1 ∧
      AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2)
    (hg1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hg2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2)
    (hu1 : h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1) ≠ 0) :
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) =
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  let y1' := f1PhaseToContact q
  let y2' := O2.phiY j1 j2 y1'
  let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, y2')) i2
  have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1
  have hy1'_oy : y1' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1
  have hcy2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y1' hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
    rw [hCon2.1.2.1 j1 y1' ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hsame_t : AtlasSame O2.OY O2.phiY (j1, y1') (j2, y2') := ⟨hy1'_oy, rfl⟩
  have hsame_s : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) := by
    have hfI := hfInv.1 (j1, y1') (j2, y2') hq.2.1 hq.2.2.1 hsame_t
    exact h4c2_atlasSame_trans_triplePhase hAt1
      (h4c2_atlasSame_symm_triplePhase hAt1 ⟨hq.2.2.2.1, rfl⟩)
      (h4c2_atlasSame_trans_triplePhase hAt1 hfI ⟨hq.2.2.2.2, rfl⟩)
  have hcy1_ne : O1.cY i1 i2 y1 ≠ 0 := by
    have hmul := hCon1.1.2.2 i1 i2 i1 y1 hsame_s.1 (hAt1.2.2.2.2.1 i1 i2 hsame_s.1)
    rw [hCon1.1.2.1 i1 y1 ((hAt1.2.1 i1 i2).2 hsame_s.1)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hg1' : y1 ∈ h.Vsrc i1 := hg1
  have hg2' : y2 ∈ h.Vsrc i2 := hg2
  have hy1_id : O1.phiY i1 i1 y1 = y1 := (hAt1.2.2.1 i1).2 y1 (hVsrc i1 hg1')
  have hy2_id : O1.phiY i2 i2 y2 = y2 := (hAt1.2.2.1 i2).2 y2 (hVsrc i2 hg2')
  have hy1'_id : O2.phiY j1 j1 y1' = y1' := (hAt2.2.2.1 j1).2 y1' (hVtgt j1 hq.2.1)
  have hy2'_id : O2.phiY j2 j2 y2' = y2' := (hAt2.2.2.1 j2).2 y2' (hVtgt j2 hq.2.2.1)
  have hfwd1 : AtlasInChart O2.OY (h.f (i1, y1)) j1 ∧ atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' := by
    have hm := (hbij (i1, y1) (j1, y1')).mpr
      ⟨(j1, y1'), h4c2c_triple_atlasSame_refl_triplePhase hAt2 (hVtgt j1 hq.2.1), hq.2.1, ⟨hq.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_triplePhase hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i1, y1) i1 from by rw [AtlasInChart, (hAt1.2.2.1 i1).1]; exact hVsrc i1 hg1')
      (by simp only [atlasCoord, hy1_id]; exact hg1')
      (show AtlasInChart O2.OY (j1, y1') j1 from by rw [AtlasInChart, (hAt2.2.2.1 j1).1]; exact hVtgt j1 hq.2.1)
      hm
    simpa only [atlasCoord, hy1_id, hy1'_id] using hc
  have hfwd2 : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by
    have hm := (hbij (i2, y2) (j2, y2')).mpr
      ⟨(j2, y2'), h4c2c_triple_atlasSame_refl_triplePhase hAt2 (hVtgt j2 hq.2.2.1), hq.2.2.1, ⟨hq.2.2.2.2, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_triplePhase hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i2, y2) i2 from by rw [AtlasInChart, (hAt1.2.2.1 i2).1]; exact hVsrc i2 hg2')
      (by simp only [atlasCoord, hy2_id]; exact hg2')
      (show AtlasInChart O2.OY (j2, y2') j2 from by rw [AtlasInChart, (hAt2.2.2.1 j2).1]; exact hVtgt j2 hq.2.2.1)
      hm
    simpa only [atlasCoord, hy2_id] using hc.1
  have hcoc := hunit_coc i1 i2 j1 j2 y1 y2 hg1' hg2' hsame_s hfwd1.1 hfwd2
  rw [hfwd1.2] at hcoc
  have hphi2_p2c : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = y2' :=
    h4c2_f1PhaseToContact_contactToPhase_triplePhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
  have h1_p2c : f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q) = y1 :=
    h4c2_f1PhaseToContact_contactToPhase_triplePhase _ (mul_ne_zero hu1 hq0)
  have hscal : (O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0) =
      h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0) := by
    field_simp [hcy1_ne, hcy2_ne]
    calc h.unit i1 j1 y1 * O2.cY j1 j2 y1'
        = O2.cY j1 j2 y1' * h.unit i1 j1 y1 := mul_comm _ _
      _ = h.unit i2 j2 y2 * O1.cY i1 i2 y1 := hcoc.symm
      _ = O1.cY i1 i2 y1 * h.unit i2 j2 y2 := mul_comm _ _
  change f1ContactToPhase (O1.phiY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))
      ((O1.cY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))⁻¹ *
        (opCompPhaseMap O1 h i1 j1 q).2 0) =
    f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2
        (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2 0)
  rw [h1_p2c, hphi2_p2c, hsame_s.2]
  exact congrArg (f1ContactToPhase y2) hscal

private theorem h4c2c_transition_phase_triple_triplePhase {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i1 i2 i3 : ι)
    (q : F1PhasePt) (hq : q ∈ O.O3Op i1 i2 i3) :
    f1ContactSymplect (O.phiY i2 i3) (O.cY i2 i3)
      (f1ContactSymplect (O.phiY i1 i2) (O.cY i1 i2) q) =
        f1ContactSymplect (O.phiY i1 i3) (O.cY i1 i3) q := by
  have hContact := (h4c2c_transition_phase_laws_triplePhase hO i1 i2).2.1 q ((hO.1.2.2.1 i1 i2 i3).2.2.1 hq)
  obtain ⟨hSQ, _, _, _, hSec, hOv, hTri, _, _, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hq12 := (hSQ.2.2.1 i1 i2 i3).2.2.1 hq
  have hq23 := hTri i1 i2 i3 hq
  let y := f1PhaseToContact q
  have hy12 : y ∈ O.OY i1 i2 := (hOv i1 i2).1 hq12
  have hy23 : O.phiY i1 i2 y ∈ O.OY i2 i3 := by
    have hs := (hOv i2 i3).1 hq23
    rwa [hContact] at hs
  have h1 := (hAt.2.2.2.2.2.2.1 i1 i2 i3 y hy12 hy23).2
  have h2 := hCon.1.2.2 i1 i2 i3 y hy12 hy23
  change f1ContactToPhase
      (O.phiY i2 i3 (f1PhaseToContact (f1ContactSymplect (O.phiY i1 i2) (O.cY i1 i2) q)))
      ((O.cY i2 i3 (f1PhaseToContact (f1ContactSymplect (O.phiY i1 i2) (O.cY i1 i2) q)))⁻¹ *
        (f1ContactSymplect (O.phiY i1 i2) (O.cY i1 i2) q).2 0) =
      f1ContactToPhase (O.phiY i1 i3 y) ((O.cY i1 i3 y)⁻¹ * q.2 0)
  rw [hContact, h1, ← h2]
  change f1ContactToPhase (O.phiY i1 i3 y) ((O.cY i2 i3 (O.phiY i1 i2 y))⁻¹ * ((O.cY i1 i2 y)⁻¹ * q.2 0)) =
    f1ContactToPhase (O.phiY i1 i3 y) ((O.cY i2 i3 (O.phiY i1 i2 y) * O.cY i1 i2 y)⁻¹ * q.2 0)
  rw [mul_inv, mul_assoc]

private theorem h4c2c_triple_overlap_domain_triplePhase
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (hAllGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_triplePhase O1 O2 h i j)
    (hStable : ∀ i i' x x', x ∈ h.Vsrc i → AtlasSame O1.OY O1.phiY (i, x) (i', x') → x' ∈ h.Vsrc i')
    (i1 i2 i3 : ι) (j1 j2 j3 : κ) :
    let D := opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3
    let χ12 := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
    D ⊆ opCompDov O1 O2 h i1 i2 j1 j2 ∧
    D ⊆ opCompDov O1 O2 h i1 i3 j1 j3 ∧
    Set.MapsTo χ12 D (opCompDov O1 O2 h i2 i3 j2 j3) ∧
    IsOpen D ∧ f1IsConic D ∧ D ⊆ f1ConicSector := by
  intro D χ12
  let χ13 := f1ContactSymplect (O2.phiY j1 j3) (O2.cY j1 j3)
  have hχ12 := h4c2c_transition_phase_laws_triplePhase hO2 j1 j2
  have hχ13 := h4c2c_transition_phase_laws_triplePhase hO2 j1 j3
  have hTrCat := h4c2c_transition_phase_triple_triplePhase hO2 j1 j2 j3
  have hO1' := hO1
  have hO2' := hO2
  obtain ⟨hSQ1, _, _, hDarb1, _, _, hTri1, _, _, _, _, _, hCal1, _, _⟩ := hO1
  obtain ⟨hSQ2, _, _, hDarb2, hSec2, hOv2, hTri2, _, _, _, _, _, hCal2, _, _⟩ := hO2
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hForward, hReverse, hDiff, hContact, hCoc, _⟩ := hArr
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hCal1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hCal2.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hCal1.1.2.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hCal2.1.2.1
  have hBij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p := fun p q =>
    ⟨hForward p q, hReverse p q⟩
  have hGO := h4c2_opComp_good_props_triplePhase hC2a hAt1 hAt2 hDarb1 hDarb2 hSQ1.1
    (fun j => ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩)
    hS.1 hT.1 hF hI hBij (fun i j => (hDiff i j).1) hContact
  have hSecO : ∀ j k, O2.OOp j k ⊆ f1ConicSector := fun j k =>
    ((hSQ2.2.1 j k).2.2).trans (hSec2 j).1
  have hGood1 : D ⊆ opCompDgood_triplePhase O1 O2 h i1 j1 := by
    intro q hq
    refine hAllGood i1 j1 ⟨?_, hq.2.1, hq.2.2.2.2.1, ?_⟩
    · exact (hSQ2.2.1 j1 j2).2.2 ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1)
    · exact (hSQ1.2.1 i1 i2).2.2 ((hSQ1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2)
  have hAux {i : ι} {j : κ} {q : F1PhasePt} (hq : q ∈ D)
      (hj : q ∈ O2.OOp j1 j)
      (hy : O2.phiY j1 j (f1PhaseToContact q) ∈ h.Vtgt j)
      (hi : AtlasInChart O1.OY (h.fInv (j, O2.phiY j1 j (f1PhaseToContact q))) i)
      (hMap : Set.MapsTo (f1ContactSymplect (O1.phiY i1 i) (O1.cY i1 i))
        (O1.O3Op i1 i2 i3) (O1.UOp i)) :
      f1ContactSymplect (O2.phiY j1 j) (O2.cY j1 j) q ∈ opCompDgood_triplePhase O1 O2 h i j ∧
      opCompPhaseMap O1 h i j (f1ContactSymplect (O2.phiY j1 j) (O2.cY j1 j) q) =
        f1ContactSymplect (O1.phiY i1 i) (O1.cY i1 i) (opCompPhaseMap O1 h i1 j1 q) := by
    let y := f1PhaseToContact q
    let z := O2.phiY j1 j y
    have hY : AtlasSame O2.OY O2.phiY (j1, y) (j, z) := ⟨(hOv2 j1 j).1 hj, rfl⟩
    have hW := hI.1 _ _ hq.2.1 hy hY
    have hX := h4c2_atlasSame_trans_triplePhase hAt1
      (h4c2_atlasSame_symm_triplePhase hAt1 (show AtlasSame O1.OY O1.phiY (h.fInv (j1, y))
        (i1, atlasCoord O1.phiY (h.fInv (j1, y)) i1) from ⟨hq.2.2.2.2.1, rfl⟩))
      (h4c2_atlasSame_trans_triplePhase hAt1 hW (show AtlasSame O1.OY O1.phiY (h.fInv (j, z))
        (i, atlasCoord O1.phiY (h.fInv (j, z)) i) from ⟨hi, rfl⟩))
    have hx := hStable _ _ _ _ (hGood1 hq).2 hX
    have hEq := h4c2c_phase_square_on_contact_domain_triplePhase hAt1 hAt2 hCon1 hCon2
      (fun j k => ⟨hSecO j k, (hOv2 j k).1⟩) (fun i => (hS.1 i).2) (fun j => (hT.1 j).2)
      hF hI hBij (fun i k j l x z hx hz hs hj hl => (hCoc i k j l x z hx hz hs hj hl).1)
      ⟨hj, hq.2.1, hy, hq.2.2.2.2.1, hi⟩ (hGood1 hq).2 hx
      ((hGO i1 j1).2.2.2.2.1 _ (hGood1 hq)).2.2
    have hToC := (h4c2c_transition_phase_laws_triplePhase (Lam := Lam) (O := O2)
      hO2' j1 j).2.1 q hj
    refine ⟨⟨⟨(hSQ2.2.1 j j1).2.2 ((hOv2 j1 j).2 hj), ?_, ?_, ?_⟩, ?_⟩, hEq.symm⟩
    · rw [hToC]; exact hy
    · rw [hToC]; exact hi
    · rw [← hEq]; exact hMap hq.2.2.2.2.2.2.2
    · rw [hToC]; exact hx
  have hGood2 {q : F1PhasePt} (hq : q ∈ D) := hAux hq
    ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1) hq.2.2.1 hq.2.2.2.2.2.1
    (fun _ hz => (hSQ1.2.1 i2 i3).2.2 (hTri1 i1 i2 i3 hz))
  have hGood3 {q : F1PhasePt} (hq : q ∈ D) := hAux hq
    ((hSQ2.2.2.1 j1 j2 j3).2.2.2 hq.1) hq.2.2.2.1 hq.2.2.2.2.2.2.1
    (fun _ hz => (hSQ1.2.1 i3 i1).2.2 ((hO1'.2.2.2.2.2.1 i1 i3).2
      ((hSQ1.2.2.1 i1 i2 i3).2.2.2 hz)))
  have h12 : D ⊆ opCompDov O1 O2 h i1 i2 j1 j2 := fun _ hq =>
    ⟨(hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.1,
      hq.2.2.2.2.2.1, (hSQ1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2, (hGood2 hq).1.1.2.2.2⟩
  have h13 : D ⊆ opCompDov O1 O2 h i1 i3 j1 j3 := fun _ hq =>
    ⟨(hSQ2.2.2.1 j1 j2 j3).2.2.2 hq.1, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
      hq.2.2.2.2.2.2.1, (hSQ1.2.2.1 i1 i2 i3).2.2.2 hq.2.2.2.2.2.2.2, (hGood3 hq).1.1.2.2.2⟩
  have h23 : Set.MapsTo χ12 D (opCompDov O1 O2 h i2 i3 j2 j3) := by
    intro q hq
    have hq' := hTri2 j1 j2 j3 hq.1
    have hc12 : f1PhaseToContact (χ12 q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
      hχ12.2.1 q ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1)
    have hc13 : f1PhaseToContact (χ13 q) = O2.phiY j1 j3 (f1PhaseToContact q) :=
      hχ13.2.1 q ((hSQ2.2.2.1 j1 j2 j3).2.2.2 hq.1)
    have heq := hTrCat q hq.1
    have hc23 := (h4c2c_transition_phase_laws_triplePhase (Lam := Lam) (O := O2)
      hO2' j2 j3).2.1 _ hq'
    rw [heq, hc13] at hc23
    refine ⟨hq', (hGood2 hq).1.1.2.1, ?_, (hGood2 hq).1.1.2.2.1, ?_, ?_, ?_⟩
    · rw [← hc23]; exact hq.2.2.2.1
    · rw [← hc23]; exact hq.2.2.2.2.2.2.1
    · rw [(hGood2 hq).2]; exact hTri1 i1 i2 i3 hq.2.2.2.2.2.2.2
    · rw [heq]; exact (hGood3 hq).1.1.2.2.2
  let W1 := O2.O3Op j1 j2 j3 ∩ opCompDgood_triplePhase O1 O2 h i1 j1
  let W2 := W1 ∩ χ12 ⁻¹' opCompDgood_triplePhase O1 O2 h i2 j2
  let W3 := W2 ∩ χ13 ⁻¹' opCompDgood_triplePhase O1 O2 h i3 j3
  have hSet : D = W3 ∩ opCompPhaseMap O1 h i1 j1 ⁻¹' O1.O3Op i1 i2 i3 := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨⟨⟨hq.1, hGood1 hq⟩, (hGood2 hq).1⟩, (hGood3 hq).1⟩, hq.2.2.2.2.2.2.2⟩
    · rintro ⟨⟨⟨⟨hq, hq1⟩, hq2⟩, hq3⟩, hs⟩
      have hc12 : f1PhaseToContact (χ12 q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
        hχ12.2.1 q ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq)
      have hc13 : f1PhaseToContact (χ13 q) = O2.phiY j1 j3 (f1PhaseToContact q) :=
        hχ13.2.1 q ((hSQ2.2.2.1 j1 j2 j3).2.2.2 hq)
      refine ⟨hq, hq1.1.2.1, ?_, ?_, hq1.1.2.2.1, ?_, ?_, hs⟩
      · rw [← hc12]; exact hq2.1.2.1
      · rw [← hc13]; exact hq3.1.2.1
      · rw [← hc12]; exact hq2.1.2.2.1
      · rw [← hc13]; exact hq3.1.2.2.1
  have hW1 : IsOpen W1 := (hSQ2.2.2.1 j1 j2 j3).1.inter (hGO i1 j1).1
  have hW2 : IsOpen W2 :=
    (hχ12.1.mono (fun _ hq => (hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1)).isOpen_inter_preimage hW1 (hGO i2 j2).1
  have hW3 : IsOpen W3 :=
    (hχ13.1.mono (fun _ hq => (hSQ2.2.2.1 j1 j2 j3).2.2.2 hq.1.1)).isOpen_inter_preimage hW2 (hGO i3 j3).1
  have hOpen : IsOpen D := by
    rw [hSet]
    exact ((hGO i1 j1).2.2.1.mono (fun _ hq => hq.1.1.2)).isOpen_inter_preimage hW3 (hSQ1.2.2.1 i1 i2 i3).1
  have hConic : f1IsConic D := by
    intro q hq s hs
    rw [hSet] at hq ⊢
    obtain ⟨⟨⟨⟨hq, hq1⟩, hq2⟩, hq3⟩, hqs⟩ := hq
    refine ⟨⟨⟨⟨(hSQ2.2.2.1 j1 j2 j3).2.1 q hq s hs, (hGO i1 j1).2.1 q hq1 s hs⟩, ?_⟩, ?_⟩, ?_⟩
    · have hScale : χ12 (q.1, s • q.2) = ((χ12 q).1, s • (χ12 q).2) :=
        hχ12.2.2 q ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq) s hs
      change χ12 (q.1, s • q.2) ∈ opCompDgood_triplePhase O1 O2 h i2 j2
      rw [hScale]
      exact (hGO i2 j2).2.1 _ hq2 s hs
    · have hScale : χ13 (q.1, s • q.2) = ((χ13 q).1, s • (χ13 q).2) :=
        hχ13.2.2 q ((hSQ2.2.2.1 j1 j2 j3).2.2.2 hq) s hs
      change χ13 (q.1, s • q.2) ∈ opCompDgood_triplePhase O1 O2 h i3 j3
      rw [hScale]
      exact (hGO i3 j3).2.1 _ hq3 s hs
    · change opCompPhaseMap O1 h i1 j1 (q.1, s • q.2) ∈ O1.O3Op i1 i2 i3
      rw [(hGO i1 j1).2.2.2.1 q hq1 s hs]
      exact (hSQ1.2.2.1 i1 i2 i3).2.1 _ hqs s hs
  exact ⟨h12, h13, h23, hOpen, hConic, fun _ hq => hSecO j1 j2 ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1)⟩

private theorem h4c2c_phase_lift_analytic_at_triplePhase
    {A : P9Pt → P9Pt} {c : P9Pt → ℂ} {q : F1PhasePt} (hq0 : q ∈ f1ConicSector)
    (hA : AnalyticAt ℂ A (f1PhaseToContact q)) (hc : AnalyticAt ℂ c (f1PhaseToContact q))
    (hc0 : c (f1PhaseToContact q) ≠ 0) : AnalyticAt ℂ (f1ContactSymplect A c) q := by
  have hp2c_an := h4c2_analyticAt_f1PhaseToContact_triplePhase hq0
  have hA_an : AnalyticAt ℂ (A ∘ f1PhaseToContact) q :=
    hA.comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    ((hc.inv hc0).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (A (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p_triplePhase _
  exact hc2p_an.comp
    (f := fun p => (A (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk_triplePhase hA_an ht_an)

private theorem h4c2c_phase_lift_differentiable_at_triplePhase
    {A : P9Pt → P9Pt} {c : P9Pt → ℂ} {q : F1PhasePt} (hq0 : q ∈ f1ConicSector)
    (hA : DifferentiableAt ℂ A (f1PhaseToContact q))
    (hc : DifferentiableAt ℂ c (f1PhaseToContact q))
    (hc0 : c (f1PhaseToContact q) ≠ 0) : DifferentiableAt ℂ (f1ContactSymplect A c) q := by
  have hp2c := (h4c2_analyticAt_f1PhaseToContact_triplePhase hq0).differentiableAt
  have hAd : DifferentiableAt ℂ (A ∘ f1PhaseToContact) q := hA.comp q hp2c
  have htd : DifferentiableAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    ((hc.inv hc0).comp q hp2c).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).differentiableAt)
  have hc2p : DifferentiableAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (A (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) :=
    (h4c2_analyticAt_c2p_triplePhase _).differentiableAt
  exact hc2p.comp q (hAd.hasFDerivAt.prodMk htd.hasFDerivAt).differentiableAt

private theorem h4c2c_alphaCLM_apply_triplePhase (x v : P9Pt) : k5AlphaCLM x v = p81ContactForm x v := by
  simp [k5AlphaCLM, p81ContactForm, smul_eq_mul]

private theorem h4c2c_transition_liouville_at_triplePhase
    (hLiouville : T_9_7_contact_lift_liouville_v1)
    {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (q : F1PhasePt) (hq : q ∈ O.OOp i j) :
    let χ := f1ContactSymplect (O.phiY i j) (O.cY i j)
    DifferentiableAt ℂ χ q ∧ ∀ v : F1PhasePt,
      ∑ a : Fin 3, (χ q).2 a * (fderiv ℂ χ q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a := by
  intro χ
  obtain ⟨hSQ, _, _, hDarb, hSector, hOverlap, _, _, _, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hq0 : q ∈ f1ConicSector := (hSector i).1 ((hSQ.2.1 i j).2.2 hq)
  let z := f1PhaseToContact q
  have hz : z ∈ O.OY i j := (hOverlap i j).1 hq
  have hzi : z ∈ O.UY i := (hAt.2.1 i j).2 hz
  have hOpp := hAt.2.2.2.2.1 i j hz
  have hzj : O.phiY i j z ∈ O.UY j := (hAt.2.1 j i).2 hOpp
  have hcn : O.cY i j z ≠ 0 := by
    have h := hCon.1.2.2 i j i z hz hOpp
    rw [hCon.1.2.1 i z hzi] at h
    intro h0
    rw [h0, mul_zero] at h
    exact one_ne_zero h.symm
  have hn := (hAt.2.1 i j).1.mem_nhds hz
  have hA : DifferentiableAt ℂ (O.phiY i j) z := (hAt.2.2.2.1 i j).differentiableAt hn
  have hc : DifferentiableAt ℂ (O.cY i j) z := (hCon.1.1 i j).differentiableAt hn
  have hχ := h4c2c_phase_lift_differentiable_at_triplePhase hq0 hA hc hcn
  refine ⟨hχ, hLiouville (O.phiY i j) (O.cY i j) q hq0 hA hχ hcn ?_⟩
  intro v
  rw [h4c2c_alphaCLM_apply_triplePhase, h4c2c_alphaCLM_apply_triplePhase, ← hDarb j _ hzj, ← hDarb i z hzi]
  exact hCon.2.2.2.2 i j z hz v

private theorem S_h_4c2c_independent_actual_triple_liouville_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hLiouville : T_9_7_contact_lift_liouville_v1) :
    T_h_4c2c_independent_actual_triple_liouville_v1 := by
  intro Lam ι κ O1 O2 rho E phi psi h A k hO1 hO2 hArrow i1 i2 i3 j1 j2 j3 W V χ Ψ Φ
  obtain ⟨hArr, _, _, hStable, hGoodSrc, _⟩ := hArrow
  have hGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_triplePhase O1 O2 h i j :=
    fun i j _ hq => ⟨hq, hGoodSrc i j _ hq⟩
  obtain ⟨_, hD3_pr, _, hWo, hWc, hWsec⟩ :=
    h4c2c_triple_overlap_domain_triplePhase hC2a hO1 hO2 hArr hGood hStable i1 i2 i3 j1 j2 j3
  have hMidGood : Set.MapsTo χ W (opCompDgood_triplePhase O1 O2 h i3 j3) :=
    fun _ hq => (h4c2c_pair_overlap_domain_triplePhase hC2a hO1 hO2 hArr hGood i1 i3 j1 j3).2.1 (hD3_pr hq)
  have hMid : Set.MapsTo χ W V := fun _ hq => (hMidGood hq).1
  have hW_over : W ⊆ O2.OOp j1 j3 := fun _ hq => (hD3_pr hq).1
  have hχ : ∀ q ∈ W, DifferentiableAt ℂ χ q ∧ ∀ v : F1PhasePt,
      ∑ a : Fin 3, (χ q).2 a * (fderiv ℂ χ q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a :=
    fun q hq => h4c2c_transition_liouville_at_triplePhase hLiouville hO2 j1 j3 q (hW_over hq)
  obtain ⟨hSQ1, _, _, hDarb1, _, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
  obtain ⟨hSQ2, _, _, hDarb2, hSec2, _, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
  obtain ⟨_, _, _, _, hS, hTgt, hF, hI, hForward, hReverse, hDiff, hContact, _, _⟩ := hArr
  have hG := h4c2_opComp_good_props_triplePhase hC2a hCal1.1.1 hCal2.1.1 hDarb1 hDarb2 hSQ1.1
    (fun j => ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩)
    hS.1 hTgt.1 hF hI (fun p q => ⟨hForward p q, hReverse p q⟩) (fun i j => (hDiff i j).1) hContact i3 j3
  have hV_eq : V = opCompDgood_triplePhase O1 O2 h i3 j3 :=
    Set.Subset.antisymm (hGood i3 j3) (fun _ hq => hq.1)
  have hVo : IsOpen V := hV_eq.symm ▸ hG.1
  have hVc : f1IsConic V := fun q hq c hc => (hG.2.1 q (hGood i3 j3 hq) c hc).1
  have hΨ : ∀ q ∈ V, AnalyticAt ℂ Ψ q ∧ ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Ψ q).2 a * (fderiv ℂ Ψ q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a := by
    intro q hq
    let z := f1PhaseToContact q
    let A0 : P9Pt → P9Pt := fun y => atlasCoord O1.phiY (h.fInv (j3, y)) i3
    let c0 : P9Pt → ℂ := fun y => (h.unit i3 j3 (A0 y))⁻¹
    obtain ⟨r, hr, hA, _, hc, hcn, hct, _, _, _, _, _⟩ :=
      hG.2.2.2.2.2 V hVo hVc (hGood i3 j3) q hq
    have hz : z ∈ Metric.ball z r := Metric.mem_ball_self hr
    have hq0 := (hSec2 j3).1 hq.1
    have hΨ_eq : Ψ = f1ContactSymplect A0 c0 := by
      funext p
      simp only [Ψ, opCompPhaseMap, f1ContactSymplect, A0, c0, inv_inv]
    rw [hΨ_eq]
    have ha := h4c2c_phase_lift_analytic_at_triplePhase hq0 (hA _ hz) (hc _ hz) hcn
    exact ⟨ha, hLiouville A0 c0 q hq0 (hA _ hz).differentiableAt ha.differentiableAt hcn
      (fun v => by simpa only [h4c2c_alphaCLM_apply_triplePhase] using hct z hz v)⟩
  refine ⟨hWo, hWc, hWsec, hVo, hVc, hMid, fun _ hq => hq.2.2.2,
    fun q hq => (hχ q hq).1, fun q hq => (hΨ q hq).1,
    fun q hq => (hχ q hq).2, fun q hq => (hΨ q hq).2, ?_⟩
  intro q hq v
  have ha := (hχ q hq).1.hasFDerivAt
  have hb := (hΨ (χ q) (hMid hq)).1.differentiableAt.hasFDerivAt
  have hder (i : Fin 3) : fderiv ℂ (fun z => (Φ z).1 i) q v =
      (fderiv ℂ Ψ (χ q) (fderiv ℂ χ q v)).1 i := by
    let π : F1PhasePt →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    have h := (π.hasFDerivAt.comp q (hb.comp q ha)).fderiv
    exact congrArg (fun f : F1PhasePt →L[ℂ] ℂ => f v) h
  calc
    (∑ a : Fin 3, (Φ q).2 a * fderiv ℂ (fun z => (Φ z).1 a) q v) =
        ∑ a : Fin 3, (Ψ (χ q)).2 a * (fderiv ℂ Ψ (χ q) (fderiv ℂ χ q v)).1 a :=
      Finset.sum_congr rfl fun a _ => congrArg ((Φ q).2 a * ·) (hder a)
    _ = _ := ((hΨ (χ q) (hMid hq)).2 (fderiv ℂ χ q v)).trans ((hχ q hq).2 v)

/-- The same eight local operator actions and both associators on the actual
triple overlap of a physical comparison. The pair units are the supplied
normalized intertwining units on their full pair overlaps. -/
private def T_h_4c2c_independent_actual_triple_associators_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym)
    (T : ι → ι → κ → κ → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k →
    (∀ i1 i2 j1 j2,
      let D := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 D (T i1 i2 j1 j2) ∧ f1FirstUnitClass D (T i1 i2 j1 j2) ∧
      f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 (T i1 i2 j1 j2)) (T i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn D (f1ZProd 0 0 (T i1 i2 j1 j2) (f1ZAdjoint 0 (T i1 i2 j1 j2))) f1ZOne ∧
      ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O1.UOp i2 →
        IsOpen Vt → f1IsConic Vt → Vt ⊆ D →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2
          (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P →
          f1ZEqOn Vt (k i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (T i1 i2 j1 j2) (O2.phiOp j1 j2 (k i2 j2 P))) (f1ZAdjoint 0 (T i1 i2 j1 j2)))) →
    ∀ (i1 i2 i3 : ι) (j1 j2 j3 : κ),
      let W := opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3
      let W_jk := opCompDov O1 O2 h i2 i3 j2 j3
      let U_Uk := opCompDtgt O1 O2 h i3 j3
      let U_Vk := O1.UOp i3
      let O_Vjk := O1.OOp i2 i3
      let O3_Vijk := O1.O3Op i1 i2 i3
      let ΦU (j j' : κ) := f1ContactSymplect (O2.phiY j j') (O2.cY j j')
      let ΦV (i i' : ι) := f1ContactSymplect (O1.phiY i i') (O1.cY i i')
      let K (i : ι) (j : κ) := opCompPhaseMap O1 h i j
      f1IsLocalOpMap O3_Vijk W (k i1 j1) (f4ClassicalPullback (K i1 j1)) ∧
      f1IsLocalOpMap U_Vk U_Uk (k i3 j3) (f4ClassicalPullback (K i3 j3)) ∧
      f1IsLocalOpMap W_jk W (O2.phiOp j1 j2) (f4ClassicalPullback (ΦU j1 j2)) ∧
      f1IsLocalOpMap U_Uk W_jk (O2.phiOp j2 j3) (f4ClassicalPullback (ΦU j2 j3)) ∧
      f1IsLocalOpMap U_Uk W (O2.phiOp j1 j3) (f4ClassicalPullback (ΦU j1 j3)) ∧
      f1IsLocalOpMap U_Vk O_Vjk (O1.phiOp i2 i3) (f4ClassicalPullback (ΦV i2 i3)) ∧
      f1IsLocalOpMap O_Vjk O3_Vijk (O1.phiOp i1 i2) (f4ClassicalPullback (ΦV i1 i2)) ∧
      f1IsLocalOpMap U_Vk O3_Vijk (O1.phiOp i1 i3) (f4ClassicalPullback (ΦV i1 i3)) ∧
      g5SatisfiesBothAssocDescent W (k i1 j1) (O2.phiOp j1 j2)
        (T i1 i2 j1 j2) (T i2 i3 j2 j3) (T i1 i3 j1 j3) (O2.COp j1 j2 j3) (O1.COp i1 i2 i3)

private theorem h4c2_analyticAt_prodMk_assoc {E F G : Type*}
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

private theorem h4c2_f1ZEqOn_mono_assoc {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private theorem h4c2_f1ZIsAnalytic_mono_assoc {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

private theorem h4c2_f1FirstUnitClass_mono_assoc {U V : Set F1PhasePt} {P : F1ZSym}
    (hsub : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), fun q hq => hP.2 q (hsub hq)⟩

private lemma h4c2_h2ToP9_p9ToH2_assoc (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4c2_p9ToH2_h2ToP9_assoc (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4c2_p9ToH2_linear_assoc :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2_assoc
      right_inv := h4c2_p9ToH2_h2ToP9_assoc
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private lemma h4c2_norm_p9ToH2_assoc (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private theorem h4c2_f1PhaseToContact_contactToPhase_assoc (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact_assoc {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul_assoc (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_assoc (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_f1ContactSymplect_smul_assoc (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul_assoc _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul_assoc]
  congr 1; ring

private lemma h4c2_continuousOn_f1PhaseToContact_assoc :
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

private lemma h4c2_continuous_f1ContactToPhase_assoc :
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

private lemma h4c2_an_fst_assoc (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_snd_assoc (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_pair_fst_assoc (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private lemma h4c2_an_pair_snd_assoc (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private lemma h4c2_analyticAt_f1PhaseToContact_assoc {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst_assoc 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst_assoc 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd_assoc 1 q).fun_div (h4c2_an_snd_assoc 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd_assoc 2 q).fun_div (h4c2_an_snd_assoc 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst_assoc 2 q

private lemma h4c2_analyticAt_c2p_assoc (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk_assoc ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst_assoc 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst_assoc 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst_assoc 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd_assoc p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd_assoc p).fun_mul (h4c2_an_pair_fst_assoc 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd_assoc p).fun_mul (h4c2_an_pair_fst_assoc 3 p)

private lemma h4c2_atlasSame_refl_assoc {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private theorem h4c2_atlasSame_symm_assoc {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans_assoc {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same_assoc {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans_assoc hAt (h4c2_atlasSame_symm_assoc hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma h4c2_atlasSame_coord_assoc {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (hj : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private theorem h4c2_atlasMapsTo_coord_assoc {ι κ : Type}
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
    h4c2_atlasSame_trans_assoc hAt1 (h4c2_atlasSame_symm_assoc hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans_assoc hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same_assoc hAt2 (h4c2_atlasSame_symm_assoc hAt2 hsame2) hj

private theorem h4c2_isOpen_atlasInChart_hol_assoc {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
      (h4c2_atlasInChart_of_same_assoc hAt (h4c2_atlasSame_coord_assoc hk_x) hxj).1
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

private theorem h4c2_f1ContactSymplect_analytic_assoc (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc : AnalyticOnNhd ℂ c B)
    (hc_ne : ∀ y ∈ B, c y ≠ 0) :
    AnalyticOnNhd ℂ (f1ContactSymplect Φ c) {q ∈ f1ConicSector | f1PhaseToContact q ∈ B} := by
  intro q ⟨hq0, hqB⟩
  have hp2c_an : AnalyticAt ℂ f1PhaseToContact q := h4c2_analyticAt_f1PhaseToContact_assoc hq0
  have hΦ_an : AnalyticAt ℂ (Φ ∘ f1PhaseToContact) q :=
    (hΦ _ hqB).comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    (((hc _ hqB).inv (hc_ne _ hqB)).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (Φ (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p_assoc _
  have _ := hBo
  exact hc2p_an.comp
    (f := fun p => (Φ (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk_assoc hΦ_an ht_an)

private def opCompDgood_assoc {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private theorem h4c2_opComp_good_props_assoc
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
    IsOpen (opCompDgood_assoc O1 O2 h i j) ∧
    f1IsConic (opCompDgood_assoc O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (opCompDgood_assoc O1 O2 h i j) ∧
    (∀ q ∈ opCompDgood_assoc O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2)) ∧
    (∀ q ∈ opCompDgood_assoc O1 O2 h i j,
      let y' := f1PhaseToContact q
      let y := Φ_c y'
      AtlasInChart O2.OY (h.f (i, y)) j ∧ ΦInv_c y = y' ∧ h.unit i j y ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ opCompDgood_assoc O1 O2 h i j →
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
  have hDomInv := h4c2_isOpen_atlasInChart_hol_assoc (g := fun y' => h.fInv (j, y')) hAt1 (hVtgt j).1
    (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4c2_isOpen_atlasInChart_hol_assoc (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Φ_c y' ∈ h.Vsrc i}
  let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ ΦInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1
  have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t,
      AtlasInChart O2.OY (h.f (i, Φ_c y')) j ∧ ΦInv_c (Φ_c y') = y' ∧ Φ_c y' ∈ B_s := by
    intro y' ⟨⟨hy'V, hy'In⟩, hyV⟩
    have hmInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y') (i, Φ_c y') :=
      ⟨(j, y'), h4c2_atlasSame_refl_assoc hAt2 ((hVtgt j).2 hy'V), hy'V, ⟨hy'In, rfl⟩⟩
    have hmFwd := (hbij (i, Φ_c y') (j, y')).mpr hmInv
    have hcoord := h4c2_atlasMapsTo_coord_assoc hAt1 hAt2 hf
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
      ⟨(i, y), h4c2_atlasSame_refl_assoc hAt1 ((hVsrc i).2 hyV), hyV, ⟨hyIn, rfl⟩⟩
    have hmInv := (hbij (i, y) (j, ΦInv_c y)).mp hmFwd
    have hcoord := h4c2_atlasMapsTo_coord_assoc hAt2 hAt1 hfInv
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
    have h1 := (h4c2_f1ContactSymplect_analytic_assoc hC2a hBto hΦ_an hc_an hc_ne).continuousOn.mono hQ_sub
    exact h1.congr fun q _ => hOp_eq q
  have hPre_open : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    (h4c2_continuousOn_f1PhaseToContact_assoc.mono (hUOp2o j).2.2).isOpen_inter_preimage (hUOp2o j).1 hBto
  have hDgood_eq : opCompDgood_assoc O1 O2 h i j =
      {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by
    ext q; simp only [opCompDgood_assoc, opCompDtgt, B_t, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]; tauto
  have hDgood_o : IsOpen (opCompDgood_assoc O1 O2 h i j) := by
    rw [hDgood_eq]; exact hOp_cont_Bt.isOpen_inter_preimage hPre_open (hUOp1o i).1
  have hDgood_c : f1IsConic (opCompDgood_assoc O1 O2 h i j) := fun q hq c hc => by
    refine ⟨⟨(hUOp2o j).2.1 q hq.1.1 c hc, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [h4c2_f1PhaseToContact_smul_assoc _ hc] using hq.1.2.1
    · simpa only [h4c2_f1PhaseToContact_smul_assoc _ hc] using hq.1.2.2.1
    · rw [hOp_eq, h4c2_f1ContactSymplect_smul_assoc _ _ q hc, ← hOp_eq]
      exact (hUOp1o i).2 _ hq.1.2.2.2 c hc
    · simpa only [h4c2_f1PhaseToContact_smul_assoc _ hc] using hq.2
  refine ⟨hDgood_o, hDgood_c,
    hOp_cont_Bt.mono (fun q hq => by rw [hDgood_eq] at hq; exact hq.1),
    fun q _ c hc => by rw [hOp_eq, h4c2_f1ContactSymplect_smul_assoc _ _ q hc, ← hOp_eq],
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
    have h1 := h4c2_f1ContactToPhase_smul_assoc (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹
    rw [h4c2_f1ContactToPhase_phaseToContact_assoc hq1_0, inv_mul_cancel₀ hq1_0] at h1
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
    rw [h4c2_f1ContactToPhase_smul_assoc, inv_mul_cancel₀ hne] at hsc; exact hsc
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWo.preimage (h4c2_continuous_f1ContactToPhase_assoc.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp
    ((hUOp1o i).1.preimage (h4c2_continuous_f1ContactToPhase_assoc.comp (continuous_id.prodMk continuous_const)))
    (Φ_c (f1PhaseToContact q1)) hU1_emb
  let r1 : ℝ := min (min r_bt r_bs) (min r_w r_u)
  have hr1 : 0 < r1 := by positivity
  have hr1_bt : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr_bt_sub
  have hr1_bs : Metric.ball (Φ_c (f1PhaseToContact q1)) r1 ⊆ B_s :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_bs_sub
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear_assoc
  refine ⟨r1, hr1, hΦ_an.mono hr1_bt, hΦInv_an.mono hr1_bs, hc_an.mono hr1_bt,
    hc_ne _ hy1_bt, fun y hy => hΦ_cont_eq y (hr1_bt hy), ?_, ?_, ?_, ?_, fun q _ => hOp_eq q⟩
  · filter_upwards [hBto.mem_nhds hy1_bt] with y hy; exact (hBt_fwd y hy).2.1
  · filter_upwards [hBso.mem_nhds hy1_bs] with z hz; exact (hBs_inv z hz).2.1
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2_assoc, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ W :=
      hr_w_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqb)
    have hsc := hWc _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul_assoc, mul_one, h4c2_f1ContactToPhase_phaseToContact_assoc hq.1] at hsc
    exact hsc
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2_assoc, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ O1.UOp i :=
      hr_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
    have hsc := (hUOp1o i).2 _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul_assoc, mul_one, h4c2_f1ContactToPhase_phaseToContact_assoc hq.1] at hsc
    exact hsc

private theorem h4c2_opCompPhaseMap_overlap_assoc
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hq : q ∈ opCompDov O1 O2 h i1 i2 j1 j2)
    (hg1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hg2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2)
    (hu1 : h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1) ≠ 0) :
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) =
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  let y1' := f1PhaseToContact q
  let y2' := O2.phiY j1 j2 y1'
  let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, y2')) i2
  have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1
  have hy1'_oy : y1' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1
  have hcy2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y1' hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
    rw [hCon2.1.2.1 j1 y1' ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hsame_t : AtlasSame O2.OY O2.phiY (j1, y1') (j2, y2') := ⟨hy1'_oy, rfl⟩
  have hsame_s : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) := by
    have hfI := hfInv.1 (j1, y1') (j2, y2') hq.2.1 hq.2.2.1 hsame_t
    exact h4c2_atlasSame_trans_assoc hAt1
      (h4c2_atlasSame_symm_assoc hAt1 ⟨hq.2.2.2.1, rfl⟩)
      (h4c2_atlasSame_trans_assoc hAt1 hfI ⟨hq.2.2.2.2.1, rfl⟩)
  have hcy1_ne : O1.cY i1 i2 y1 ≠ 0 := by
    have hmul := hCon1.1.2.2 i1 i2 i1 y1 hsame_s.1 (hAt1.2.2.2.2.1 i1 i2 hsame_s.1)
    rw [hCon1.1.2.1 i1 y1 ((hAt1.2.1 i1 i2).2 hsame_s.1)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hg1' : y1 ∈ h.Vsrc i1 := hg1
  have hg2' : y2 ∈ h.Vsrc i2 := hg2
  have hy1_id : O1.phiY i1 i1 y1 = y1 := (hAt1.2.2.1 i1).2 y1 (hVsrc i1 hg1')
  have hy2_id : O1.phiY i2 i2 y2 = y2 := (hAt1.2.2.1 i2).2 y2 (hVsrc i2 hg2')
  have hy1'_id : O2.phiY j1 j1 y1' = y1' := (hAt2.2.2.1 j1).2 y1' (hVtgt j1 hq.2.1)
  have hy2'_id : O2.phiY j2 j2 y2' = y2' := (hAt2.2.2.1 j2).2 y2' (hVtgt j2 hq.2.2.1)
  have hfwd1 : AtlasInChart O2.OY (h.f (i1, y1)) j1 ∧ atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' := by
    have hm := (hbij (i1, y1) (j1, y1')).mpr
      ⟨(j1, y1'), h4c2_atlasSame_refl_assoc hAt2 (hVtgt j1 hq.2.1), hq.2.1, ⟨hq.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_assoc hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i1, y1) i1 from by rw [AtlasInChart, (hAt1.2.2.1 i1).1]; exact hVsrc i1 hg1')
      (by simp only [atlasCoord, hy1_id]; exact hg1')
      (show AtlasInChart O2.OY (j1, y1') j1 from by rw [AtlasInChart, (hAt2.2.2.1 j1).1]; exact hVtgt j1 hq.2.1)
      hm
    simpa only [atlasCoord, hy1_id, hy1'_id] using hc
  have hfwd2 : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by
    have hm := (hbij (i2, y2) (j2, y2')).mpr
      ⟨(j2, y2'), h4c2_atlasSame_refl_assoc hAt2 (hVtgt j2 hq.2.2.1), hq.2.2.1, ⟨hq.2.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_assoc hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i2, y2) i2 from by rw [AtlasInChart, (hAt1.2.2.1 i2).1]; exact hVsrc i2 hg2')
      (by simp only [atlasCoord, hy2_id]; exact hg2')
      (show AtlasInChart O2.OY (j2, y2') j2 from by rw [AtlasInChart, (hAt2.2.2.1 j2).1]; exact hVtgt j2 hq.2.2.1)
      hm
    simpa only [atlasCoord, hy2_id] using hc.1
  have hcoc := hunit_coc i1 i2 j1 j2 y1 y2 hg1' hg2' hsame_s hfwd1.1 hfwd2
  rw [hfwd1.2] at hcoc
  have hphi2_p2c : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = y2' :=
    h4c2_f1PhaseToContact_contactToPhase_assoc _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
  have h1_p2c : f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q) = y1 :=
    h4c2_f1PhaseToContact_contactToPhase_assoc _ (mul_ne_zero hu1 hq0)
  have hscal : (O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0) =
      h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0) := by
    field_simp [hcy1_ne, hcy2_ne]
    calc h.unit i1 j1 y1 * O2.cY j1 j2 y1'
        = O2.cY j1 j2 y1' * h.unit i1 j1 y1 := mul_comm _ _
      _ = h.unit i2 j2 y2 * O1.cY i1 i2 y1 := hcoc.symm
      _ = O1.cY i1 i2 y1 * h.unit i2 j2 y2 := mul_comm _ _
  change f1ContactToPhase (O1.phiY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))
      ((O1.cY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))⁻¹ *
        (opCompPhaseMap O1 h i1 j1 q).2 0) =
    f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2
        (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2 0)
  rw [h1_p2c, hphi2_p2c, hsame_s.2]
  exact congrArg (f1ContactToPhase y2) hscal

private lemma h4c2c_ov_continuousOn_f1PhaseToContact_assoc :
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

private lemma h4c2c_ov_continuous_f1ContactToPhase_assoc :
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

private theorem h4c2c_transition_phase_laws_assoc {Lam : ℂ} {κ : Type} {O : IndependentOperatorTuple κ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : κ) :
    let χ := f1ContactSymplect (O.phiY i j) (O.cY i j)
    ContinuousOn χ (O.OOp i j) ∧
    (∀ q ∈ O.OOp i j, f1PhaseToContact (χ q) = O.phiY i j (f1PhaseToContact q)) ∧
    (∀ q ∈ O.OOp i j, ∀ s : ℂ, s ≠ 0 → χ (q.1, s • q.2) = ((χ q).1, s • (χ q).2)) := by
  intro χ
  obtain ⟨hSQ, _, _, _, hSector, hOverlap, _, _, _, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hMaps := (hOverlap i j).1
  have hSub : O.OOp i j ⊆ f1ConicSector := ((hSQ.2.1 i j).2.2).trans (hSector i).1
  have hc : ∀ y ∈ O.OY i j, O.cY i j y ≠ 0 := by
    intro y hy
    have h := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 _ _ hy)
    rw [hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h
    intro h0
    rw [h0, mul_zero] at h
    exact one_ne_zero h.symm
  have hqCont := h4c2c_ov_continuousOn_f1PhaseToContact_assoc.mono hSub
  have hPhi := (hAt.2.2.2.1 i j).continuousOn.comp hqCont hMaps
  have hUnit := (hCon.1.1 i j).continuousOn.comp hqCont hMaps
  have ht : ContinuousOn (fun q : F1PhasePt => (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)
      (O.OOp i j) :=
    (hUnit.inv₀ fun _ hq => hc _ (hMaps hq)).mul (((continuous_apply 0).comp continuous_snd).continuousOn)
  refine ⟨h4c2c_ov_continuous_f1ContactToPhase_assoc.comp_continuousOn (hPhi.prodMk ht), ?_, ?_⟩
  · intro q hq
    exact h4c2_f1PhaseToContact_contactToPhase_assoc _
      (mul_ne_zero (inv_ne_zero (hc _ (hMaps hq))) (hSub hq))
  · exact fun q _ s hs => h4c2_f1ContactSymplect_smul_assoc _ _ q hs

private theorem h4c2c_pair_overlap_domain_assoc
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (hAllGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_assoc O1 O2 h i j)
    (i1 i2 : ι) (j1 j2 : κ) :
    let D := opCompDov O1 O2 h i1 i2 j1 j2
    let χ1 := f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)
    let χ2 := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
    D ⊆ opCompDgood_assoc O1 O2 h i1 j1 ∧
    Set.MapsTo χ2 D (opCompDgood_assoc O1 O2 h i2 j2) ∧
    Set.MapsTo (opCompPhaseMap O1 h i1 j1) D (O1.OOp i1 i2) ∧
    IsOpen D ∧ f1IsConic D ∧ D ⊆ f1ConicSector ∧
    Set.EqOn (fun q => χ1 (opCompPhaseMap O1 h i1 j1 q))
      (fun q => opCompPhaseMap O1 h i2 j2 (χ2 q)) D := by
  intro D χ1 χ2
  have hχ2 := h4c2c_transition_phase_laws_assoc hO2 j1 j2
  obtain ⟨hSQ1, _, _, hDarb1, _, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
  obtain ⟨hSQ2, _, _, hDarb2, hSec2, hOverlap2, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hForward, hReverse, hDiff, hContact, hUnit, _⟩ := hArr
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hCal1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hCal2.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hCal1.1.2.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hCal2.1.2.1
  have hBij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p := fun p q =>
    ⟨hForward p q, hReverse p q⟩
  have hGO := h4c2_opComp_good_props_assoc hC2a hAt1 hAt2 hDarb1 hDarb2 hSQ1.1
    (fun j => ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩)
    hS.1 hT.1 hF hI hBij (fun i j => (hDiff i j).1) hContact
  have hSector : O2.OOp j1 j2 ⊆ f1ConicSector := ((hSQ2.2.1 j1 j2).2.2).trans (hSec2 j1).1
  have hIncl1 : D ⊆ opCompDgood_assoc O1 O2 h i1 j1 := by
    intro q hq
    exact hAllGood i1 j1 ⟨(hSQ2.2.1 j1 j2).2.2 hq.1, hq.2.1, hq.2.2.2.1,
      (hSQ1.2.1 i1 i2).2.2 hq.2.2.2.2.2.1⟩
  have hIncl2 : Set.MapsTo χ2 D (opCompDgood_assoc O1 O2 h i2 j2) := by
    intro q hq
    apply hAllGood
    refine ⟨(hSQ2.2.1 j2 j1).2.2 ((hOverlap2 j1 j2).2 hq.1), ?_, ?_, hq.2.2.2.2.2.2⟩
    · rw [hχ2.2.1 q hq.1]; exact hq.2.2.1
    · rw [hχ2.2.1 q hq.1]; exact hq.2.2.2.2.1
  have hInclS : Set.MapsTo (opCompPhaseMap O1 h i1 j1) D (O1.OOp i1 i2) :=
    fun _ hq => hq.2.2.2.2.2.1
  let G := O2.OOp j1 j2 ∩ opCompDgood_assoc O1 O2 h i1 j1
  let G' := G ∩ (χ2 ⁻¹' opCompDgood_assoc O1 O2 h i2 j2)
  have hSet : D = G' ∩ opCompPhaseMap O1 h i1 j1 ⁻¹' O1.OOp i1 i2 := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨⟨hq.1, hIncl1 hq⟩, hIncl2 hq⟩, hInclS hq⟩
    · rintro ⟨⟨⟨hq, hq1⟩, hq2⟩, hs⟩
      refine ⟨hq, hq1.1.2.1, ?_, hq1.1.2.2.1, ?_, hs, hq2.1.2.2.2⟩
      · have h := hq2.1.2.1
        rw [hχ2.2.1 q hq] at h
        exact h
      · have h := hq2.1.2.2.1
        rw [hχ2.2.1 q hq] at h
        exact h
  have hGo : IsOpen G := (hSQ2.2.1 j1 j2).1.inter (hGO i1 j1).1
  have hG'o : IsOpen G' :=
    (hχ2.1.mono inter_subset_left).isOpen_inter_preimage hGo (hGO i2 j2).1
  have hDopen : IsOpen D := by
    rw [hSet]
    exact ((hGO i1 j1).2.2.1.mono
      (inter_subset_left.trans inter_subset_right)).isOpen_inter_preimage hG'o (hSQ1.2.1 i1 i2).1
  have hDconic : f1IsConic D := by
    intro q hq s hs
    rw [hSet] at hq ⊢
    refine ⟨⟨⟨(hSQ2.2.1 j1 j2).2.1 q hq.1.1.1 s hs, (hGO i1 j1).2.1 q hq.1.1.2 s hs⟩, ?_⟩, ?_⟩
    · change χ2 (q.1, s • q.2) ∈ opCompDgood_assoc O1 O2 h i2 j2
      have hScale : χ2 (q.1, s • q.2) = ((χ2 q).1, s • (χ2 q).2) := hχ2.2.2 q hq.1.1.1 s hs
      rw [hScale]
      exact (hGO i2 j2).2.1 _ hq.1.2 s hs
    · change opCompPhaseMap O1 h i1 j1 (q.1, s • q.2) ∈ O1.OOp i1 i2
      rw [(hGO i1 j1).2.2.2.1 q hq.1.1.2 s hs]
      exact (hSQ1.2.1 i1 i2).2.1 _ hq.2 s hs
  refine ⟨hIncl1, hIncl2, hInclS, hDopen, hDconic, fun _ hq => hSector hq.1, ?_⟩
  intro q hq
  have hy2 := (hIncl2 hq).2
  rw [hχ2.2.1 q hq.1] at hy2
  exact h4c2_opCompPhaseMap_overlap_assoc hAt1 hAt2 hCon1 hCon2
    (fun j k => ⟨((hSQ2.2.1 j k).2.2).trans (hSec2 j).1, (hOverlap2 j k).1⟩)
    (fun i => (hS.1 i).2) (fun j => (hT.1 j).2) hF hI hBij
    (fun i i' j j' x x' hx hx' hs hj hj' => (hUnit i i' j j' x x' hx hx' hs hj hj').1)
    hq (hIncl1 hq).2 hy2 ((hGO i1 j1).2.2.2.2.1 _ (hIncl1 hq)).2.2

private lemma h4c2c_triple_atlasSame_refl_assoc {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private theorem h4c2c_phase_square_on_contact_domain_assoc
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hq : q ∈ O2.OOp j1 j2 ∧ f1PhaseToContact q ∈ h.Vtgt j1 ∧
      O2.phiY j1 j2 (f1PhaseToContact q) ∈ h.Vtgt j2 ∧
      AtlasInChart O1.OY (h.fInv (j1, f1PhaseToContact q)) i1 ∧
      AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2)
    (hg1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hg2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2)
    (hu1 : h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1) ≠ 0) :
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) =
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  let y1' := f1PhaseToContact q
  let y2' := O2.phiY j1 j2 y1'
  let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, y2')) i2
  have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1
  have hy1'_oy : y1' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1
  have hcy2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y1' hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
    rw [hCon2.1.2.1 j1 y1' ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hsame_t : AtlasSame O2.OY O2.phiY (j1, y1') (j2, y2') := ⟨hy1'_oy, rfl⟩
  have hsame_s : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) := by
    have hfI := hfInv.1 (j1, y1') (j2, y2') hq.2.1 hq.2.2.1 hsame_t
    exact h4c2_atlasSame_trans_assoc hAt1
      (h4c2_atlasSame_symm_assoc hAt1 ⟨hq.2.2.2.1, rfl⟩)
      (h4c2_atlasSame_trans_assoc hAt1 hfI ⟨hq.2.2.2.2, rfl⟩)
  have hcy1_ne : O1.cY i1 i2 y1 ≠ 0 := by
    have hmul := hCon1.1.2.2 i1 i2 i1 y1 hsame_s.1 (hAt1.2.2.2.2.1 i1 i2 hsame_s.1)
    rw [hCon1.1.2.1 i1 y1 ((hAt1.2.1 i1 i2).2 hsame_s.1)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hg1' : y1 ∈ h.Vsrc i1 := hg1
  have hg2' : y2 ∈ h.Vsrc i2 := hg2
  have hy1_id : O1.phiY i1 i1 y1 = y1 := (hAt1.2.2.1 i1).2 y1 (hVsrc i1 hg1')
  have hy2_id : O1.phiY i2 i2 y2 = y2 := (hAt1.2.2.1 i2).2 y2 (hVsrc i2 hg2')
  have hy1'_id : O2.phiY j1 j1 y1' = y1' := (hAt2.2.2.1 j1).2 y1' (hVtgt j1 hq.2.1)
  have hy2'_id : O2.phiY j2 j2 y2' = y2' := (hAt2.2.2.1 j2).2 y2' (hVtgt j2 hq.2.2.1)
  have hfwd1 : AtlasInChart O2.OY (h.f (i1, y1)) j1 ∧ atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' := by
    have hm := (hbij (i1, y1) (j1, y1')).mpr
      ⟨(j1, y1'), h4c2c_triple_atlasSame_refl_assoc hAt2 (hVtgt j1 hq.2.1), hq.2.1, ⟨hq.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_assoc hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i1, y1) i1 from by rw [AtlasInChart, (hAt1.2.2.1 i1).1]; exact hVsrc i1 hg1')
      (by simp only [atlasCoord, hy1_id]; exact hg1')
      (show AtlasInChart O2.OY (j1, y1') j1 from by rw [AtlasInChart, (hAt2.2.2.1 j1).1]; exact hVtgt j1 hq.2.1)
      hm
    simpa only [atlasCoord, hy1_id, hy1'_id] using hc
  have hfwd2 : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by
    have hm := (hbij (i2, y2) (j2, y2')).mpr
      ⟨(j2, y2'), h4c2c_triple_atlasSame_refl_assoc hAt2 (hVtgt j2 hq.2.2.1), hq.2.2.1, ⟨hq.2.2.2.2, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_assoc hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i2, y2) i2 from by rw [AtlasInChart, (hAt1.2.2.1 i2).1]; exact hVsrc i2 hg2')
      (by simp only [atlasCoord, hy2_id]; exact hg2')
      (show AtlasInChart O2.OY (j2, y2') j2 from by rw [AtlasInChart, (hAt2.2.2.1 j2).1]; exact hVtgt j2 hq.2.2.1)
      hm
    simpa only [atlasCoord, hy2_id] using hc.1
  have hcoc := hunit_coc i1 i2 j1 j2 y1 y2 hg1' hg2' hsame_s hfwd1.1 hfwd2
  rw [hfwd1.2] at hcoc
  have hphi2_p2c : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = y2' :=
    h4c2_f1PhaseToContact_contactToPhase_assoc _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
  have h1_p2c : f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q) = y1 :=
    h4c2_f1PhaseToContact_contactToPhase_assoc _ (mul_ne_zero hu1 hq0)
  have hscal : (O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0) =
      h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0) := by
    field_simp [hcy1_ne, hcy2_ne]
    calc h.unit i1 j1 y1 * O2.cY j1 j2 y1'
        = O2.cY j1 j2 y1' * h.unit i1 j1 y1 := mul_comm _ _
      _ = h.unit i2 j2 y2 * O1.cY i1 i2 y1 := hcoc.symm
      _ = O1.cY i1 i2 y1 * h.unit i2 j2 y2 := mul_comm _ _
  change f1ContactToPhase (O1.phiY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))
      ((O1.cY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))⁻¹ *
        (opCompPhaseMap O1 h i1 j1 q).2 0) =
    f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2
        (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2 0)
  rw [h1_p2c, hphi2_p2c, hsame_s.2]
  exact congrArg (f1ContactToPhase y2) hscal

private theorem h4c2c_transition_phase_triple_assoc {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i1 i2 i3 : ι)
    (q : F1PhasePt) (hq : q ∈ O.O3Op i1 i2 i3) :
    f1ContactSymplect (O.phiY i2 i3) (O.cY i2 i3)
      (f1ContactSymplect (O.phiY i1 i2) (O.cY i1 i2) q) =
        f1ContactSymplect (O.phiY i1 i3) (O.cY i1 i3) q := by
  have hContact := (h4c2c_transition_phase_laws_assoc hO i1 i2).2.1 q ((hO.1.2.2.1 i1 i2 i3).2.2.1 hq)
  obtain ⟨hSQ, _, _, _, hSec, hOv, hTri, _, _, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hq12 := (hSQ.2.2.1 i1 i2 i3).2.2.1 hq
  have hq23 := hTri i1 i2 i3 hq
  let y := f1PhaseToContact q
  have hy12 : y ∈ O.OY i1 i2 := (hOv i1 i2).1 hq12
  have hy23 : O.phiY i1 i2 y ∈ O.OY i2 i3 := by
    have hs := (hOv i2 i3).1 hq23
    rwa [hContact] at hs
  have h1 := (hAt.2.2.2.2.2.2.1 i1 i2 i3 y hy12 hy23).2
  have h2 := hCon.1.2.2 i1 i2 i3 y hy12 hy23
  change f1ContactToPhase
      (O.phiY i2 i3 (f1PhaseToContact (f1ContactSymplect (O.phiY i1 i2) (O.cY i1 i2) q)))
      ((O.cY i2 i3 (f1PhaseToContact (f1ContactSymplect (O.phiY i1 i2) (O.cY i1 i2) q)))⁻¹ *
        (f1ContactSymplect (O.phiY i1 i2) (O.cY i1 i2) q).2 0) =
      f1ContactToPhase (O.phiY i1 i3 y) ((O.cY i1 i3 y)⁻¹ * q.2 0)
  rw [hContact, h1, ← h2]
  change f1ContactToPhase (O.phiY i1 i3 y) ((O.cY i2 i3 (O.phiY i1 i2 y))⁻¹ * ((O.cY i1 i2 y)⁻¹ * q.2 0)) =
    f1ContactToPhase (O.phiY i1 i3 y) ((O.cY i2 i3 (O.phiY i1 i2 y) * O.cY i1 i2 y)⁻¹ * q.2 0)
  rw [mul_inv, mul_assoc]

private theorem h4c2c_triple_overlap_domain_assoc
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (hAllGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_assoc O1 O2 h i j)
    (hStable : ∀ i i' x x', x ∈ h.Vsrc i → AtlasSame O1.OY O1.phiY (i, x) (i', x') → x' ∈ h.Vsrc i')
    (i1 i2 i3 : ι) (j1 j2 j3 : κ) :
    let D := opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3
    let χ12 := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
    D ⊆ opCompDov O1 O2 h i1 i2 j1 j2 ∧
    D ⊆ opCompDov O1 O2 h i1 i3 j1 j3 ∧
    Set.MapsTo χ12 D (opCompDov O1 O2 h i2 i3 j2 j3) ∧
    IsOpen D ∧ f1IsConic D ∧ D ⊆ f1ConicSector := by
  intro D χ12
  let χ13 := f1ContactSymplect (O2.phiY j1 j3) (O2.cY j1 j3)
  have hχ12 := h4c2c_transition_phase_laws_assoc hO2 j1 j2
  have hχ13 := h4c2c_transition_phase_laws_assoc hO2 j1 j3
  have hTrCat := h4c2c_transition_phase_triple_assoc hO2 j1 j2 j3
  have hO1' := hO1
  have hO2' := hO2
  obtain ⟨hSQ1, _, _, hDarb1, _, _, hTri1, _, _, _, _, _, hCal1, _, _⟩ := hO1
  obtain ⟨hSQ2, _, _, hDarb2, hSec2, hOv2, hTri2, _, _, _, _, _, hCal2, _, _⟩ := hO2
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hForward, hReverse, hDiff, hContact, hCoc, _⟩ := hArr
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hCal1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hCal2.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hCal1.1.2.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hCal2.1.2.1
  have hBij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p := fun p q =>
    ⟨hForward p q, hReverse p q⟩
  have hGO := h4c2_opComp_good_props_assoc hC2a hAt1 hAt2 hDarb1 hDarb2 hSQ1.1
    (fun j => ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩)
    hS.1 hT.1 hF hI hBij (fun i j => (hDiff i j).1) hContact
  have hSecO : ∀ j k, O2.OOp j k ⊆ f1ConicSector := fun j k =>
    ((hSQ2.2.1 j k).2.2).trans (hSec2 j).1
  have hGood1 : D ⊆ opCompDgood_assoc O1 O2 h i1 j1 := by
    intro q hq
    refine hAllGood i1 j1 ⟨?_, hq.2.1, hq.2.2.2.2.1, ?_⟩
    · exact (hSQ2.2.1 j1 j2).2.2 ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1)
    · exact (hSQ1.2.1 i1 i2).2.2 ((hSQ1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2)
  have hAux {i : ι} {j : κ} {q : F1PhasePt} (hq : q ∈ D)
      (hj : q ∈ O2.OOp j1 j)
      (hy : O2.phiY j1 j (f1PhaseToContact q) ∈ h.Vtgt j)
      (hi : AtlasInChart O1.OY (h.fInv (j, O2.phiY j1 j (f1PhaseToContact q))) i)
      (hMap : Set.MapsTo (f1ContactSymplect (O1.phiY i1 i) (O1.cY i1 i))
        (O1.O3Op i1 i2 i3) (O1.UOp i)) :
      f1ContactSymplect (O2.phiY j1 j) (O2.cY j1 j) q ∈ opCompDgood_assoc O1 O2 h i j ∧
      opCompPhaseMap O1 h i j (f1ContactSymplect (O2.phiY j1 j) (O2.cY j1 j) q) =
        f1ContactSymplect (O1.phiY i1 i) (O1.cY i1 i) (opCompPhaseMap O1 h i1 j1 q) := by
    let y := f1PhaseToContact q
    let z := O2.phiY j1 j y
    have hY : AtlasSame O2.OY O2.phiY (j1, y) (j, z) := ⟨(hOv2 j1 j).1 hj, rfl⟩
    have hW := hI.1 _ _ hq.2.1 hy hY
    have hX := h4c2_atlasSame_trans_assoc hAt1
      (h4c2_atlasSame_symm_assoc hAt1 (show AtlasSame O1.OY O1.phiY (h.fInv (j1, y))
        (i1, atlasCoord O1.phiY (h.fInv (j1, y)) i1) from ⟨hq.2.2.2.2.1, rfl⟩))
      (h4c2_atlasSame_trans_assoc hAt1 hW (show AtlasSame O1.OY O1.phiY (h.fInv (j, z))
        (i, atlasCoord O1.phiY (h.fInv (j, z)) i) from ⟨hi, rfl⟩))
    have hx := hStable _ _ _ _ (hGood1 hq).2 hX
    have hEq := h4c2c_phase_square_on_contact_domain_assoc hAt1 hAt2 hCon1 hCon2
      (fun j k => ⟨hSecO j k, (hOv2 j k).1⟩) (fun i => (hS.1 i).2) (fun j => (hT.1 j).2)
      hF hI hBij (fun i k j l x z hx hz hs hj hl => (hCoc i k j l x z hx hz hs hj hl).1)
      ⟨hj, hq.2.1, hy, hq.2.2.2.2.1, hi⟩ (hGood1 hq).2 hx
      ((hGO i1 j1).2.2.2.2.1 _ (hGood1 hq)).2.2
    have hToC := (h4c2c_transition_phase_laws_assoc (Lam := Lam) (O := O2)
      hO2' j1 j).2.1 q hj
    refine ⟨⟨⟨(hSQ2.2.1 j j1).2.2 ((hOv2 j1 j).2 hj), ?_, ?_, ?_⟩, ?_⟩, hEq.symm⟩
    · rw [hToC]; exact hy
    · rw [hToC]; exact hi
    · rw [← hEq]; exact hMap hq.2.2.2.2.2.2.2
    · rw [hToC]; exact hx
  have hGood2 {q : F1PhasePt} (hq : q ∈ D) := hAux hq
    ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1) hq.2.2.1 hq.2.2.2.2.2.1
    (fun _ hz => (hSQ1.2.1 i2 i3).2.2 (hTri1 i1 i2 i3 hz))
  have hGood3 {q : F1PhasePt} (hq : q ∈ D) := hAux hq
    ((hSQ2.2.2.1 j1 j2 j3).2.2.2 hq.1) hq.2.2.2.1 hq.2.2.2.2.2.2.1
    (fun _ hz => (hSQ1.2.1 i3 i1).2.2 ((hO1'.2.2.2.2.2.1 i1 i3).2
      ((hSQ1.2.2.1 i1 i2 i3).2.2.2 hz)))
  have h12 : D ⊆ opCompDov O1 O2 h i1 i2 j1 j2 := fun _ hq =>
    ⟨(hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.1,
      hq.2.2.2.2.2.1, (hSQ1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2, (hGood2 hq).1.1.2.2.2⟩
  have h13 : D ⊆ opCompDov O1 O2 h i1 i3 j1 j3 := fun _ hq =>
    ⟨(hSQ2.2.2.1 j1 j2 j3).2.2.2 hq.1, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
      hq.2.2.2.2.2.2.1, (hSQ1.2.2.1 i1 i2 i3).2.2.2 hq.2.2.2.2.2.2.2, (hGood3 hq).1.1.2.2.2⟩
  have h23 : Set.MapsTo χ12 D (opCompDov O1 O2 h i2 i3 j2 j3) := by
    intro q hq
    have hq' := hTri2 j1 j2 j3 hq.1
    have hc12 : f1PhaseToContact (χ12 q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
      hχ12.2.1 q ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1)
    have hc13 : f1PhaseToContact (χ13 q) = O2.phiY j1 j3 (f1PhaseToContact q) :=
      hχ13.2.1 q ((hSQ2.2.2.1 j1 j2 j3).2.2.2 hq.1)
    have heq := hTrCat q hq.1
    have hc23 := (h4c2c_transition_phase_laws_assoc (Lam := Lam) (O := O2)
      hO2' j2 j3).2.1 _ hq'
    rw [heq, hc13] at hc23
    refine ⟨hq', (hGood2 hq).1.1.2.1, ?_, (hGood2 hq).1.1.2.2.1, ?_, ?_, ?_⟩
    · rw [← hc23]; exact hq.2.2.2.1
    · rw [← hc23]; exact hq.2.2.2.2.2.2.1
    · rw [(hGood2 hq).2]; exact hTri1 i1 i2 i3 hq.2.2.2.2.2.2.2
    · rw [heq]; exact (hGood3 hq).1.1.2.2.2
  let W1 := O2.O3Op j1 j2 j3 ∩ opCompDgood_assoc O1 O2 h i1 j1
  let W2 := W1 ∩ χ12 ⁻¹' opCompDgood_assoc O1 O2 h i2 j2
  let W3 := W2 ∩ χ13 ⁻¹' opCompDgood_assoc O1 O2 h i3 j3
  have hSet : D = W3 ∩ opCompPhaseMap O1 h i1 j1 ⁻¹' O1.O3Op i1 i2 i3 := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨⟨⟨hq.1, hGood1 hq⟩, (hGood2 hq).1⟩, (hGood3 hq).1⟩, hq.2.2.2.2.2.2.2⟩
    · rintro ⟨⟨⟨⟨hq, hq1⟩, hq2⟩, hq3⟩, hs⟩
      have hc12 : f1PhaseToContact (χ12 q) = O2.phiY j1 j2 (f1PhaseToContact q) :=
        hχ12.2.1 q ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq)
      have hc13 : f1PhaseToContact (χ13 q) = O2.phiY j1 j3 (f1PhaseToContact q) :=
        hχ13.2.1 q ((hSQ2.2.2.1 j1 j2 j3).2.2.2 hq)
      refine ⟨hq, hq1.1.2.1, ?_, ?_, hq1.1.2.2.1, ?_, ?_, hs⟩
      · rw [← hc12]; exact hq2.1.2.1
      · rw [← hc13]; exact hq3.1.2.1
      · rw [← hc12]; exact hq2.1.2.2.1
      · rw [← hc13]; exact hq3.1.2.2.1
  have hW1 : IsOpen W1 := (hSQ2.2.2.1 j1 j2 j3).1.inter (hGO i1 j1).1
  have hW2 : IsOpen W2 :=
    (hχ12.1.mono (fun _ hq => (hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1)).isOpen_inter_preimage hW1 (hGO i2 j2).1
  have hW3 : IsOpen W3 :=
    (hχ13.1.mono (fun _ hq => (hSQ2.2.2.1 j1 j2 j3).2.2.2 hq.1.1)).isOpen_inter_preimage hW2 (hGO i3 j3).1
  have hOpen : IsOpen D := by
    rw [hSet]
    exact ((hGO i1 j1).2.2.1.mono (fun _ hq => hq.1.1.2)).isOpen_inter_preimage hW3 (hSQ1.2.2.1 i1 i2 i3).1
  have hConic : f1IsConic D := by
    intro q hq s hs
    rw [hSet] at hq ⊢
    obtain ⟨⟨⟨⟨hq, hq1⟩, hq2⟩, hq3⟩, hqs⟩ := hq
    refine ⟨⟨⟨⟨(hSQ2.2.2.1 j1 j2 j3).2.1 q hq s hs, (hGO i1 j1).2.1 q hq1 s hs⟩, ?_⟩, ?_⟩, ?_⟩
    · have hScale : χ12 (q.1, s • q.2) = ((χ12 q).1, s • (χ12 q).2) :=
        hχ12.2.2 q ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq) s hs
      change χ12 (q.1, s • q.2) ∈ opCompDgood_assoc O1 O2 h i2 j2
      rw [hScale]
      exact (hGO i2 j2).2.1 _ hq2 s hs
    · have hScale : χ13 (q.1, s • q.2) = ((χ13 q).1, s • (χ13 q).2) :=
        hχ13.2.2 q ((hSQ2.2.2.1 j1 j2 j3).2.2.2 hq) s hs
      change χ13 (q.1, s • q.2) ∈ opCompDgood_assoc O1 O2 h i3 j3
      rw [hScale]
      exact (hGO i3 j3).2.1 _ hq3 s hs
    · change opCompPhaseMap O1 h i1 j1 (q.1, s • q.2) ∈ O1.O3Op i1 i2 i3
      rw [(hGO i1 j1).2.2.2.1 q hq1 s hs]
      exact (hSQ1.2.2.1 i1 i2 i3).2.1 _ hqs s hs
  exact ⟨h12, h13, h23, hOpen, hConic, fun _ hq => hSecO j1 j2 ((hSQ2.2.2.1 j1 j2 j3).2.2.1 hq.1)⟩

private theorem h4c2c_same_window_norm_mono_assoc
    {U W : Set F1PhasePt} {P : F1ZSym} (hW : IsOpen W) (hWc : f1IsConic W)
    (hSub : W ⊆ U) (hP : g5IsNormalizedUnitary U P) : g5IsNormalizedUnitary W P :=
  ⟨h4c2_f1ZIsAnalytic_mono_assoc hW hWc hSub hP.1, h4c2_f1FirstUnitClass_mono_assoc hSub hP.2.1,
    h4c2_f1ZEqOn_mono_assoc hSub hP.2.2.1, h4c2_f1ZEqOn_mono_assoc hSub hP.2.2.2⟩

private theorem S_h_4c2c_independent_actual_triple_associators_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hPhase : T_h_4c2c_independent_actual_triple_liouville_v1)
    (hTriple : T_g_5a_physical_triple_liouville_v1) :
    T_h_4c2c_independent_actual_triple_associators_v1 := by
  intro Lam ι κ O1 O2 rho E phi psi h A k T hO1 hO2 hArrow hUnits i1 i2 i3 j1 j2 j3
    W W_jk U_Uk U_Vk O_Vjk O3_Vijk ΦU ΦV K
  have hph := hPhase Lam ι κ O1 O2 rho E phi psi h A k hO1 hO2 hArrow i1 i2 i3 j1 j2 j3
  obtain ⟨hArr, _, _, hStable, hGoodSrc, hK⟩ := hArrow
  have hGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_assoc O1 O2 h i j :=
    fun i j _ hq => ⟨hq, hGoodSrc i j _ hq⟩
  obtain ⟨hD3_pq, hD3_pr, hD3_sym_qr, hWo, hWc, hWsec⟩ :=
    h4c2c_triple_overlap_domain_assoc hC2a hO1 hO2 hArr hGood hStable i1 i2 i3 j1 j2 j3
  obtain ⟨_, _, _, hUUkO, hUUkC, hMid, hSrc, _, _, _, _, hLi⟩ := hph
  have hPair12 := h4c2c_pair_overlap_domain_assoc hC2a hO1 hO2 hArr hGood i1 i2 j1 j2
  have hPair23 := h4c2c_pair_overlap_domain_assoc hC2a hO1 hO2 hArr hGood i2 i3 j2 j3
  have hWjkO : IsOpen W_jk := hPair23.2.2.2.1
  have hWjkC : f1IsConic W_jk := hPair23.2.2.2.2.1
  obtain ⟨hSQ1, hTr1, hTrip1, _, _, hOv1, hTri1, _, _, _, _, _, _, _, _⟩ := hO1
  obtain ⟨hSQ2, hTr2, hTrip2, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hO2
  have hW_dom12 : W ⊆ opCompDtgt O1 O2 h i1 j1 := fun _ hq => (hPair12.1 (hD3_pq hq)).1
  have hW_dom23 : W_jk ⊆ opCompDtgt O1 O2 h i2 j2 := fun _ hq => (hPair23.1 hq).1
  have hW_k1 : Set.MapsTo (K i1 j1) W O3_Vijk := fun _ hq => hq.2.2.2.2.2.2.2
  have hW_13 : W ⊆ O2.O3Op j1 j2 j3 := fun _ hq => hq.1
  have hWO12 : W ⊆ O2.OOp j1 j2 := hW_13.trans (hSQ2.2.2.1 j1 j2 j3).2.2.1
  have hWO13 : W ⊆ O2.OOp j1 j3 := hW_13.trans (hSQ2.2.2.1 j1 j2 j3).2.2.2
  have hOb12 : O3_Vijk ⊆ O1.OOp i1 i2 := (hSQ1.2.2.1 i1 i2 i3).2.2.1
  have hOb13 : O3_Vijk ⊆ O1.OOp i1 i3 := (hSQ1.2.2.1 i1 i2 i3).2.2.2
  have hObU1 := hOb12.trans (hSQ1.2.1 i1 i2).2.2
  have hOqU2 : O_Vjk ⊆ O1.UOp i2 := (hSQ1.2.1 i2 i3).2.2
  have hVqU2 : W_jk ⊆ O2.UOp j2 := fun _ hq => (hSQ2.2.1 j2 j3).2.2 hq.1
  have hUUkU3 : U_Uk ⊆ O2.UOp j3 := fun _ hq => hq.1
  have hWjk_UUk : Set.MapsTo (ΦU j2 j3) W_jk U_Uk := fun _ hq => (hPair23.2.1 hq).1
  have hV23 : Set.MapsTo (ΦV i2 i3) O_Vjk U_Vk :=
    fun _ hq => (hSQ1.2.1 i3 i2).2.2 ((hOv1 i2 i3).2 hq)
  have hV12 : Set.MapsTo (ΦV i1 i2) O3_Vijk O_Vjk := hTri1 i1 i2 i3
  have hV13 : Set.MapsTo (ΦV i1 i3) O3_Vijk U_Vk :=
    fun _ hq => (hSQ1.2.1 i3 i1).2.2 ((hOv1 i1 i3).2 (hOb13 hq))
  have hk1 := hK i1 j1 O3_Vijk W (hSQ1.2.2.1 i1 i2 i3).1 (hSQ1.2.2.1 i1 i2 i3).2.1
    hObU1 hWo hWc hW_dom12 hW_k1
  have hk3 := hK i3 j3 U_Vk U_Uk (hSQ1.1 i3).1 (hSQ1.1 i3).2 Set.Subset.rfl
    hUUkO hUUkC Set.Subset.rfl hSrc
  have hU12 := hTr2 j1 j2 W_jk W hWjkO hWjkC hVqU2 hWo hWc hWO12 hD3_sym_qr
  have hU23 := hTr2 j2 j3 U_Uk W_jk hUUkO hUUkC hUUkU3 hWjkO hWjkC (fun _ hq => hq.1) hWjk_UUk
  have hU13 := hTr2 j1 j3 U_Uk W hUUkO hUUkC hUUkU3 hWo hWc hWO13 hMid
  have hV23loc := hTr1 i2 i3 U_Vk O_Vjk (hSQ1.1 i3).1 (hSQ1.1 i3).2 Set.Subset.rfl
    (hSQ1.2.1 i2 i3).1 (hSQ1.2.1 i2 i3).2.1 Set.Subset.rfl hV23
  have hV12loc := hTr1 i1 i2 O_Vjk O3_Vijk (hSQ1.2.1 i2 i3).1 (hSQ1.2.1 i2 i3).2.1 hOqU2
    (hSQ1.2.2.1 i1 i2 i3).1 (hSQ1.2.2.1 i1 i2 i3).2.1 hOb12 hV12
  have hV13loc := hTr1 i1 i3 U_Vk O3_Vijk (hSQ1.1 i3).1 (hSQ1.1 i3).2 Set.Subset.rfl
    (hSQ1.2.2.1 i1 i2 i3).1 (hSQ1.2.2.1 i1 i2 i3).2.1 hOb13 hV13
  have hMap1 : Set.MapsTo ((K i2 j2) ∘ (ΦU j1 j2)) W O_Vjk :=
    fun _ hq => hPair23.2.2.1 (hD3_sym_qr hq)
  have hMap2 : Set.MapsTo ((K i3 j3) ∘ (ΦU j2 j3)) W_jk U_Vk :=
    fun _ hq => hSrc (hWjk_UUk hq)
  have hMap3 : Set.MapsTo ((K i3 j3) ∘ (ΦU j1 j3)) W U_Vk := fun _ hq => hSrc (hMid hq)
  have hk2 := hK i2 j2 O_Vjk W_jk (hSQ1.2.1 i2 i3).1 (hSQ1.2.1 i2 i3).2.1 hOqU2
    hWjkO hWjkC hW_dom23 hPair23.2.2.1
  have hNorm12 := h4c2c_same_window_norm_mono_assoc hWo hWc hD3_pq ⟨(hUnits i1 i2 j1 j2).1, (hUnits i1 i2 j1 j2).2.1,
    (hUnits i1 i2 j1 j2).2.2.1, (hUnits i1 i2 j1 j2).2.2.2.1⟩
  have hNorm23 : g5IsNormalizedUnitary W_jk (T i2 i3 j2 j3) :=
    ⟨(hUnits i2 i3 j2 j3).1, (hUnits i2 i3 j2 j3).2.1, (hUnits i2 i3 j2 j3).2.2.1,
      (hUnits i2 i3 j2 j3).2.2.2.1⟩
  have hNorm13 := h4c2c_same_window_norm_mono_assoc hWo hWc hD3_pr ⟨(hUnits i1 i3 j1 j3).1, (hUnits i1 i3 j1 j3).2.1,
    (hUnits i1 i3 j1 j3).2.2.1, (hUnits i1 i3 j1 j3).2.2.2.1⟩
  have hCU := h4c2c_same_window_norm_mono_assoc hWo hWc hW_13 (hSQ2.2.2.2.2.2.2.2.1 j1 j2 j3)
  have hCV : g5IsNormalizedUnitary O3_Vijk (O1.COp i1 i2 i3) :=
    hSQ1.2.2.2.2.2.2.2.1 i1 i2 i3
  refine ⟨hk1, hk3, hU12, hU23, hU13, hV23loc, hV12loc, hV13loc, ?_⟩
  exact hTriple U_Vk O_Vjk O3_Vijk U_Uk W_jk W
    (k i1 j1) (k i2 j2) (k i3 j3) (O1.phiOp i1 i2) (O1.phiOp i2 i3) (O1.phiOp i1 i3)
    (O2.phiOp j1 j2) (O2.phiOp j2 j3) (O2.phiOp j1 j3)
    (f4ClassicalPullback (K i1 j1)) (f4ClassicalPullback (K i3 j3))
    (f4ClassicalPullback (ΦV i1 i2)) (f4ClassicalPullback (ΦV i2 i3)) (f4ClassicalPullback (ΦV i1 i3))
    (f4ClassicalPullback (ΦU j1 j2)) (f4ClassicalPullback (ΦU j2 j3)) (f4ClassicalPullback (ΦU j1 j3))
    (T i1 i2 j1 j2) (T i2 i3 j2 j3) (T i1 i3 j1 j3) (O2.COp j1 j2 j3) (O1.COp i1 i2 i3)
    (K i3 j3) (ΦU j1 j3)
    (hSQ1.1 i3).1 (hSQ1.1 i3).2 hWo hWc hWsec
    hk1 hk3 hU12 hU23 hU13 hV23loc hV12loc hV13loc hNorm12 hNorm23 hNorm13 hCU hCV
    ((hUnits i1 i2 j1 j2).2.2.2.2 O_Vjk W (hSQ1.2.1 i2 i3).1 (hSQ1.2.1 i2 i3).2.1
      hOqU2 hWo hWc hD3_pq hMap1)
    (fun m P hP => ⟨(hUnits i2 i3 j2 j3).2.2.2.2 U_Vk W_jk (hSQ1.1 i3).1 (hSQ1.1 i3).2
      Set.Subset.rfl hWjkO hWjkC Set.Subset.rfl hMap2 m P hP,
      (hk2.2.2.2.2.1 m _ (hV23loc.2.2.2.2.1 m P hP).1).1⟩)
    ((hUnits i1 i3 j1 j3).2.2.2.2 U_Vk W (hSQ1.1 i3).1 (hSQ1.1 i3).2 Set.Subset.rfl hWo hWc hD3_pr hMap3)
    (hTrip2 j1 j2 j3 U_Uk W hUUkO hUUkC hUUkU3 hWo hWc hW_13 hMid)
    (hTrip1 i1 i2 i3 U_Vk O3_Vijk (hSQ1.1 i3).1 (hSQ1.1 i3).2 Set.Subset.rfl
      (hSQ1.2.2.1 i1 i2 i3).1 (hSQ1.2.2.1 i1 i2 i3).2.1 Set.Subset.rfl hV13)
    hMid (fun _ _ _ => rfl) (fun _ _ _ => rfl) hLi

private theorem h4c2_analyticAt_prodMk_overlap {E F G : Type*}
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

private lemma h4c2_h2ToP9_p9ToH2_overlap (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4c2_p9ToH2_h2ToP9_overlap (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4c2_p9ToH2_linear_overlap :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2_overlap
      right_inv := h4c2_p9ToH2_h2ToP9_overlap
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private lemma h4c2_norm_p9ToH2_overlap (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private theorem h4c2_f1PhaseToContact_contactToPhase_overlap (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact_overlap {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul_overlap (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_overlap (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_f1ContactSymplect_smul_overlap (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul_overlap _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul_overlap]
  congr 1; ring

private lemma h4c2_continuousOn_f1PhaseToContact_overlap :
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

private lemma h4c2_continuous_f1ContactToPhase_overlap :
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

private lemma h4c2_an_fst_overlap (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_snd_overlap (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_pair_fst_overlap (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private lemma h4c2_an_pair_snd_overlap (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private lemma h4c2_analyticAt_f1PhaseToContact_overlap {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst_overlap 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst_overlap 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd_overlap 1 q).fun_div (h4c2_an_snd_overlap 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd_overlap 2 q).fun_div (h4c2_an_snd_overlap 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst_overlap 2 q

private lemma h4c2_analyticAt_c2p_overlap (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk_overlap ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst_overlap 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst_overlap 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst_overlap 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd_overlap p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd_overlap p).fun_mul (h4c2_an_pair_fst_overlap 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd_overlap p).fun_mul (h4c2_an_pair_fst_overlap 3 p)

private lemma h4c2_atlasSame_refl_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private theorem h4c2_atlasSame_symm_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans_overlap hAt (h4c2_atlasSame_symm_overlap hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma h4c2_atlasSame_coord_overlap {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (hj : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private theorem h4c2_atlasMapsTo_coord_overlap {ι κ : Type}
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
    h4c2_atlasSame_trans_overlap hAt1 (h4c2_atlasSame_symm_overlap hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans_overlap hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same_overlap hAt2 (h4c2_atlasSame_symm_overlap hAt2 hsame2) hj

private theorem h4c2_isOpen_atlasInChart_hol_overlap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
      (h4c2_atlasInChart_of_same_overlap hAt (h4c2_atlasSame_coord_overlap hk_x) hxj).1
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

private theorem h4c2_f1ContactSymplect_analytic_overlap (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc : AnalyticOnNhd ℂ c B)
    (hc_ne : ∀ y ∈ B, c y ≠ 0) :
    AnalyticOnNhd ℂ (f1ContactSymplect Φ c) {q ∈ f1ConicSector | f1PhaseToContact q ∈ B} := by
  intro q ⟨hq0, hqB⟩
  have hp2c_an : AnalyticAt ℂ f1PhaseToContact q := h4c2_analyticAt_f1PhaseToContact_overlap hq0
  have hΦ_an : AnalyticAt ℂ (Φ ∘ f1PhaseToContact) q :=
    (hΦ _ hqB).comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    (((hc _ hqB).inv (hc_ne _ hqB)).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (Φ (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p_overlap _
  have _ := hBo
  exact hc2p_an.comp
    (f := fun p => (Φ (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk_overlap hΦ_an ht_an)

private def opCompDgood_overlap {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private theorem h4c2_opComp_good_props_overlap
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
    IsOpen (opCompDgood_overlap O1 O2 h i j) ∧
    f1IsConic (opCompDgood_overlap O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (opCompDgood_overlap O1 O2 h i j) ∧
    (∀ q ∈ opCompDgood_overlap O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2)) ∧
    (∀ q ∈ opCompDgood_overlap O1 O2 h i j,
      let y' := f1PhaseToContact q
      let y := Φ_c y'
      AtlasInChart O2.OY (h.f (i, y)) j ∧ ΦInv_c y = y' ∧ h.unit i j y ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ opCompDgood_overlap O1 O2 h i j →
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
  have hDomInv := h4c2_isOpen_atlasInChart_hol_overlap (g := fun y' => h.fInv (j, y')) hAt1 (hVtgt j).1
    (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4c2_isOpen_atlasInChart_hol_overlap (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Φ_c y' ∈ h.Vsrc i}
  let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ ΦInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1
  have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t,
      AtlasInChart O2.OY (h.f (i, Φ_c y')) j ∧ ΦInv_c (Φ_c y') = y' ∧ Φ_c y' ∈ B_s := by
    intro y' ⟨⟨hy'V, hy'In⟩, hyV⟩
    have hmInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y') (i, Φ_c y') :=
      ⟨(j, y'), h4c2_atlasSame_refl_overlap hAt2 ((hVtgt j).2 hy'V), hy'V, ⟨hy'In, rfl⟩⟩
    have hmFwd := (hbij (i, Φ_c y') (j, y')).mpr hmInv
    have hcoord := h4c2_atlasMapsTo_coord_overlap hAt1 hAt2 hf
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
      ⟨(i, y), h4c2_atlasSame_refl_overlap hAt1 ((hVsrc i).2 hyV), hyV, ⟨hyIn, rfl⟩⟩
    have hmInv := (hbij (i, y) (j, ΦInv_c y)).mp hmFwd
    have hcoord := h4c2_atlasMapsTo_coord_overlap hAt2 hAt1 hfInv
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
    have h1 := (h4c2_f1ContactSymplect_analytic_overlap hC2a hBto hΦ_an hc_an hc_ne).continuousOn.mono hQ_sub
    exact h1.congr fun q _ => hOp_eq q
  have hPre_open : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    (h4c2_continuousOn_f1PhaseToContact_overlap.mono (hUOp2o j).2.2).isOpen_inter_preimage (hUOp2o j).1 hBto
  have hDgood_eq : opCompDgood_overlap O1 O2 h i j =
      {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by
    ext q; simp only [opCompDgood_overlap, opCompDtgt, B_t, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]; tauto
  have hDgood_o : IsOpen (opCompDgood_overlap O1 O2 h i j) := by
    rw [hDgood_eq]; exact hOp_cont_Bt.isOpen_inter_preimage hPre_open (hUOp1o i).1
  have hDgood_c : f1IsConic (opCompDgood_overlap O1 O2 h i j) := fun q hq c hc => by
    refine ⟨⟨(hUOp2o j).2.1 q hq.1.1 c hc, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [h4c2_f1PhaseToContact_smul_overlap _ hc] using hq.1.2.1
    · simpa only [h4c2_f1PhaseToContact_smul_overlap _ hc] using hq.1.2.2.1
    · rw [hOp_eq, h4c2_f1ContactSymplect_smul_overlap _ _ q hc, ← hOp_eq]
      exact (hUOp1o i).2 _ hq.1.2.2.2 c hc
    · simpa only [h4c2_f1PhaseToContact_smul_overlap _ hc] using hq.2
  refine ⟨hDgood_o, hDgood_c,
    hOp_cont_Bt.mono (fun q hq => by rw [hDgood_eq] at hq; exact hq.1),
    fun q _ c hc => by rw [hOp_eq, h4c2_f1ContactSymplect_smul_overlap _ _ q hc, ← hOp_eq],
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
    have h1 := h4c2_f1ContactToPhase_smul_overlap (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹
    rw [h4c2_f1ContactToPhase_phaseToContact_overlap hq1_0, inv_mul_cancel₀ hq1_0] at h1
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
    rw [h4c2_f1ContactToPhase_smul_overlap, inv_mul_cancel₀ hne] at hsc; exact hsc
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWo.preimage (h4c2_continuous_f1ContactToPhase_overlap.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp
    ((hUOp1o i).1.preimage (h4c2_continuous_f1ContactToPhase_overlap.comp (continuous_id.prodMk continuous_const)))
    (Φ_c (f1PhaseToContact q1)) hU1_emb
  let r1 : ℝ := min (min r_bt r_bs) (min r_w r_u)
  have hr1 : 0 < r1 := by positivity
  have hr1_bt : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr_bt_sub
  have hr1_bs : Metric.ball (Φ_c (f1PhaseToContact q1)) r1 ⊆ B_s :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_bs_sub
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear_overlap
  refine ⟨r1, hr1, hΦ_an.mono hr1_bt, hΦInv_an.mono hr1_bs, hc_an.mono hr1_bt,
    hc_ne _ hy1_bt, fun y hy => hΦ_cont_eq y (hr1_bt hy), ?_, ?_, ?_, ?_, fun q _ => hOp_eq q⟩
  · filter_upwards [hBto.mem_nhds hy1_bt] with y hy; exact (hBt_fwd y hy).2.1
  · filter_upwards [hBso.mem_nhds hy1_bs] with z hz; exact (hBs_inv z hz).2.1
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2_overlap, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ W :=
      hr_w_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqb)
    have hsc := hWc _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul_overlap, mul_one, h4c2_f1ContactToPhase_phaseToContact_overlap hq.1] at hsc
    exact hsc
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2_overlap, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ O1.UOp i :=
      hr_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
    have hsc := (hUOp1o i).2 _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul_overlap, mul_one, h4c2_f1ContactToPhase_phaseToContact_overlap hq.1] at hsc
    exact hsc

private theorem h4c2_opCompPhaseMap_overlap_overlap
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hq : q ∈ opCompDov O1 O2 h i1 i2 j1 j2)
    (hg1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hg2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2)
    (hu1 : h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1) ≠ 0) :
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) =
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  let y1' := f1PhaseToContact q
  let y2' := O2.phiY j1 j2 y1'
  let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, y2')) i2
  have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1
  have hy1'_oy : y1' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1
  have hcy2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y1' hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
    rw [hCon2.1.2.1 j1 y1' ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hsame_t : AtlasSame O2.OY O2.phiY (j1, y1') (j2, y2') := ⟨hy1'_oy, rfl⟩
  have hsame_s : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) := by
    have hfI := hfInv.1 (j1, y1') (j2, y2') hq.2.1 hq.2.2.1 hsame_t
    exact h4c2_atlasSame_trans_overlap hAt1
      (h4c2_atlasSame_symm_overlap hAt1 ⟨hq.2.2.2.1, rfl⟩)
      (h4c2_atlasSame_trans_overlap hAt1 hfI ⟨hq.2.2.2.2.1, rfl⟩)
  have hcy1_ne : O1.cY i1 i2 y1 ≠ 0 := by
    have hmul := hCon1.1.2.2 i1 i2 i1 y1 hsame_s.1 (hAt1.2.2.2.2.1 i1 i2 hsame_s.1)
    rw [hCon1.1.2.1 i1 y1 ((hAt1.2.1 i1 i2).2 hsame_s.1)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hg1' : y1 ∈ h.Vsrc i1 := hg1
  have hg2' : y2 ∈ h.Vsrc i2 := hg2
  have hy1_id : O1.phiY i1 i1 y1 = y1 := (hAt1.2.2.1 i1).2 y1 (hVsrc i1 hg1')
  have hy2_id : O1.phiY i2 i2 y2 = y2 := (hAt1.2.2.1 i2).2 y2 (hVsrc i2 hg2')
  have hy1'_id : O2.phiY j1 j1 y1' = y1' := (hAt2.2.2.1 j1).2 y1' (hVtgt j1 hq.2.1)
  have hy2'_id : O2.phiY j2 j2 y2' = y2' := (hAt2.2.2.1 j2).2 y2' (hVtgt j2 hq.2.2.1)
  have hfwd1 : AtlasInChart O2.OY (h.f (i1, y1)) j1 ∧ atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' := by
    have hm := (hbij (i1, y1) (j1, y1')).mpr
      ⟨(j1, y1'), h4c2_atlasSame_refl_overlap hAt2 (hVtgt j1 hq.2.1), hq.2.1, ⟨hq.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_overlap hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i1, y1) i1 from by rw [AtlasInChart, (hAt1.2.2.1 i1).1]; exact hVsrc i1 hg1')
      (by simp only [atlasCoord, hy1_id]; exact hg1')
      (show AtlasInChart O2.OY (j1, y1') j1 from by rw [AtlasInChart, (hAt2.2.2.1 j1).1]; exact hVtgt j1 hq.2.1)
      hm
    simpa only [atlasCoord, hy1_id, hy1'_id] using hc
  have hfwd2 : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by
    have hm := (hbij (i2, y2) (j2, y2')).mpr
      ⟨(j2, y2'), h4c2_atlasSame_refl_overlap hAt2 (hVtgt j2 hq.2.2.1), hq.2.2.1, ⟨hq.2.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord_overlap hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i2, y2) i2 from by rw [AtlasInChart, (hAt1.2.2.1 i2).1]; exact hVsrc i2 hg2')
      (by simp only [atlasCoord, hy2_id]; exact hg2')
      (show AtlasInChart O2.OY (j2, y2') j2 from by rw [AtlasInChart, (hAt2.2.2.1 j2).1]; exact hVtgt j2 hq.2.2.1)
      hm
    simpa only [atlasCoord, hy2_id] using hc.1
  have hcoc := hunit_coc i1 i2 j1 j2 y1 y2 hg1' hg2' hsame_s hfwd1.1 hfwd2
  rw [hfwd1.2] at hcoc
  have hphi2_p2c : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = y2' :=
    h4c2_f1PhaseToContact_contactToPhase_overlap _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
  have h1_p2c : f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q) = y1 :=
    h4c2_f1PhaseToContact_contactToPhase_overlap _ (mul_ne_zero hu1 hq0)
  have hscal : (O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0) =
      h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0) := by
    field_simp [hcy1_ne, hcy2_ne]
    calc h.unit i1 j1 y1 * O2.cY j1 j2 y1'
        = O2.cY j1 j2 y1' * h.unit i1 j1 y1 := mul_comm _ _
      _ = h.unit i2 j2 y2 * O1.cY i1 i2 y1 := hcoc.symm
      _ = O1.cY i1 i2 y1 * h.unit i2 j2 y2 := mul_comm _ _
  change f1ContactToPhase (O1.phiY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))
      ((O1.cY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))⁻¹ *
        (opCompPhaseMap O1 h i1 j1 q).2 0) =
    f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2
        (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2 0)
  rw [h1_p2c, hphi2_p2c, hsame_s.2]
  exact congrArg (f1ContactToPhase y2) hscal

private lemma h4c2c_ov_continuousOn_f1PhaseToContact_overlap :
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

private lemma h4c2c_ov_continuous_f1ContactToPhase_overlap :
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

private theorem h4c2c_transition_phase_laws_overlap {Lam : ℂ} {κ : Type} {O : IndependentOperatorTuple κ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : κ) :
    let χ := f1ContactSymplect (O.phiY i j) (O.cY i j)
    ContinuousOn χ (O.OOp i j) ∧
    (∀ q ∈ O.OOp i j, f1PhaseToContact (χ q) = O.phiY i j (f1PhaseToContact q)) ∧
    (∀ q ∈ O.OOp i j, ∀ s : ℂ, s ≠ 0 → χ (q.1, s • q.2) = ((χ q).1, s • (χ q).2)) := by
  intro χ
  obtain ⟨hSQ, _, _, _, hSector, hOverlap, _, _, _, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hMaps := (hOverlap i j).1
  have hSub : O.OOp i j ⊆ f1ConicSector := ((hSQ.2.1 i j).2.2).trans (hSector i).1
  have hc : ∀ y ∈ O.OY i j, O.cY i j y ≠ 0 := by
    intro y hy
    have h := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 _ _ hy)
    rw [hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h
    intro h0
    rw [h0, mul_zero] at h
    exact one_ne_zero h.symm
  have hqCont := h4c2c_ov_continuousOn_f1PhaseToContact_overlap.mono hSub
  have hPhi := (hAt.2.2.2.1 i j).continuousOn.comp hqCont hMaps
  have hUnit := (hCon.1.1 i j).continuousOn.comp hqCont hMaps
  have ht : ContinuousOn (fun q : F1PhasePt => (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)
      (O.OOp i j) :=
    (hUnit.inv₀ fun _ hq => hc _ (hMaps hq)).mul (((continuous_apply 0).comp continuous_snd).continuousOn)
  refine ⟨h4c2c_ov_continuous_f1ContactToPhase_overlap.comp_continuousOn (hPhi.prodMk ht), ?_, ?_⟩
  · intro q hq
    exact h4c2_f1PhaseToContact_contactToPhase_overlap _
      (mul_ne_zero (inv_ne_zero (hc _ (hMaps hq))) (hSub hq))
  · exact fun q _ s hs => h4c2_f1ContactSymplect_smul_overlap _ _ q hs

private theorem h4c2c_pair_overlap_domain_overlap
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (hAllGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_overlap O1 O2 h i j)
    (i1 i2 : ι) (j1 j2 : κ) :
    let D := opCompDov O1 O2 h i1 i2 j1 j2
    let χ1 := f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)
    let χ2 := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
    D ⊆ opCompDgood_overlap O1 O2 h i1 j1 ∧
    Set.MapsTo χ2 D (opCompDgood_overlap O1 O2 h i2 j2) ∧
    Set.MapsTo (opCompPhaseMap O1 h i1 j1) D (O1.OOp i1 i2) ∧
    IsOpen D ∧ f1IsConic D ∧ D ⊆ f1ConicSector ∧
    Set.EqOn (fun q => χ1 (opCompPhaseMap O1 h i1 j1 q))
      (fun q => opCompPhaseMap O1 h i2 j2 (χ2 q)) D := by
  intro D χ1 χ2
  have hχ2 := h4c2c_transition_phase_laws_overlap hO2 j1 j2
  obtain ⟨hSQ1, _, _, hDarb1, _, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
  obtain ⟨hSQ2, _, _, hDarb2, hSec2, hOverlap2, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hForward, hReverse, hDiff, hContact, hUnit, _⟩ := hArr
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hCal1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hCal2.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hCal1.1.2.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hCal2.1.2.1
  have hBij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p := fun p q =>
    ⟨hForward p q, hReverse p q⟩
  have hGO := h4c2_opComp_good_props_overlap hC2a hAt1 hAt2 hDarb1 hDarb2 hSQ1.1
    (fun j => ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩)
    hS.1 hT.1 hF hI hBij (fun i j => (hDiff i j).1) hContact
  have hSector : O2.OOp j1 j2 ⊆ f1ConicSector := ((hSQ2.2.1 j1 j2).2.2).trans (hSec2 j1).1
  have hIncl1 : D ⊆ opCompDgood_overlap O1 O2 h i1 j1 := by
    intro q hq
    exact hAllGood i1 j1 ⟨(hSQ2.2.1 j1 j2).2.2 hq.1, hq.2.1, hq.2.2.2.1,
      (hSQ1.2.1 i1 i2).2.2 hq.2.2.2.2.2.1⟩
  have hIncl2 : Set.MapsTo χ2 D (opCompDgood_overlap O1 O2 h i2 j2) := by
    intro q hq
    apply hAllGood
    refine ⟨(hSQ2.2.1 j2 j1).2.2 ((hOverlap2 j1 j2).2 hq.1), ?_, ?_, hq.2.2.2.2.2.2⟩
    · rw [hχ2.2.1 q hq.1]; exact hq.2.2.1
    · rw [hχ2.2.1 q hq.1]; exact hq.2.2.2.2.1
  have hInclS : Set.MapsTo (opCompPhaseMap O1 h i1 j1) D (O1.OOp i1 i2) :=
    fun _ hq => hq.2.2.2.2.2.1
  let G := O2.OOp j1 j2 ∩ opCompDgood_overlap O1 O2 h i1 j1
  let G' := G ∩ (χ2 ⁻¹' opCompDgood_overlap O1 O2 h i2 j2)
  have hSet : D = G' ∩ opCompPhaseMap O1 h i1 j1 ⁻¹' O1.OOp i1 i2 := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨⟨hq.1, hIncl1 hq⟩, hIncl2 hq⟩, hInclS hq⟩
    · rintro ⟨⟨⟨hq, hq1⟩, hq2⟩, hs⟩
      refine ⟨hq, hq1.1.2.1, ?_, hq1.1.2.2.1, ?_, hs, hq2.1.2.2.2⟩
      · have h := hq2.1.2.1
        rw [hχ2.2.1 q hq] at h
        exact h
      · have h := hq2.1.2.2.1
        rw [hχ2.2.1 q hq] at h
        exact h
  have hGo : IsOpen G := (hSQ2.2.1 j1 j2).1.inter (hGO i1 j1).1
  have hG'o : IsOpen G' :=
    (hχ2.1.mono inter_subset_left).isOpen_inter_preimage hGo (hGO i2 j2).1
  have hDopen : IsOpen D := by
    rw [hSet]
    exact ((hGO i1 j1).2.2.1.mono
      (inter_subset_left.trans inter_subset_right)).isOpen_inter_preimage hG'o (hSQ1.2.1 i1 i2).1
  have hDconic : f1IsConic D := by
    intro q hq s hs
    rw [hSet] at hq ⊢
    refine ⟨⟨⟨(hSQ2.2.1 j1 j2).2.1 q hq.1.1.1 s hs, (hGO i1 j1).2.1 q hq.1.1.2 s hs⟩, ?_⟩, ?_⟩
    · change χ2 (q.1, s • q.2) ∈ opCompDgood_overlap O1 O2 h i2 j2
      have hScale : χ2 (q.1, s • q.2) = ((χ2 q).1, s • (χ2 q).2) := hχ2.2.2 q hq.1.1.1 s hs
      rw [hScale]
      exact (hGO i2 j2).2.1 _ hq.1.2 s hs
    · change opCompPhaseMap O1 h i1 j1 (q.1, s • q.2) ∈ O1.OOp i1 i2
      rw [(hGO i1 j1).2.2.2.1 q hq.1.1.2 s hs]
      exact (hSQ1.2.1 i1 i2).2.1 _ hq.2 s hs
  refine ⟨hIncl1, hIncl2, hInclS, hDopen, hDconic, fun _ hq => hSector hq.1, ?_⟩
  intro q hq
  have hy2 := (hIncl2 hq).2
  rw [hχ2.2.1 q hq.1] at hy2
  exact h4c2_opCompPhaseMap_overlap_overlap hAt1 hAt2 hCon1 hCon2
    (fun j k => ⟨((hSQ2.2.1 j k).2.2).trans (hSec2 j).1, (hOverlap2 j k).1⟩)
    (fun i => (hS.1 i).2) (fun j => (hT.1 j).2) hF hI hBij
    (fun i i' j j' x x' hx hx' hs hj hj' => (hUnit i i' j j' x x' hx hx' hs hj hj').1)
    hq (hIncl1 hq).2 hy2 ((hGO i1 j1).2.2.2.2.1 _ (hIncl1 hq)).2.2

private theorem h4c2c_cross_pair_phase_overlap
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (i : ι) (j1 j2 : κ) {q : F1PhasePt}
    (hq : q ∈ O2.OOp j1 j2) (hy : f1PhaseToContact q ∈ h.Vtgt j1)
    (hPair : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ opCompDgood_overlap O1 O2 h i j2) :
    q ∈ opCompDgood_overlap O1 O2 h i j1 ∧
    opCompPhaseMap O1 h i j1 q =
      opCompPhaseMap O1 h i j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  have hχ := h4c2c_transition_phase_laws_overlap hO2 j1 j2
  obtain ⟨hSQ1, _, _, hDarb1, _, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
  obtain ⟨hSQ2, _, _, hDarb2, hSec2, hOv2, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hForward, hReverse, hDiff, hContact, hCoc, _⟩ := hArr
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hCal1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hCal2.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hCal1.1.2.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hCal2.1.2.1
  let χ := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
  let y := f1PhaseToContact q
  let y' := O2.phiY j1 j2 y
  let x := atlasCoord O1.phiY (h.fInv (j2, y')) i
  have hC := hχ.2.1 q hq
  have hy' : y' ∈ h.Vtgt j2 := by
    have hY := hPair.1.2.1
    rw [hC] at hY
    exact hY
  have hIx : AtlasInChart O1.OY (h.fInv (j2, y')) i := by
    have hX := hPair.1.2.2.1
    rw [hC] at hX
    exact hX
  have hx : x ∈ h.Vsrc i := by
    have hX := hPair.2
    rw [hC] at hX
    exact hX
  have hyO : y ∈ O2.OY j1 j2 := (hOv2 j1 j2).1 hq
  have hSameT : AtlasSame O2.OY O2.phiY (j1, y) (j2, y') := ⟨hyO, rfl⟩
  have hInvSame := hI.1 _ _ hy hy' hSameT
  obtain ⟨hIx1, hx1⟩ := h4c2_atlasInChart_of_same_overlap hAt1 (h4c2_atlasSame_symm_overlap hAt1 hInvSame) hIx
  have hUse := h4c2_opComp_good_props_overlap hC2a hAt1 hAt2 hDarb1 hDarb2 hSQ1.1
    (fun j => ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩)
    hS.1 hT.1 hF hI (fun p q' => ⟨hForward p q', hReverse p q'⟩)
    (fun a b => (hDiff a b).1) hContact i j2
  have hForward2 := hUse.2.2.2.2.1 (χ q) hPair
  change AtlasInChart O2.OY (h.f (i, atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (χ q))) i)) j2 ∧
    atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (χ q))) i)) j2 =
      f1PhaseToContact (χ q) ∧
    h.unit i j2 (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (χ q))) i) ≠ 0 at hForward2
  rw [show f1PhaseToContact (χ q) = y' from hC] at hForward2
  have hRep2 : AtlasSame O2.OY O2.phiY (h.f (i, x)) (j2, y') := ⟨hForward2.1, hForward2.2.1⟩
  have hRep1 := h4c2_atlasSame_trans_overlap hAt2 hRep2 (h4c2_atlasSame_symm_overlap hAt2 hSameT)
  have hxU := (hS.1 i).2 hx
  have hRefx : AtlasSame O1.OY O1.phiY (i, x) (i, x) :=
    ⟨by rw [(hAt1.2.2.1 i).1]; exact hxU, (hAt1.2.2.1 i).2 x hxU⟩
  have hcY : O2.cY j1 j2 y ≠ 0 := by
    have h' := hCon2.1.2.2 j1 j2 j1 y hyO (hAt2.2.2.2.2.1 _ _ hyO)
    rw [hCon2.1.2.1 j1 y ((hAt2.2.1 j1 j2).2 hyO)] at h'
    intro h0
    rw [h0, mul_zero] at h'
    exact one_ne_zero h'.symm
  have hScale := (hCoc i i j1 j2 x x hx hx hRefx hRep1.1 hRep2.1).1
  change h.unit i j2 x * O1.cY i i x =
    O2.cY j1 j2 (atlasCoord O2.phiY (h.f (i, x)) j1) * h.unit i j1 x at hScale
  rw [hCon1.1.2.1 i x hxU, mul_one, show atlasCoord O2.phiY (h.f (i, x)) j1 = y from hRep1.2] at hScale
  have hEq : opCompPhaseMap O1 h i j1 q = opCompPhaseMap O1 h i j2 (χ q) := by
    change f1ContactToPhase (atlasCoord O1.phiY (h.fInv (j1, y)) i)
      (h.unit i j1 (atlasCoord O1.phiY (h.fInv (j1, y)) i) * q.2 0) =
      f1ContactToPhase (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (χ q))) i)
        (h.unit i j2 (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (χ q))) i) * (χ q).2 0)
    rw [show atlasCoord O1.phiY (h.fInv (j1, y)) i = x from hx1,
      show f1PhaseToContact (χ q) = y' from hC]
    change f1ContactToPhase x (h.unit i j1 x * q.2 0) =
      f1ContactToPhase x (h.unit i j2 x * ((O2.cY j1 j2 y)⁻¹ * q.2 0))
    congr 1
    rw [hScale]
    field_simp [hcY]
  refine ⟨⟨⟨(hSQ2.2.1 j1 j2).2.2 hq, hy, hIx1, hEq.symm ▸ hPair.1.2.2.2⟩, ?_⟩, hEq⟩
  have hX : atlasCoord O1.phiY (h.fInv (j1, y)) i = x := hx1
  rw [hX]
  exact hx

private theorem h4c2c_pair_symbol_trans_overlap {U : Set F1PhasePt} {P Q R : F1ZSym}
    (hPQ : f1ZEqOn U P Q) (hQR : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (hPQ d q hq).trans (hQR d q hq)

private lemma h4c2c_pair_local_comp_overlap {D1 D2 D3 : Set F1PhasePt}
    {psi1 psi2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap D1 D2 psi1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap D2 D3 psi2 (fun f q => f (Φ2 q)))
    (hm2 : Set.MapsTo Φ2 D3 D2) :
    f1IsLocalOpMap D1 D3 (fun P => psi2 (psi1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    h4c2c_pair_symbol_trans_overlap (h2.1 _ _ h1.2.1) h2.2.1,
    fun P Q => h4c2c_pair_symbol_trans_overlap (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
    fun c P => h4c2c_pair_symbol_trans_overlap (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
    fun m P hP => ?_,
    fun m n P Q hP hQ => ?_,
    fun m P hP => ?_⟩
  · have h1P := h1.2.2.2.2.1 m P hP
    have h2P := h2.2.2.2.2.1 m (psi1 P) h1P.1
    exact ⟨h2P.1, fun q hq => by
      rw [h2P.2 q hq]; dsimp only; exact h1P.2 (Φ2 q) (hm2 hq)⟩
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    have h1Q := (h1.2.2.2.2.1 n Q hQ).1
    exact h4c2c_pair_symbol_trans_overlap (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
      (h2.2.2.2.2.2.1 m n (psi1 P) (psi1 Q) h1P h1Q)
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    exact h4c2c_pair_symbol_trans_overlap (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
      (h2.2.2.2.2.2.2 m (psi1 P) h1P)

private lemma h4c2c_pair_sheaf_comp_overlap {D1 D2 D3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2 : IsOpen D2) (hD2c : f1IsConic D2)
    (hΦ1_cont : ContinuousOn Φ1 D2)
    (hΦ1_hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2_maps : Set.MapsTo Φ2 D3 D2)
    (h1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (h2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) := by
  intro V1 V3 hV1o hV1c hV1s hV3o hV3c hV3s hmaps
  let V2 : Set F1PhasePt := D2 ∩ Φ1 ⁻¹' V1
  have hV2o : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hD2 hV1o
  have hV2c : f1IsConic V2 := fun q ⟨hq2, hq1⟩ c hc =>
    ⟨hD2c q hq2 c hc, by change Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_hom q hq2 c hc]; exact hV1c _ hq1 c hc⟩
  have hV2s : V2 ⊆ D2 := Set.inter_subset_left
  have hm1 : Set.MapsTo Φ1 V2 V1 := fun _ h => h.2
  have hm2 : Set.MapsTo Φ2 V3 V2 := fun q hq => ⟨hΦ2_maps (hV3s hq), hmaps hq⟩
  exact h4c2c_pair_local_comp_overlap (h1 V1 V2 hV1o hV1c hV1s hV2o hV2c hV2s hm1)
    (h2 V2 V3 hV2o hV2c hV2s hV3o hV3c hV3s hm2) hm2

private theorem h4c2c_pair_sheaf_restrict_overlap {Us Ut Vs Vt : Set F1PhasePt}
    {k : F1ZSym → F1ZSym} {Φ Ψ : F1PhasePt → F1PhasePt}
    (hK : f1IsSheafLocalOpMap Us Ut k Φ)
    (hS : Vs ⊆ Us) (hT : Vt ⊆ Ut)
    (hEq : Set.EqOn Ψ Φ Vt) : f1IsSheafLocalOpMap Vs Vt k Ψ := by
  intro Ws Wt hWso hWsc hs hWto hWtc ht hm
  have hm' : Set.MapsTo Φ Wt Ws := by
    intro q hq
    rw [← hEq (ht hq)]
    exact hm hq
  obtain ⟨hLoc, hOne, hAdd, hSmul, hPrincipal, hProd, hAdj⟩ :=
    hK Ws Wt hWso hWsc (hs.trans hS) hWto hWtc (ht.trans hT) hm'
  refine ⟨hLoc, hOne, hAdd, hSmul, ?_, hProd, hAdj⟩
  intro m P hP
  obtain ⟨hA, hp⟩ := hPrincipal m P hP
  exact ⟨hA, fun q hq => (hp q hq).trans (congrArg (f1Principal m P) (hEq (ht hq)).symm)⟩

private def h4c2c_isPairIntertwiner_overlap {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (k : ι → κ → F1ZSym → F1ZSym) (i1 i2 : ι) (j1 j2 : κ) (T : F1ZSym) : Prop :=
  let D := opCompDov O1 O2 h i1 i2 j1 j2
  f1ZIsAnalytic 0 D T ∧ f1FirstUnitClass D T ∧
  f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 T) T) f1ZOne ∧
  f1ZEqOn D (f1ZProd 0 0 T (f1ZAdjoint 0 T)) f1ZOne ∧
  ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O1.UOp i2 →
    IsOpen Vt → f1IsConic Vt → Vt ⊆ D →
    Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) Vt Vs →
    ∀ m P, f1ZIsAnalytic m Vs P →
      f1ZEqOn Vt (k i1 j1 (O1.phiOp i1 i2 P))
        (f1ZProd m 0 (f1ZProd 0 m T (O2.phiOp j1 j2 (k i2 j2 P))) (f1ZAdjoint 0 T))

private theorem h4c2c_pair_intertwiners_overlap
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin} {k : ι → κ → F1ZSym → F1ZSym}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (hAllGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_overlap O1 O2 h i j)
    (hK : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (k i j)
      (opCompPhaseMap O1 h i j)) :
    ∃ T : ι → ι → κ → κ → F1ZSym, ∀ i1 i2 j1 j2,
      h4c2c_isPairIntertwiner_overlap O1 O2 h k i1 i2 j1 j2 (T i1 i2 j1 j2) := by
  classical
  have hData : ∀ i1 i2 j1 j2, ∃ T, h4c2c_isPairIntertwiner_overlap O1 O2 h k i1 i2 j1 j2 T := by
    intro i1 i2 j1 j2
    let D := opCompDov O1 O2 h i1 i2 j1 j2
    let G := opCompDgood_overlap O1 O2 h i2 j2
    let χ1 := f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)
    let χ2 := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
    let Φ := fun q => opCompPhaseMap O1 h i2 j2 (χ2 q)
    obtain ⟨hD1, hD2, hΦ1, hDo, hDc, hDs, hComm⟩ :=
      h4c2c_pair_overlap_domain_overlap hC2a hO1 hO2 hArr hAllGood i1 i2 j1 j2
    have hχ1 := h4c2c_transition_phase_laws_overlap hO1 i1 i2
    have hCross (q : F1PhasePt) (hq : q ∈ D) :
        q ∈ opCompDgood_overlap O1 O2 h i2 j1 ∧ opCompPhaseMap O1 h i2 j1 q = Φ q :=
      h4c2c_cross_pair_phase_overlap hC2a hO1 hO2 hArr i2 j1 j2 hq.1 hq.2.1 (hD2 hq)
    obtain ⟨hSQ1, hTr1, _, hDarb1, hSec1, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
    obtain ⟨hSQ2, hTr2, _, hDarb2, hSec2, _, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
    obtain ⟨_, _, _, _, hS, hT, hF, hI, hForward, hReverse, hDiff, hContact, _, _⟩ := hArr
    have hGO := h4c2_opComp_good_props_overlap hC2a hCal1.1.1 hCal2.1.1 hDarb1 hDarb2 hSQ1.1
      (fun j => ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩)
      hS.1 hT.1 hF hI (fun p q => ⟨hForward p q, hReverse p q⟩) (fun i j => (hDiff i j).1) hContact
    have hRightSecond : f1IsSheafLocalOpMap G D (O2.phiOp j1 j2) χ2 :=
      h4c2c_pair_sheaf_restrict_overlap (hTr2 j1 j2) (fun _ hq => hq.1.1) (fun _ hq => hq.1)
        (fun _ _ => rfl)
    have hRightFirst : f1IsSheafLocalOpMap (O1.UOp i2) G (k i2 j2) (opCompPhaseMap O1 h i2 j2) :=
      h4c2c_pair_sheaf_restrict_overlap (hK i2 j2) Subset.rfl (fun _ hq => hq.1) (fun _ _ => rfl)
    have hRight : f1IsSheafLocalOpMap (O1.UOp i2) D (fun P => O2.phiOp j1 j2 (k i2 j2 P)) Φ :=
      h4c2c_pair_sheaf_comp_overlap (hGO i2 j2).1 (hGO i2 j2).2.1 (hGO i2 j2).2.2.1 (hGO i2 j2).2.2.2.1
        hD2 hRightFirst hRightSecond
    have hLeftSecond : f1IsSheafLocalOpMap (O1.OOp i1 i2) D (k i1 j1) (opCompPhaseMap O1 h i1 j1) :=
      h4c2c_pair_sheaf_restrict_overlap (hK i1 j1) (hSQ1.2.1 i1 i2).2.2 (fun _ hq => (hD1 hq).1)
        (fun _ _ => rfl)
    have hLeft' := h4c2c_pair_sheaf_comp_overlap (hSQ1.2.1 i1 i2).1 (hSQ1.2.1 i1 i2).2.1
      hχ1.1 hχ1.2.2 hΦ1 (hTr1 i1 i2) hLeftSecond
    have hLeft : f1IsSheafLocalOpMap (O1.UOp i2) D (fun P => k i1 j1 (O1.phiOp i1 i2 P)) Φ :=
      h4c2c_pair_sheaf_restrict_overlap hLeft' Subset.rfl Subset.rfl (fun q hq => (hComm hq).symm)
    have hCrossDom : D ⊆ opCompDgood_overlap O1 O2 h i2 j1 := fun q hq => (hCross q hq).1
    refine hC2a.2.2.2.2.2 (O1.UOp i2) D Φ
      (fun P => O2.phiOp j1 j2 (k i2 j2 P)) (fun P => k i1 j1 (O1.phiOp i1 i2 P))
      (hSQ1.1 i2).1 (hSQ1.1 i2).2 (hSec1 i2).1 hDo hDc hDs ?_ hRight hLeft
    intro q0 hq0
    obtain ⟨r, hr, ΦAn, ΦInvAn, hcAn, hc0, hCont, hL, hR, hTube1, hTube2, hPhase⟩ :=
      (hGO i2 j1).2.2.2.2.2 D hDo hDc hCrossDom q0 hq0
    exact ⟨r, _, _, _, hr, ΦAn, ΦInvAn, hcAn, hc0, hCont, hL, hR, hTube1, hTube2,
      fun q hq => (hCross q (hTube1 hq)).2.symm.trans (hPhase q hq)⟩
  choose T hT using hData
  exact ⟨T, hT⟩

theorem S_h_4c2c_independent_actual_overlap_units_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hContact : T_9_7_contact_lift_liouville_v1)
    (hTripleContact : T_g_5a_physical_triple_liouville_v1) :
    T_h_4c2c_independent_actual_overlap_units_v1 := by
  have hTriple := S_h_4c2c_independent_actual_triple_associators_v1_v1 hC2a
    (S_h_4c2c_independent_actual_triple_liouville_v1_v1 hC2a hContact) hTripleContact
  intro Lam ι κ O1 O2 rho E phi psi h A k hO1 hO2 hArrow
  have hForPairs := hArrow
  obtain ⟨hArr, _, _, _, hGoodSrc, hK⟩ := hForPairs
  have hGood : ∀ i j, opCompDtgt O1 O2 h i j ⊆ opCompDgood_overlap O1 O2 h i j :=
    fun i j _ hq => ⟨hq, hGoodSrc i j _ hq⟩
  obtain ⟨T, hT⟩ := h4c2c_pair_intertwiners_overlap hC2a hO1 hO2 hArr hGood hK
  refine ⟨T, hT, ?_⟩
  intro i1 i2 i3 j1 j2 j3
  obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ :=
    hTriple Lam ι κ O1 O2 rho E phi psi h A k T hO1 hO2 hArrow hT i1 i2 i3 j1 j2 j3
  exact hEq

end ProjectiveTwistorEinsteinGerms.Cards

end
