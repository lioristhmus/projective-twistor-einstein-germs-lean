module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantize_prescribed_moving_cells_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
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
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticSquareRoot
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix
open scoped Topology BigOperators Matrix Classical
open scoped Topology BigOperators Matrix Classical Nat

private theorem h4c2_analyticAt_prodMk_cells {E F G : Type*}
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

private theorem h4c2_f1ZEqOn_mono_cells {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private theorem h4c2_f1ZIsAnalytic_mono_cells {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

private lemma h4c2_h2ToP9_p9ToH2_cells (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4c2_p9ToH2_h2ToP9_cells (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4c2_p9ToH2_linear_cells :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2_cells
      right_inv := h4c2_p9ToH2_h2ToP9_cells
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private lemma h4c2_norm_p9ToH2_cells (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private theorem h4c2_f1PhaseToContact_contactToPhase_cells (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact_cells {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul_cells (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_cells (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_f1ContactSymplect_smul_cells (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul_cells _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul_cells]
  congr 1; ring

private lemma h4c2_continuousOn_f1PhaseToContact_cells :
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

private lemma h4c2_continuous_f1ContactToPhase_cells :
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

private lemma h4c2_an_fst_cells (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_snd_cells (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_pair_fst_cells (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private lemma h4c2_an_pair_snd_cells (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private lemma h4c2_analyticAt_f1PhaseToContact_cells {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst_cells 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst_cells 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd_cells 1 q).fun_div (h4c2_an_snd_cells 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd_cells 2 q).fun_div (h4c2_an_snd_cells 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst_cells 2 q

private lemma h4c2_analyticAt_c2p_cells (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk_cells ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst_cells 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst_cells 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst_cells 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd_cells p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd_cells p).fun_mul (h4c2_an_pair_fst_cells 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd_cells p).fun_mul (h4c2_an_pair_fst_cells 3 p)

private lemma h4c2_atlasSame_refl_cells {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private theorem h4c2_atlasSame_symm_cells {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans_cells {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same_cells {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans_cells hAt (h4c2_atlasSame_symm_cells hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma h4c2_atlasSame_coord_cells {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (hj : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private theorem h4c2_atlasMapsTo_coord_cells {ι κ : Type}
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
    h4c2_atlasSame_trans_cells hAt1 (h4c2_atlasSame_symm_cells hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans_cells hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same_cells hAt2 (h4c2_atlasSame_symm_cells hAt2 hsame2) hj

private theorem h4c2_isOpen_atlasInChart_hol_cells {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
      (h4c2_atlasInChart_of_same_cells hAt (h4c2_atlasSame_coord_cells hk_x) hxj).1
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

private theorem h4c2_f1ContactSymplect_analytic_cells (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc : AnalyticOnNhd ℂ c B)
    (hc_ne : ∀ y ∈ B, c y ≠ 0) :
    AnalyticOnNhd ℂ (f1ContactSymplect Φ c) {q ∈ f1ConicSector | f1PhaseToContact q ∈ B} := by
  intro q ⟨hq0, hqB⟩
  have hp2c_an : AnalyticAt ℂ f1PhaseToContact q := h4c2_analyticAt_f1PhaseToContact_cells hq0
  have hΦ_an : AnalyticAt ℂ (Φ ∘ f1PhaseToContact) q :=
    (hΦ _ hqB).comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    (((hc _ hqB).inv (hc_ne _ hqB)).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (Φ (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p_cells _
  have _ := hBo
  exact hc2p_an.comp
    (f := fun p => (Φ (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk_cells hΦ_an ht_an)

private def opCompDgood_cells {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private theorem h4c2_opComp_good_props_cells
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
    IsOpen (opCompDgood_cells O1 O2 h i j) ∧
    f1IsConic (opCompDgood_cells O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (opCompDgood_cells O1 O2 h i j) ∧
    (∀ q ∈ opCompDgood_cells O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2)) ∧
    (∀ q ∈ opCompDgood_cells O1 O2 h i j,
      let y' := f1PhaseToContact q
      let y := Φ_c y'
      AtlasInChart O2.OY (h.f (i, y)) j ∧ ΦInv_c y = y' ∧ h.unit i j y ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ opCompDgood_cells O1 O2 h i j →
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
  have hDomInv := h4c2_isOpen_atlasInChart_hol_cells (g := fun y' => h.fInv (j, y')) hAt1 (hVtgt j).1
    (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4c2_isOpen_atlasInChart_hol_cells (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Φ_c y' ∈ h.Vsrc i}
  let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ ΦInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1
  have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t,
      AtlasInChart O2.OY (h.f (i, Φ_c y')) j ∧ ΦInv_c (Φ_c y') = y' ∧ Φ_c y' ∈ B_s := by
    intro y' ⟨⟨hy'V, hy'In⟩, hyV⟩
    have hmInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y') (i, Φ_c y') :=
      ⟨(j, y'), h4c2_atlasSame_refl_cells hAt2 ((hVtgt j).2 hy'V), hy'V, ⟨hy'In, rfl⟩⟩
    have hmFwd := (hbij (i, Φ_c y') (j, y')).mpr hmInv
    have hcoord := h4c2_atlasMapsTo_coord_cells hAt1 hAt2 hf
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
      ⟨(i, y), h4c2_atlasSame_refl_cells hAt1 ((hVsrc i).2 hyV), hyV, ⟨hyIn, rfl⟩⟩
    have hmInv := (hbij (i, y) (j, ΦInv_c y)).mp hmFwd
    have hcoord := h4c2_atlasMapsTo_coord_cells hAt2 hAt1 hfInv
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
    have h1 := (h4c2_f1ContactSymplect_analytic_cells hC2a hBto hΦ_an hc_an hc_ne).continuousOn.mono hQ_sub
    exact h1.congr fun q _ => hOp_eq q
  have hPre_open : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    (h4c2_continuousOn_f1PhaseToContact_cells.mono (hUOp2o j).2.2).isOpen_inter_preimage (hUOp2o j).1 hBto
  have hDgood_eq : opCompDgood_cells O1 O2 h i j =
      {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by
    ext q; simp only [opCompDgood_cells, opCompDtgt, B_t, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]; tauto
  have hDgood_o : IsOpen (opCompDgood_cells O1 O2 h i j) := by
    rw [hDgood_eq]; exact hOp_cont_Bt.isOpen_inter_preimage hPre_open (hUOp1o i).1
  have hDgood_c : f1IsConic (opCompDgood_cells O1 O2 h i j) := fun q hq c hc => by
    refine ⟨⟨(hUOp2o j).2.1 q hq.1.1 c hc, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [h4c2_f1PhaseToContact_smul_cells _ hc] using hq.1.2.1
    · simpa only [h4c2_f1PhaseToContact_smul_cells _ hc] using hq.1.2.2.1
    · rw [hOp_eq, h4c2_f1ContactSymplect_smul_cells _ _ q hc, ← hOp_eq]
      exact (hUOp1o i).2 _ hq.1.2.2.2 c hc
    · simpa only [h4c2_f1PhaseToContact_smul_cells _ hc] using hq.2
  refine ⟨hDgood_o, hDgood_c,
    hOp_cont_Bt.mono (fun q hq => by rw [hDgood_eq] at hq; exact hq.1),
    fun q _ c hc => by rw [hOp_eq, h4c2_f1ContactSymplect_smul_cells _ _ q hc, ← hOp_eq],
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
    have h1 := h4c2_f1ContactToPhase_smul_cells (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹
    rw [h4c2_f1ContactToPhase_phaseToContact_cells hq1_0, inv_mul_cancel₀ hq1_0] at h1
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
    rw [h4c2_f1ContactToPhase_smul_cells, inv_mul_cancel₀ hne] at hsc; exact hsc
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWo.preimage (h4c2_continuous_f1ContactToPhase_cells.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp
    ((hUOp1o i).1.preimage (h4c2_continuous_f1ContactToPhase_cells.comp (continuous_id.prodMk continuous_const)))
    (Φ_c (f1PhaseToContact q1)) hU1_emb
  let r1 : ℝ := min (min r_bt r_bs) (min r_w r_u)
  have hr1 : 0 < r1 := by positivity
  have hr1_bt : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr_bt_sub
  have hr1_bs : Metric.ball (Φ_c (f1PhaseToContact q1)) r1 ⊆ B_s :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_bs_sub
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear_cells
  refine ⟨r1, hr1, hΦ_an.mono hr1_bt, hΦInv_an.mono hr1_bs, hc_an.mono hr1_bt,
    hc_ne _ hy1_bt, fun y hy => hΦ_cont_eq y (hr1_bt hy), ?_, ?_, ?_, ?_, fun q _ => hOp_eq q⟩
  · filter_upwards [hBto.mem_nhds hy1_bt] with y hy; exact (hBt_fwd y hy).2.1
  · filter_upwards [hBso.mem_nhds hy1_bs] with z hz; exact (hBs_inv z hz).2.1
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2_cells, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ W :=
      hr_w_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqb)
    have hsc := hWc _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul_cells, mul_one, h4c2_f1ContactToPhase_phaseToContact_cells hq.1] at hsc
    exact hsc
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2_cells, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ O1.UOp i :=
      hr_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
    have hsc := (hUOp1o i).2 _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul_cells, mul_one, h4c2_f1ContactToPhase_phaseToContact_cells hq.1] at hsc
    exact hsc

/-- Local quantization of the inverse phase map induced by the same physical affine arrow.
The tube is centered over the given point of the comparison domain where the inverse
representative lies in the source affine domain. -/
private theorem h4c2c_local_chart_quantizer_cells
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 h A)
    (i : ι) (j : κ) (q0 : F1PhasePt) (hq0 : q0 ∈ opCompDgood_cells O1 O2 h i j) :
    ∃ (r : ℝ) (k : F1ZSym → F1ZSym), 0 < r ∧
      let U_tgt := h2ConicTube (p9ToH2Pt (f1PhaseToContact q0)) r
      U_tgt ⊆ opCompDgood_cells O1 O2 h i j ∧
      f1IsSheafLocalOpMap (O1.UOp i) U_tgt k (opCompPhaseMap O1 h i j) := by
  rcases hO1 with ⟨hSQ1, _, _, hDarb1, _, _, _, _, _, _, _, _, hCal1, _, _⟩
  rcases hO2 with ⟨hSQ2, _, _, hDarb2, hSec2, _, _, _, _, _, _, _, hCal2, _, _⟩
  rcases hArr with ⟨_, _, _, _, hVsrc, hVtgt, hf, hfInv, hForward, hReverse, hDiff, hUnit, _, _⟩
  have hUOpen₂ (j : κ) : IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector :=
    ⟨(hSQ2.1 j).1, (hSQ2.1 j).2, (hSec2 j).1⟩
  have hGood := h4c2_opComp_good_props_cells hC2a hCal1.1.1 hCal2.1.1 hDarb1 hDarb2
    hSQ1.1 hUOpen₂ hVsrc.1 hVtgt.1 hf hfInv (fun p q => ⟨hForward p q, hReverse p q⟩)
    (fun a b => (hDiff a b).1) hUnit i j
  let D := opCompDgood_cells O1 O2 h i j
  let y0 := f1PhaseToContact q0
  let Φ : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
  let ΦInv : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
  let c : P9Pt → ℂ := fun y' => (h.unit i j (Φ y'))⁻¹
  obtain ⟨r0, hr0, hAn, hAnInv, hcAn, hc0, hContact, hLeftInv, hRightInv, hTgt, _, hPhase⟩ :=
    hGood.2.2.2.2.2 D hGood.1 hGood.2.1 Subset.rfl q0 hq0
  rcases hC2a with ⟨_, _, _, hQuant, _, _⟩
  obtain ⟨r, _, U_src, k, _, hr, hr_le, _, _, hUo, hUc, _, _, _, _, _, hMaps,
    _, _, _, hK, _, _, _⟩ :=
    hQuant y0 r0 Φ ΦInv c hr0 hAn hAnInv hcAn hc0 hContact hLeftInv hRightInv
  let U_tgt := h2ConicTube (p9ToH2Pt y0) r
  have hTgtMono : U_tgt ⊆ h2ConicTube (p9ToH2Pt y0) r0 :=
    fun _ hq => ⟨hq.1, hq.2.trans_le hr_le⟩
  refine ⟨r, k, hr, hTgtMono.trans hTgt, ?_⟩
  intro V_src V_tgt hVso hVsc _ hVto hVtc hVsub hVMaps
  let U := V_src ∩ U_src
  have hU_open : IsOpen U := hVso.inter hUo
  have hU_conic : f1IsConic U := fun q hq a ha => ⟨hVsc q hq.1 a ha, hUc q hq.2 a ha⟩
  have heq (q : F1PhasePt) (hq : q ∈ V_tgt) :
      opCompPhaseMap O1 h i j q = f1ContactSymplect Φ c q :=
    hPhase q (hTgtMono (hVsub hq))
  have hMap : Set.MapsTo (f1ContactSymplect Φ c) V_tgt U := by
    intro q hq
    exact ⟨heq q hq ▸ hVMaps hq, hMaps (hVsub hq)⟩
  have hLocal := hK U V_tgt hU_open hU_conic Set.inter_subset_right hVto hVtc hVsub hMap
  refine ⟨fun P Q hPQ => hLocal.1 P Q (h4c2_f1ZEqOn_mono_cells Set.inter_subset_left hPQ),
    hLocal.2.1, hLocal.2.2.1, hLocal.2.2.2.1, ?_, ?_, ?_⟩
  · intro m P hP
    obtain ⟨ha, hp⟩ := hLocal.2.2.2.2.1 m P
      (h4c2_f1ZIsAnalytic_mono_cells hU_open hU_conic Set.inter_subset_left hP)
    exact ⟨ha, fun q hq => (hp q hq).trans (congrArg (f1Principal m P) (heq q hq).symm)⟩
  · intro m n P Q hP hQ
    exact hLocal.2.2.2.2.2.1 m n P Q
      (h4c2_f1ZIsAnalytic_mono_cells hU_open hU_conic Set.inter_subset_left hP)
      (h4c2_f1ZIsAnalytic_mono_cells hU_open hU_conic Set.inter_subset_left hQ)
  · intro m P hP
    exact hLocal.2.2.2.2.2.2 m P
      (h4c2_f1ZIsAnalytic_mono_cells hU_open hU_conic Set.inter_subset_left hP)

private theorem h4c2c_avoid_atlas_trans_cells {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phij : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phij) {p q r : ι × P9Pt}
    (hpq : AtlasSame O phij p q) (hqr : AtlasSame O phij q r) : AtlasSame O phij p r := by
  have hqr' : phij p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have ht := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 hqr'
  exact ⟨ht.1, by rw [← ht.2, hpq.2]; exact hqr.2⟩

private theorem h4c2c_avoid_atlas_symm_cells {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phij : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phij) {p q : ι × P9Pt}
    (hpq : AtlasSame O phij p q) : AtlasSame O phij q p := by
  exact ⟨by rw [← hpq.2]; exact hAt.2.2.2.2.1 p.1 q.1 hpq.1,
    by rw [← hpq.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1⟩

/-- If the image of a chartwise holomorphic map at the reference point avoids a compact
closed chart cell, its image on a whole neighborhood avoids the same cell. -/
private theorem h4c2c_atlas_map_avoids_compact_chart_cells
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phij : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phij) {f : P9Pt → ι × P9Pt} {x0 : P9Pt} {i j : ι}
    (hHol : IsAtlasHolAt O phij f x0 j) {K : Set P9Pt} (hK : IsCompact K)
    (hKU : K ⊆ U i) (hAvoid : ∀ y ∈ K, ¬ AtlasSame O phij (f x0) (i, y)) :
    ∀ᶠ x in 𝓝 x0, ∀ y ∈ K, ¬ AtlasSame O phij (f x) (i, y) := by
  by_contra h
  rw [Metric.eventually_nhds_iff] at h
  push Not at h
  have hSeq : ∀ n : ℕ, ∃ x : P9Pt, dist x x0 < 1 / ((n : ℝ) + 1) ∧
      ∃ y ∈ K, AtlasSame O phij (f x) (i, y) :=
    fun n => h (1 / ((n : ℝ) + 1)) (by positivity)
  choose xs hxs ys hys hSame using hSeq
  have hxTend : Tendsto xs atTop (𝓝 x0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_trans (hxs n) (lt_of_le_of_lt ?_ hN)⟩
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hn 1
  have hInEv : ∀ᶠ n in atTop, AtlasInChart O (f (xs n)) j := hxTend.eventually hHol.1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hInEv
  obtain ⟨y0, hy0, ss, hss, hyTend⟩ := hK.tendsto_subseq (fun n => hys (n + N))
  let idx : ℕ → ℕ := fun n => ss n + N
  have hidx : Tendsto idx atTop atTop := (tendsto_add_atTop_nat N).comp hss.tendsto_atTop
  have hulim : Tendsto (fun n => atlasCoord phij (f (xs (idx n))) j)
      atTop (𝓝 (atlasCoord phij (f x0) j)) :=
    (hHol.2.continuousAt.tendsto.comp hxTend).comp hidx
  have hSameRep :
      ∀ n, AtlasSame O phij (j, atlasCoord phij (f (xs (idx n))) j) (i, ys (idx n)) := by
    intro n
    have hg : AtlasInChart O (f (xs (idx n))) j := hN (idx n) (Nat.le_add_left N (ss n))
    have href : AtlasSame O phij (f (xs (idx n))) (j, atlasCoord phij (f (xs (idx n))) j) :=
      ⟨hg, rfl⟩
    exact h4c2c_avoid_atlas_trans_cells hAt (h4c2c_avoid_atlas_symm_cells hAt href) (hSame (idx n))
  have hYlim : Tendsto (fun n => phij j i (atlasCoord phij (f (xs (idx n))) j)) atTop (𝓝 y0) := by
    have hEq : (fun n => phij j i (atlasCoord phij (f (xs (idx n))) j)) = fun n => ys (idx n) :=
      funext fun n => (hSameRep n).2
    rw [hEq]
    exact hyTend
  have hIn0 := hHol.1.self_of_nhds
  have hu0 : atlasCoord phij (f x0) j ∈ U j :=
    (hAt.2.1 j (f x0).1).2 (hAt.2.2.2.2.1 (f x0).1 j hIn0)
  have hLim : AtlasSame O phij (j, atlasCoord phij (f x0) j) (i, y0) :=
    hAt.2.2.2.2.2.2.2 j i _ hu0 _ (hKU hy0)
      ⟨_, fun n => (hSameRep n).1, hulim, hYlim⟩
  exact hAvoid y0 hy0 (h4c2c_avoid_atlas_trans_cells hAt
    (show AtlasSame O phij (f x0) (j, atlasCoord phij (f x0) j) from ⟨hIn0, rfl⟩) hLim)


/-- A single source ball works against all finitely many target chart cells. A cell
met by the image has a representative of the original image point, and every image in
that cell remains in the prescribed neighborhood of that same representative. -/
private theorem h4c2c_finite_target_cells_control_cells
    {ι κ : Type} [Finite κ] {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phij : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phij) {f : P9Pt → ι × P9Pt} {x0 : P9Pt} {j : ι}
    (hHol : IsAtlasHolAt O phij f x0 j)
    (ref : κ → ι) (K : κ → Set P9Pt) (N : κ → P9Pt → Set P9Pt)
    (hK : ∀ a, IsCompact (K a)) (hKU : ∀ a, K a ⊆ U (ref a))
    (hN : ∀ a, ∀ y ∈ K a, IsOpen (N a y) ∧ y ∈ N a y) :
    ∃ r > 0, ∀ x ∈ Metric.ball x0 r, ∀ a, ∀ y ∈ K a,
      AtlasSame O phij (f x) (ref a, y) →
      ∃ y0 ∈ K a, AtlasSame O phij (f x0) (ref a, y0) ∧ y ∈ N a y0 := by
  classical
  have hEv : ∀ᶠ x in 𝓝 x0, ∀ a, ∀ y ∈ K a, AtlasSame O phij (f x) (ref a, y) →
      ∃ y0 ∈ K a, AtlasSame O phij (f x0) (ref a, y0) ∧ y ∈ N a y0 := by
    refine Filter.eventually_all.mpr fun a => ?_
    by_cases hMeet : ∃ y0 ∈ K a, AtlasSame O phij (f x0) (ref a, y0)
    · obtain ⟨y0, hy0K, hMap0⟩ := hMeet
      let z0 := atlasCoord phij (f x0) j
      have hBase : AtlasSame O phij (f x0) (j, z0) := ⟨hHol.1.self_of_nhds, rfl⟩
      have hOld := h4c2c_avoid_atlas_trans_cells hAt (h4c2c_avoid_atlas_symm_cells hAt hBase) hMap0
      have hZ : z0 ∈ O j (ref a) := hOld.1
      have hy0 : phij j (ref a) z0 = y0 := hOld.2
      have hContTr : ContinuousAt (phij j (ref a)) z0 :=
        ((hAt.2.2.2.1 j (ref a)).differentiableAt ((hAt.2.1 j (ref a)).1.mem_nhds hZ)).continuousAt
      have hContBase : ContinuousAt (fun x : P9Pt => atlasCoord phij (f x) j) x0 :=
        hHol.2.continuousAt
      have hCont : ContinuousAt (fun x => phij j (ref a) (atlasCoord phij (f x) j)) x0 :=
        hContTr.comp (f := fun x : P9Pt => atlasCoord phij (f x) j) hContBase
      have hV0 : phij j (ref a) z0 ∈ N a y0 := hy0.symm ▸ (hN a y0 hy0K).2
      filter_upwards [hHol.1,
        hContBase.preimage_mem_nhds ((hAt.2.1 j (ref a)).1.mem_nhds hZ),
        hCont.preimage_mem_nhds ((hN a y0 hy0K).1.mem_nhds hV0)] with x hx hV hNx
      intro y _ hxy
      have hComp := hAt.2.2.2.2.2.2.1 (f x).1 j (ref a) (f x).2 hx hV
      have hCoord : phij j (ref a) (atlasCoord phij (f x) j) = y := hComp.2.trans hxy.2
      exact ⟨y0, hy0K, hMap0, hCoord ▸ hNx⟩
    · have hAvoid : ∀ y ∈ K a, ¬ AtlasSame O phij (f x0) (ref a, y) :=
        fun y hy hSame => hMeet ⟨y, hy, hSame⟩
      filter_upwards [h4c2c_atlas_map_avoids_compact_chart_cells hAt hHol (hK a) (hKU a) hAvoid]
        with x hx
      exact fun y hy hSame => (hx y hy hSame).elim
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp hEv
  exact ⟨r, hr, fun _ hx => hBall (Metric.mem_ball.mp hx)⟩

private theorem h4c2c_isSheafLocalOpMap_empty_cells (U : Set F1PhasePt)
    (k : F1ZSym → F1ZSym) (Φ : F1PhasePt → F1PhasePt) :
    f1IsSheafLocalOpMap U ∅ k Φ := by
  intro Vs Vt _ _ _ _ _ hSub _
  have hEmpty : Vt = ∅ := Set.eq_empty_of_subset_empty hSub
  subst Vt
  have hEq : ∀ P Q, f1ZEqOn (∅ : Set F1PhasePt) P Q := by
    intro P Q d q hq
    exact hq.elim
  have hAnalytic : ∀ m P, f1ZIsAnalytic m (∅ : Set F1PhasePt) P := by
    intro m P
    refine ⟨fun _ _ _ hq => hq.elim, isOpen_empty, (fun _ hq => hq.elim), ?_, ?_⟩
    · exact fun _ => ⟨(fun _ hq => hq.elim), (fun _ hq => hq.elim)⟩
    · intro K _ hK
      exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ hq => (hK hq).elim⟩
  exact ⟨(fun P Q _ => hEq _ _), hEq _ _, (fun _ _ => hEq _ _), (fun _ _ => hEq _ _),
    (fun m P _ => ⟨hAnalytic _ _, fun _ hq => hq.elim⟩), (fun _ _ _ _ _ _ => hEq _ _),
    (fun _ _ _ => hEq _ _)⟩

private theorem h4c2c_p9ToH2_continuous_cells : Continuous p9ToH2Pt := by
  unfold p9ToH2Pt
  fun_prop

private lemma h4c2c_cell_atlasSame_refl_cells {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phij : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phij) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O phij p p :=
  ⟨by rwa [(hAt.2.2.1 p.1).1], (hAt.2.2.1 p.1).2 _ hp⟩

private theorem h4c2c_phase_good_of_chart_image_cells {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    {i : ι} {j : κ} {x y : P9Pt}
    (hx : x ∈ h.Vsrc i) (hy : y ∈ h.Vtgt j)
    (himg : AtlasSame O2.OY O2.phiY (h.f (i, x)) (j, y))
    (hPhaseSrc : ∀ t : ℂ, t ≠ 0 → f1ContactToPhase x t ∈ O1.UOp i)
    (hPhaseTgt : f1ContactToPhase y 1 ∈ O2.UOp j) :
    f1ContactToPhase y 1 ∈ opCompDgood_cells O1 O2 h i j := by
  rcases hO1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCal1, _, _⟩
  rcases hO2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCal2, _, _⟩
  rcases hArr with ⟨_, _, _, _, hSrc, hTgt, _, hInv, hForward, _, _, hContact, _, _⟩
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hCal1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hCal2.1.1
  have hxU : x ∈ O1.UY i := (hSrc.1 i).2 hx
  have hyU : y ∈ O2.UY j := (hTgt.1 j).2 hy
  have hxRefl := h4c2c_cell_atlasSame_refl_cells hAt1 (p := (i, x)) hxU
  have hyRefl := h4c2c_cell_atlasSame_refl_cells hAt2 (p := (j, y)) hyU
  have hMaps : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (i, x) (j, y) :=
    ⟨(i, x), hxRefl, hx, himg⟩
  have hInvMaps := hForward _ _ hMaps
  have hjDiag : atlasCoord O2.phiY (j, y) j = y := (hAt2.2.2.1 j).2 y hyU
  have hiDiag : atlasCoord O1.phiY (i, x) i = x := (hAt1.2.2.1 i).2 x hxU
  have hCoord := h4c2_atlasMapsTo_coord_cells hAt2 hAt1 hInv hyRefl.1
    (show atlasCoord O2.phiY (j, y) j ∈ h.Vtgt j from by rw [hjDiag]; exact hy) hxRefl.1 hInvMaps
  change AtlasInChart O1.OY (h.fInv (j, atlasCoord O2.phiY (j, y) j)) i ∧
    atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY (j, y) j)) i = atlasCoord O1.phiY (i, x) i at hCoord
  rw [hjDiag, hiDiag] at hCoord
  have hUnit := (hContact i x j hx himg.1).1
  have hY := h4c2_f1PhaseToContact_contactToPhase_cells y (one_ne_zero : (1 : ℂ) ≠ 0)
  have hPhase : opCompPhaseMap O1 h i j (f1ContactToPhase y 1) ∈ O1.UOp i := by
    rw [opCompPhaseMap, hY, hCoord.2]
    change f1ContactToPhase x (h.unit i j x * 1) ∈ O1.UOp i
    simpa only [mul_one] using hPhaseSrc _ hUnit
  refine ⟨⟨hPhaseTgt, ?_, ?_, hPhase⟩, ?_⟩
  · rwa [hY]
  · rw [hY]
    exact hCoord.1
  · rwa [hY, hCoord.2]

/-- A sufficiently small source ball has a single sheaf-local quantizer on
the entire chart-pair domain for each member of a fixed finite family of
compact target cells. Every phase point of each such domain is good. -/
private theorem h4c2c_finite_cell_quantizers_cells
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ β : Type} [Finite β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (i : ι) (x0 : P9Pt) (hx0 : x0 ∈ h.Vsrc i) (ref : β → κ) (K : β → Set P9Pt)
    (hK : ∀ a, IsCompact (K a)) (hKU : ∀ a, K a ⊆ O2.UY (ref a))
    (hSource : ∀ t : ℂ, t ≠ 0 → f1ContactToPhase x0 t ∈ O1.UOp i)
    (hCenter : ∀ a, ∀ y ∈ K a, AtlasSame O2.OY O2.phiY (h.f (i, x0)) (ref a, y) →
      y ∈ h.Vtgt (ref a) ∧ f1ContactToPhase y 1 ∈ O2.UOp (ref a)) :
    ∃ r > 0, Metric.closedBall x0 r ⊆ h.Vsrc i ∧
      ∀ ρ, 0 < ρ → ρ ≤ r → ∀ a, ∃ k : F1ZSym → F1ZSym,
        let D := h4c2c_cellPhase O1 O2 h i (ref a) (Metric.ball x0 ρ) (K a)
        D ⊆ opCompDgood_cells O1 O2 h i (ref a) ∧
        f1IsSheafLocalOpMap (O1.UOp i) D k (opCompPhaseMap O1 h i (ref a)) := by
  classical
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSec2 := hO2.2.2.2.2.1
  have hArr' := hArr
  obtain ⟨_, _, _, _, hSrc, hTgt, hF, _, _, hReverse, _, _, _, _⟩ := hArr'
  have hData : ∀ a y,
      ∃ δ : ℝ, ∃ k : F1ZSym → F1ZSym, 0 < δ ∧
        (y ∈ K a → AtlasSame O2.OY O2.phiY (h.f (i, x0)) (ref a, y) →
          f1IsSheafLocalOpMap (O1.UOp i) (h2ConicTube (p9ToH2Pt y) δ) k
            (opCompPhaseMap O1 h i (ref a))) := by
    intro a y
    by_cases hHit : y ∈ K a ∧ AtlasSame O2.OY O2.phiY (h.f (i, x0)) (ref a, y)
    · have hy := hCenter a y hHit.1 hHit.2
      have hq := h4c2c_phase_good_of_chart_image_cells hO1 hO2 hArr hx0 hy.1 hHit.2 hSource hy.2
      obtain ⟨δ, k, hδ, _, hk⟩ := h4c2c_local_chart_quantizer_cells hC2a hO1 hO2 hArr i (ref a) _ hq
      rw [h4c2_f1PhaseToContact_contactToPhase_cells y (one_ne_zero : (1 : ℂ) ≠ 0)] at hk
      exact ⟨δ, k, hδ, fun _ _ => hk⟩
    · exact ⟨1, id, zero_lt_one, fun hy hs => (hHit ⟨hy, hs⟩).elim⟩
  choose δ k hδ hk using hData
  let N : β → P9Pt → Set P9Pt := fun a y => p9ToH2Pt ⁻¹' Metric.ball (p9ToH2Pt y) (δ a y)
  have hN : ∀ a, ∀ y ∈ K a, IsOpen (N a y) ∧ y ∈ N a y :=
    fun a y _ => ⟨Metric.isOpen_ball.preimage h4c2c_p9ToH2_continuous_cells, Metric.mem_ball_self (hδ a y)⟩
  obtain ⟨j, hHol⟩ := hF.2 (i, x0) hx0
  obtain ⟨ε, hε, hCtl⟩ := h4c2c_finite_target_cells_control_cells hAt2 hHol ref K N hK hKU hN
  obtain ⟨r0, hr0, hBall⟩ := Metric.mem_nhds_iff.mp ((hSrc.1 i).1.mem_nhds hx0)
  let r : ℝ := min (ε / 2) (r0 / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hrr0 : r < r0 := (min_le_right _ _).trans_lt (by linarith)
  have hSub : Metric.closedBall x0 r ⊆ h.Vsrc i := fun x hx =>
    hBall (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hrr0))
  refine ⟨r, hr, hSub, ?_⟩
  intro ρ _ hρ a
  let D := h4c2c_cellPhase O1 O2 h i (ref a) (Metric.ball x0 ρ) (K a)
  have hGood : D ⊆ opCompDgood_cells O1 O2 h i (ref a) :=
    fun _ hq => ⟨hq.1, hSub ((Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ hq.2.2)))⟩
  have hForwardCell (q : F1PhasePt) (hq : q ∈ D) :
      AtlasSame O2.OY O2.phiY
        (h.f (i, atlasCoord O1.phiY (h.fInv (ref a, f1PhaseToContact q)) i))
        (ref a, f1PhaseToContact q) := by
    let y := f1PhaseToContact q
    let x := atlasCoord O1.phiY (h.fInv (ref a, y)) i
    have hyV := hq.1.2.1
    have hxV := (hGood hq).2
    have hxU := (hSrc.1 i).2 hxV
    have hyU := (hTgt.1 (ref a)).2 hyV
    have hRx := h4c2c_cell_atlasSame_refl_cells hAt1 (p := (i, x)) hxU
    have hRy := h4c2c_cell_atlasSame_refl_cells hAt2 (p := (ref a, y)) hyU
    have hInvMaps : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (ref a, y) (i, x) :=
      ⟨(ref a, y), hRy, hyV, ⟨hq.1.2.2.1, rfl⟩⟩
    have hMaps := hReverse _ _ hInvMaps
    have hiDiag : atlasCoord O1.phiY (i, x) i = x := (hAt1.2.2.1 i).2 x hxU
    have hjDiag : atlasCoord O2.phiY (ref a, y) (ref a) = y := (hAt2.2.2.1 (ref a)).2 y hyU
    have hSame := h4c2_atlasMapsTo_coord_cells hAt1 hAt2 hF hRx.1
      (show atlasCoord O1.phiY (i, x) i ∈ h.Vsrc i from by rw [hiDiag]; exact hxV) hRy.1 hMaps
    change AtlasInChart O2.OY (h.f (i, atlasCoord O1.phiY (i, x) i)) (ref a) ∧
      atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY (i, x) i)) (ref a) =
        atlasCoord O2.phiY (ref a, y) (ref a) at hSame
    rw [hiDiag, hjDiag] at hSame
    exact hSame

  have hControlled (q : F1PhasePt) (hq : q ∈ D) :
      ∃ y0 ∈ K a, AtlasSame O2.OY O2.phiY (h.f (i, x0)) (ref a, y0) ∧ f1PhaseToContact q ∈ N a y0 :=
    hCtl _ (Metric.ball_subset_ball (hρ.trans hrε.le) hq.2.2) a _ hq.2.1 (hForwardCell q hq)
  by_cases hMeet : ∃ y0 ∈ K a, AtlasSame O2.OY O2.phiY (h.f (i, x0)) (ref a, y0)
  · obtain ⟨y0, hy0K, hy0⟩ := hMeet
    have hTube : D ⊆ h2ConicTube (p9ToH2Pt y0) (δ a y0) := by
      intro q hq
      obtain ⟨y1, _, hy1, hqN⟩ := hControlled q hq
      have hEq : y1 = y0 := hy1.2.symm.trans hy0.2
      refine ⟨(hSec2 (ref a)).1 hq.1.1, ?_⟩
      rw [hEq] at hqN
      have hDist := Metric.mem_ball.mp hqN
      rwa [dist_eq_norm] at hDist
    refine ⟨k a y0, hGood, ?_⟩
    intro Vs Vt hVso hVsc hs hVto hVtc ht hm
    exact hk a y0 hy0K hy0 Vs Vt hVso hVsc hs hVto hVtc (ht.trans hTube) hm
  · have hEmpty : D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
      hMeet ((hControlled q hq).imp fun _ hy => ⟨hy.1, hy.2.1⟩)
    refine ⟨id, hGood, ?_⟩
    rw [show h4c2c_cellPhase O1 O2 h i (ref a) (Metric.ball x0 ρ) (K a) = ∅ from hEmpty]
    exact h4c2c_isSheafLocalOpMap_empty_cells _ _ _

private lemma h4c1_p1p1_unit_rep_cells (ab1 ab2 : Bool) (z : ℂ × ℂ) :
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

private lemma h4c1_p1p1Same_coord_cells (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma h4c1_p1p1Same_trans_cells {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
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

private lemma h4c1_p1p1Same_eq_coord_cells {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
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

private lemma h4c1_atlas_in_overlap_cells {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private lemma h4c1_atlas_inChart_open_cells {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') a := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c1_atlas_in_overlap_cells hAt hj_in.self_of_nhds hIn).1
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).1

private lemma h4c1_atlasCoord_diffAt_cells {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi (f y') a) y := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c1_atlas_in_overlap_cells hAt hj_in.self_of_nhds hIn).1
  have hcomp : DifferentiableAt ℂ (fun y' => phi j a (atlasCoord phi (f y') j)) y :=
    ((hAt.2.2.2.1 j a).differentiableAt ((hAt.2.1 j a).1.mem_nhds hj_ja)).comp y hj_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).2.symm

private theorem h4c2c_extract_finite_certified_ball_cover_cells {ι : Type} (O : IndependentOperatorTuple ι)
    (Good : ι → P9Pt → ℝ → Prop)
    {W : Set MPt} {x0 : MPt} (hx0 : x0 ∈ W)
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hQ_hol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => O.Q y.1 ab1 ab2 y.2))
    (hCov : ∀ (ab1 ab2 : Bool) (q : ℂ × ℂ), ∃ i : ι,
      let τ := O.modPatch i
      (ab1 ≠ τ.1 → q.1 ≠ 0) ∧ (ab2 ≠ τ.2 → q.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) i ∧
      let c := atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) i
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall c r ⊆ O.UY i ∧ Good i c r) :
    ∃ (m : ℕ) (ref : Fin m → ι) (center : Fin m → P9Pt) (rad : Fin m → ℝ),
      (∀ a : Fin m, 0 < rad a ∧ Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a) ∧
        Good (ref a) (center a) (rad a)) ∧
      (∀ (ab1 ab2 : Bool) (q : ℂ × ℂ), ∃ a : Fin m,
        let τ := O.modPatch (ref a)
        (ab1 ≠ τ.1 → q.1 ≠ 0) ∧ (ab2 ≠ τ.2 → q.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) (ref a) ∧
        atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) (ref a) ∈
          Metric.ball (center a) (rad a)) := by
  let D1 : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK_D1 : IsCompact D1 := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hChart : ∀ (ab1 ab2 : Bool), ∃ (L : List (ι × P9Pt × ℝ)),
      (∀ t ∈ L, 0 < t.2.2 ∧ Metric.closedBall t.2.1 t.2.2 ⊆ O.UY t.1 ∧ Good t.1 t.2.1 t.2.2) ∧
      ∀ w ∈ D1, ∃ t ∈ L,
        let τ := O.modPatch t.1
        (ab1 ≠ τ.1 → w.1 ≠ 0) ∧ (ab2 ≠ τ.2 → w.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w)) t.1 ∧
        atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w)) t.1 ∈ Metric.ball t.2.1 t.2.2 := by
    intro ab1 ab2
    have hloc : ∀ w ∈ D1, ∃ (i : ι) (c : P9Pt) (r δ : ℝ),
        0 < r ∧ 0 < δ ∧ Metric.closedBall c r ⊆ O.UY i ∧ Good i c r ∧
        ∀ w' ∈ Metric.ball w δ,
          let τ := O.modPatch i
          (ab1 ≠ τ.1 → w'.1 ≠ 0) ∧ (ab2 ≠ τ.2 → w'.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w')) i ∧
          atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w')) i ∈ Metric.ball c r := by
      intro w _
      obtain ⟨i, hne1, hne2, hIn, r, hr_pos, hr_cl, hr_good⟩ := hCov ab1 ab2 w
      let τ := O.modPatch i
      let q0 : ℂ × ℂ := p1p1Coord (ab1, ab2) τ w
      let c : P9Pt := atlasCoord O.phiY (O.Q x0 τ.1 τ.2 q0) i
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
      have hIn_ev := h4c1_atlas_inChart_open_cells hAt (hQ_hol τ.1 τ.2) (y := (x0, q0)) ⟨hx0, trivial⟩ hIn
      have hDiff := h4c1_atlasCoord_diffAt_cells hAt (hQ_hol τ.1 τ.2) (y := (x0, q0)) ⟨hx0, trivial⟩ hIn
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
      exact ⟨i, c, r, δ, hr_pos, hδ_pos, hr_cl, hr_good, fun w' hw' => hδ (Metric.mem_ball.mp hw')⟩
    choose if_ cf rf δf hrf hδf hcl hGood hcov using hloc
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
      rw [dite_eq_left hwD]; exact ⟨hrf w hwD, hcl w hwD, hGood w hwD⟩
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
    obtain ⟨ab1', ab2', w, hw1, hw2, hSame_p1⟩ := h4c1_p1p1_unit_rep_cells ab1 ab2 q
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
      h4c1_p1p1Same_trans_cells hSame_p1
        (h4c1_p1p1Same_coord_cells (ab1', ab2') τ w (by dsimp only [τ]; rw [ha_eq]; exact hne1') (by dsimp only [τ]; rw [ha_eq]; exact hne2'))
    obtain ⟨hne1, hne2, hCoordEq⟩ := h4c1_p1p1Same_eq_coord_cells (σ := (ab1, ab2)) (τ := τ) hSame_τ
    refine ⟨a, hne1, hne2, ?_, ?_⟩
    · dsimp only; rw [← hCoordEq]; dsimp only [τ]; rw [ha_eq]; exact hIn'
    · dsimp only; rw [← hCoordEq]; dsimp only [τ]; rw [ha_eq]; exact hMem'

/-- Shrink the source sky inside prescribed open parent cells, while retaining
one quantizer on every entire chart-pair domain against a prescribed finite
family of compact target cells. Each retained source chart records its parent
cell, so a quantizer into the parent cell can also be restricted to this chart. -/
private theorem h4c2c_quantize_against_fixed_target_cells_cells
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ α β : Type} [Finite β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A)
    (hNear1 : h4HasLocalSkyModuleDataV1 O1 0) (hNear2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0))
    (hKeepS : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i)
    (hKeepT : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j)
    (parent1 : α → ι) (U : α → Set P9Pt) (hU : ∀ a, IsOpen (U a))
    (hPCov : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ p : α,
      let τ := O1.modPatch (parent1 p)
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O1.OY (O1.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ z)) (parent1 p) ∧
      atlasCoord O1.phiY (O1.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ z)) (parent1 p) ∈ U p)
    (ref2 : β → κ) (K : β → Set P9Pt) (hK : ∀ b, IsCompact (K b)) (hKU : ∀ b, K b ⊆ O2.UY (ref2 b)) :
    ∃ (m : ℕ) (parent : Fin m → α) (c : Fin m → P9Pt) (r : Fin m → ℝ)
      (k : Fin m → β → F1ZSym → F1ZSym),
      (∀ a, 0 < r a ∧ Metric.closedBall (c a) (r a) ⊆ U (parent a) ∧
        Metric.closedBall (c a) (r a) ⊆ h.Vsrc (parent1 (parent a))) ∧
      h4c2c_chartsCoverSky O1 0 (parent1 ∘ parent) (fun a => Metric.ball (c a) (r a)) ∧
      ∀ a b,
        let i := parent1 (parent a)
        let D := h4c2c_cellPhase O1 O2 h i (ref2 b) (Metric.ball (c a) (r a)) (K b)
        D ⊆ opCompDgood_cells O1 O2 h i (ref2 b) ∧
        f1IsSheafLocalOpMap (O1.UOp i) D (k a b) (opCompPhaseMap O1 h i (ref2 b)) := by
  classical
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨W, hW, _, hHol, hLoc⟩ := hNear1
  obtain ⟨V, hV, _, _, hTgtLoc⟩ := hNear2
  have hSrcOn := hLoc 0 (mem_of_mem_nhds hW)
  have hTgtOn := hTgtLoc (h.base 0) (mem_of_mem_nhds hV)
  have hArr' := hArr
  obtain ⟨_, _, _, _, hSrc, _, hF, _, _, _, _, _, _, hSky⟩ := hArr'
  obtain ⟨s1, s2, hs⟩ := hSky.self_of_nhds
  let Good : ι → P9Pt → ℝ → Prop := fun i x r =>
    (∃ a : α, parent1 a = i ∧ Metric.closedBall x r ⊆ U a) ∧
    Metric.closedBall x r ⊆ h.Vsrc i ∧
    ∀ b, ∃ k : F1ZSym → F1ZSym,
      let D := h4c2c_cellPhase O1 O2 h i (ref2 b) (Metric.ball x r) (K b)
      D ⊆ opCompDgood_cells O1 O2 h i (ref2 b) ∧
      f1IsSheafLocalOpMap (O1.UOp i) D k (opCompPhaseMap O1 h i (ref2 b))
  have hCov (a b : Bool) (z : ℂ × ℂ) : ∃ i : ι,
      let τ := O1.modPatch i
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O1.OY (O1.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ z)) i ∧
      let c := atlasCoord O1.phiY (O1.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ z)) i
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall c r ⊆ O1.UY i ∧ Good i c r := by
    obtain ⟨p, ha, hb, hi, hGuard⟩ := hPCov a b z
    let i := parent1 p
    refine ⟨i, ha, hb, hi, ?_⟩
    let τ := O1.modPatch i
    let w := p1p1Coord (a, b) τ z
    let P := O1.Q 0 τ.1 τ.2 w
    let x := atlasCoord O1.phiY P i
    let a' := (s1 τ.1 w.1).1
    let b' := (s2 τ.2 w.2).1
    let z' := ((s1 τ.1 w.1).2, (s2 τ.2 w.2).2)
    let Q := O2.Q (h.base 0) a' b' z'
    have hx := hKeepS _ _ _ i hi
    obtain ⟨p0, hp0, hp0V, hImg⟩ := (hs τ.1 τ.2 w).1
    have hPx : AtlasSame O1.OY O1.phiY P (i, x) := ⟨hi, rfl⟩
    have hS : AtlasSame O2.OY O2.phiY (h.f (i, x)) Q := h4c2_atlasSame_trans_cells hAt2
      (hF.1 _ _ hx hp0V (h4c2_atlasSame_trans_cells hAt1 (h4c2_atlasSame_symm_cells hAt1 hPx) hp0)) hImg
    have hSrcPhase : ∀ t : ℂ, t ≠ 0 → f1ContactToPhase x t ∈ O1.UOp i :=
      fun t ht => (hSrcOn.2.1 _ _ _ t ht).1 i hi
    have hCenter (q : β) (y : P9Pt) (_ : y ∈ K q)
        (hR : AtlasSame O2.OY O2.phiY (h.f (i, x)) (ref2 q, y)) :
        y ∈ h.Vtgt (ref2 q) ∧ f1ContactToPhase y 1 ∈ O2.UOp (ref2 q) := by
      have hQ := h4c2_atlasSame_trans_cells hAt2 (h4c2_atlasSame_symm_cells hAt2 hS) hR
      have hQin : AtlasInChart O2.OY Q (ref2 q) := hQ.1
      have hy : atlasCoord O2.phiY Q (ref2 q) = y := hQ.2
      exact ⟨hy ▸ hKeepT _ _ _ _ hQin,
        hy ▸ (hTgtOn.2.1 _ _ _ 1 one_ne_zero).1 _ hQin⟩
    obtain ⟨r0, hr0, hR0, hQuant⟩ :=
      h4c2c_finite_cell_quantizers_cells hC2a hO1 hO2 hArr i x hx ref2 K hK hKU hSrcPhase hCenter
    obtain ⟨s, hs, hGuardBall⟩ := Metric.mem_nhds_iff.mp ((hU p).mem_nhds hGuard)
    let R := min r0 (s / 2)
    have hR : 0 < R := lt_min hr0 (half_pos hs)
    have hShrink : R ≤ r0 := min_le_left _ _
    have hBuf : Metric.closedBall x R ⊆ h.Vsrc i := (Metric.closedBall_subset_closedBall hShrink).trans hR0
    have hPar : Metric.closedBall x R ⊆ U p := by
      intro y hy
      exact hGuardBall (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hs))))
    exact ⟨R, hR, hBuf.trans (hSrc.1 i).2, ⟨p, rfl, hPar⟩, hBuf, hQuant R hR hShrink⟩
  obtain ⟨m, ref, c, r, hCells, hCov'⟩ :=
    h4c2c_extract_finite_certified_ball_cover_cells O1 Good (mem_of_mem_nhds hW) hAt1 hHol hCov
  have hPar := fun a => (hCells a).2.2.1
  choose parent hLabels hParSmall using hPar
  have hEq : parent1 ∘ parent = ref := funext hLabels
  have hQ := fun a => (hCells a).2.2.2.2
  choose k hk using hQ
  refine ⟨m, parent, c, r, k, ?_, ?_, ?_⟩
  · intro a
    exact ⟨(hCells a).1, hParSmall a, (hLabels a).symm ▸ (hCells a).2.2.2.1⟩
  · rw [hEq]; exact hCov'
  · intro a b
    have hOld := hk a b
    rw [← hLabels a] at hOld
    exact hOld

private theorem finite_target_subordinate_cells {κ β : Type} {O : IndependentOperatorTuple κ} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY) (hNear : h4HasLocalSkyModuleDataV1 O x)
    (f : β → κ) (V : β → Set P9Pt) (hOpen : ∀ b, IsOpen (V b)) (hSub : ∀ b, V b ⊆ O.UY (f b))
    (hCov : h4c2c_chartsCoverSky O x f V) :
    ∃ (n : ℕ) (p : Fin n → β) (c : Fin n → P9Pt) (r : Fin n → ℝ),
      (∀ b, 0 < r b ∧ Metric.closedBall (c b) (r b) ⊆ V (p b)) ∧
      h4c2c_chartsCoverSky O x (f ∘ p) (fun b => Metric.ball (c b) (r b)) := by
  classical
  let Good : κ → P9Pt → ℝ → Prop :=
    fun i z r => ∃ b, f b = i ∧ Metric.closedBall z r ⊆ V b
  obtain ⟨W, hW, _, hHol, _⟩ := hNear
  have hSmall (a b : Bool) (z : ℂ × ℂ) : ∃ i : κ,
      let τ := O.modPatch i
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) i ∧
      let c := atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) i
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall c r ⊆ O.UY i ∧ Good i c r := by
    obtain ⟨j, h₁, h₂, hp, hz⟩ := hCov a b z
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp ((hOpen j).mem_nhds hz)
    have hK : Metric.closedBall
        (atlasCoord O.phiY (O.Q x (O.modPatch (f j)).1 (O.modPatch (f j)).2
          (p1p1Coord (a,b) (O.modPatch (f j)) z)) (f j)) (r / 2) ⊆ V j := by
      exact fun _ hq => hBall (Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hq).trans_lt (half_lt_self hr)))
    exact ⟨f j, h₁, h₂, hp, r / 2, half_pos hr, hK.trans (hSub j), j, rfl, hK⟩
  obtain ⟨n, ref, c, r, hCells, hCover⟩ :=
    h4c2c_extract_finite_certified_ball_cover_cells O Good (mem_of_mem_nhds hW) hAt hHol hSmall
  have h := fun b => (hCells b).2.2
  choose p he hp using h
  have hf : f ∘ p = ref := funext he
  refine ⟨n, p, c, r, fun b => ⟨(hCells b).1, hp b⟩, ?_⟩
  rw [hf]
  exact hCover

theorem S_h_4c2c_quantize_prescribed_moving_cells_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) : T_h_4c2c_quantize_prescribed_moving_cells_v1 := by
  classical
  intro Lam ι κ α β O1 O2 rho E phi psi h A hO1 hO2 hArr hNear1 hNear20 hNear2 hKeepS hKeepT
    parent1 U hU hPCov parent2 V hV hVU hCov0 hCovY
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨n0,p0,c0,r0,h0,hC0⟩ := finite_target_subordinate_cells hAt2 hNear20 parent2 V hV hVU hCov0
  obtain ⟨nY,pY,cY,rY,hY,hCY⟩ := finite_target_subordinate_cells hAt2 hNear2 parent2 V hV hVU hCovY
  let n := Fintype.card (Fin n0 ⊕ Fin nY)
  let e : Fin n0 ⊕ Fin nY ≃ Fin n := Fintype.equivFin _
  let p := Sum.elim p0 pY ∘ e.symm
  let c := Sum.elim c0 cY ∘ e.symm
  let r := Sum.elim r0 rY ∘ e.symm
  have hc (b : Fin n) : 0 < r b ∧ Metric.closedBall (c b) (r b) ⊆ V (p b) := by
    cases hb : e.symm b with
    | inl b0 => simpa [p, c, r, hb] using h0 b0
    | inr bY => simpa [p, c, r, hb] using hY bY
  have hCovT0 : h4c2c_chartsCoverSky O2 0 (parent2 ∘ p) (fun b => Metric.ball (c b) (r b)) := by
    intro a b z
    obtain ⟨j,h1,h2,hIn,hMem⟩ := hC0 a b z
    refine ⟨e (Sum.inl j), ?_⟩
    simpa [p, c, r, Function.comp_def] using And.intro h1 (And.intro h2 (And.intro hIn hMem))
  have hCovTY : h4c2c_chartsCoverSky O2 (h.base 0) (parent2 ∘ p) (fun b => Metric.ball (c b) (r b)) := by
    intro a b z
    obtain ⟨j,h1,h2,hIn,hMem⟩ := hCY a b z
    refine ⟨e (Sum.inr j), ?_⟩
    simpa [p, c, r, Function.comp_def] using And.intro h1 (And.intro h2 (And.intro hIn hMem))
  let K := fun b => Metric.closedBall (c b) (r b)
  have hk : ∀ b, IsCompact (K b) := fun _ => isCompact_closedBall _ _
  have hku : ∀ b, K b ⊆ O2.UY ((parent2 ∘ p) b) := fun b => (hc b).2.trans (hVU (p b))
  obtain ⟨m, parent, c₁, r₁, k, hCell, hCov, hQ⟩ :=
    h4c2c_quantize_against_fixed_target_cells_cells hC2a hO1 hO2 hArr hNear1 hNear2
      hKeepS hKeepT parent1 U hU hPCov (parent2 ∘ p) K hk hku
  refine ⟨m,n,parent,p,c₁,c,r₁,r,k,hCell,hc,hCov,hCovT0,hCovTY,?_⟩
  intro a b S T hSo hSc hSS hTo hTc hTT hM
  apply (hQ a b).2 S T hSo hSc hSS hTo hTc _ hM
  exact fun q hq => ⟨(hTT hq).1, Metric.ball_subset_closedBall (hTT hq).2.1, (hTT hq).2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
