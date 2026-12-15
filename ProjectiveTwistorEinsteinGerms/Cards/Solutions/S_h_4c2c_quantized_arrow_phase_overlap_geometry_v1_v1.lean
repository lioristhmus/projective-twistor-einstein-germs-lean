module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1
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

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat
open scoped Topology BigOperators Matrix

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

/-- Use the good source chart condition of the actual quantified arrow to
read the open guard as its entire comparison domain. -/
theorem S_h_4c2c_quantized_arrow_phase_overlap_geometry_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1 := by
  intro Lam ι κ O I rho E phi psi h spin k hO hI hArrow
  obtain ⟨hArr, _, _, _, hGoodSrc, _⟩ := hArrow
  have hGood : ∀ i j, opCompDtgt O I h i j ⊆ opCompDgood_overlap O I h i j :=
    fun i j _ hq => ⟨hq, hGoodSrc i j _ hq⟩
  have hFull : ∀ i j, opCompDgood_overlap O I h i j = opCompDtgt O I h i j :=
    fun i j => Subset.antisymm (fun _ hq => hq.1) (hGood i j)
  have hOcal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIcal : IsCalibratedAffineObject Lam (opToCalibratedAffine I) :=
    hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPair := h4c2c_pair_overlap_domain_overlap hC2a hO hI hArr hGood
  obtain ⟨_, _, _, _, hS, hT, hF, hInv, hForward, hReverse, hDiff, hContact, _, _⟩ := hArr
  have hGO := h4c2_opComp_good_props_overlap hC2a hOcal.1.1 hIcal.1.1
    hO.2.2.2.1 hI.2.2.2.1 hO.1.1
    (fun j => ⟨(hI.1.1 j).1, (hI.1.1 j).2, (hI.2.2.2.2.1 j).1⟩)
    hS.1 hT.1 hF hInv (fun p q => ⟨hForward p q, hReverse p q⟩)
    (fun i j => (hDiff i j).1) hContact
  constructor
  · intro i j D Φ
    obtain ⟨ho, hc, hcont, hScale, hChart, _⟩ := hGO i j
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [D, hFull i j] using ho
    · simpa only [D, hFull i j] using hc
    · simpa only [D, Φ, hFull i j] using hcont
    · intro q hq c hc'
      exact hScale q (hGood i j hq) c hc'
    · intro q hq x y
      have hRep := hChart q (hGood i j hq)
      exact ⟨⟨hRep.1, hRep.2.1⟩, hRep.2.2⟩
  · intro i i' j j' D χ δ Φ Φ'
    obtain ⟨h1, h2, h3, ho, hc, hs, hSquare⟩ := hPair i i' j j'
    have hδ := (h4c2c_transition_phase_laws_overlap hI j j').2.1
    refine ⟨?_, ho, hc, hs, hSquare⟩
    ext q
    constructor
    · intro hq
      exact ⟨⟨⟨hq.1, (h1 hq).1⟩, (h2 hq).1⟩, h3 hq⟩
    · rintro ⟨⟨⟨hqq, hq1⟩, hq2⟩, hqs⟩
      refine ⟨hqq, hq1.2.1, ?_, hq1.2.2.1, ?_, hqs, hq2.2.2.2⟩
      · have hq2t := hq2.2.1
        rw [hδ q hqq] at hq2t
        exact hq2t
      · have hq2s := hq2.2.2.1
        rw [hδ q hqq] at hq2s
        exact hq2s

end ProjectiveTwistorEinsteinGerms.Cards

end
