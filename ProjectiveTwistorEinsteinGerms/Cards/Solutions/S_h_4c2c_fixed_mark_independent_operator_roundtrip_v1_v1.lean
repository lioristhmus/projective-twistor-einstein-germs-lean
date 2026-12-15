module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_independent_operator_roundtrip_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_actual_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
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
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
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

/-- The atlas saturation of a fixed-mark physical arrow retains the same full spin,
base map, graph, and affine germ. Its domains contain all chart representatives
of the marked source sky and the actual target sky. The target positioning is supplied by the marked affine identity. -/
private def T_h_4c2c_fixed_mark_physical_chart_saturation_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A →
    h.base 0 = 0 →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    let sat := h4CompAffHom D (h4CompAffHom C (idCalibratedAffineHom C) h) (idCalibratedAffineHom D)
    IsCalibratedAffinePhysicalArrow C D rho E phi psi sat A ∧ sat.base = h.base ∧
    CalibratedAffinePhysicalArrowGermEq C D (sat, A) (h, A) ∧
    (∀ a b z i, AtlasInChart C.O (C.Q 0 a b z) i → atlasCoord C.phi (C.Q 0 a b z) i ∈ sat.Vsrc i) ∧
    (∀ a b z j, AtlasInChart D.O (D.Q (h.base 0) a b z) j →
      atlasCoord D.phi (D.Q (h.base 0) a b z) j ∈ sat.Vtgt j) ∧
    (∀ p q, AtlasMapsTo C.O C.phi D.O D.phi sat.Vsrc sat.f p q ↔
      AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f p q) ∧
    (∀ i j x y, x ∈ sat.Vsrc i → AtlasSame C.O C.phi (i, x) (j, y) → y ∈ sat.Vsrc j) ∧
    (∀ i j x y, x ∈ sat.Vtgt i → AtlasSame D.O D.phi (i, x) (j, y) → y ∈ sat.Vtgt j) ∧
    (∀ (i i' : ι) (j : κ) (x x' : P9Pt), x ∈ sat.Vsrc i → x' ∈ h.Vsrc i' →
      AtlasSame C.O C.phi (i, x) (i', x') →
      AtlasInChart D.O (sat.f (i, x)) j → AtlasInChart D.O (h.f (i', x')) j →
      h.unit i' j x' * C.c i i' x = sat.unit i j x ∧
      (h.unit i' j x')⁻¹ * C.a i i' x + h.shift i' j x' = sat.shift i j x)

private lemma h4c1_atlas_in_overlap_saturation {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private lemma h4c1_atlas_same_symm_saturation {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩

private lemma h4c1_atlas_same_trans_saturation {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

/-- The chartwise contact-affine data of a comparison, independent of its
source mark and of the target point of the base map. -/
private def h4c2c_affineAtlasCore_saturation {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) : Prop :=
  (∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ C1.U i) ∧
  (∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ C2.U j) ∧
  IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f ∧
  IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv ∧
  (∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q →
    AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p) ∧
  (∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p →
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q) ∧
  (∀ (i : ι) (j : κ),
    DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} ∧
    DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j}) ∧
  (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
    h.unit i j y ≠ 0 ∧
    ∀ w : Fin 5 → ℂ,
      C2.alpha j (atlasCoord C2.phi (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord C2.phi (h.f (i, y')) j) y w) =
      h.unit i j y * C1.alpha i y w) ∧
  (∀ (i i2 : ι) (j j2 : κ) (y y2 : Fin 5 → ℂ),
    y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
    AtlasSame C1.O C1.phi (i, y) (i2, y2) →
    AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
    let y' := atlasCoord C2.phi (h.f (i, y)) j
    h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 y' * h.unit i j y ∧
    (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 =
      (C2.c j j2 y')⁻¹ * h.shift i j y + C2.a j j2 y')

/-- The pointwise compact-sky and affine-slice part of a comparison. -/
private def h4c2c_affineSkyMapAt_saturation {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) (x : MPt) : Prop :=
  ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    let a' := (r1 ab1 z.1).1
    let b' := (r2 ab2 z.2).1
    let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f
      (C1.Q x ab1 ab2 z) (C2.Q (h.base x) a' b' z') ∧
    ∀ (i : ι) (j : κ), AtlasInChart C1.O (C1.Q x ab1 ab2 z) i →
      let y := atlasCoord C1.phi (C1.Q x ab1 ab2 z) i
      y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
      AtlasInChart C2.O (C2.Q (h.base x) a' b' z') j →
      C2.tau (h.base x) a' b' z' j = (h.unit i j y)⁻¹ * C1.tau x ab1 ab2 z i + h.shift i j y

/-- The fixed-mark comparison supplies the same atlas core and its marked sky family. -/
private theorem h4c2c_fixed_atlas_core_saturation {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    h4c2c_affineAtlasCore_saturation C1 C2 h ∧ ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt_saturation C1 C2 h x := by
  obtain ⟨_, _, _, hS, hT, hF, hI, hFI, hIF, hD, hC, hCo, hSky⟩ := hh
  exact ⟨⟨hS.1, hT.1, hF, hI, hFI, hIF, hD, hC, hCo⟩, hSky⟩

/-- Physical comparisons supply the chartwise core over the original moving base map. -/
private theorem h4c2c_physical_atlas_core_saturation {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hh : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    h4c2c_affineAtlasCore_saturation C1 C2 h ∧ ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt_saturation C1 C2 h x := by
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hFI, hIF, hD, hC, hCo, hSky⟩ := hh
  exact ⟨⟨hS.1, hT.1, hF, hI, hFI, hIF, hD, hC, hCo⟩, hSky⟩

/-- Composition on chartwise affine data and on the same moving sky, with the
exact atlas-map relation of the two supplied comparisons. -/
private theorem h4c2c_comp_affine_atlas_saturation {Lam : ℂ} {α β γ : Type}
    {A : CalibratedAffineTuple α} {B : CalibratedAffineTuple β} {D : CalibratedAffineTuple γ}
    (hA : IsCalibratedAffineObject Lam A) (hB : IsCalibratedAffineObject Lam B)
    (hD : IsCalibratedAffineObject Lam D)
    {f : CalibratedAffineHom α β} {g : CalibratedAffineHom β γ}
    (hf : h4c2c_affineAtlasCore_saturation A B f) (hg : h4c2c_affineAtlasCore_saturation B D g) :
    let fg := h4CompAffHom B f g
    h4c2c_affineAtlasCore_saturation A D fg ∧
    (∀ p r,
      AtlasMapsTo A.O A.phi D.O D.phi fg.Vsrc fg.f p r ↔
        ∃ q, AtlasMapsTo A.O A.phi B.O B.phi f.Vsrc f.f p q ∧
          AtlasMapsTo B.O B.phi D.O D.phi g.Vsrc g.f q r) ∧
    (∀ x, h4c2c_affineSkyMapAt_saturation A B f x → h4c2c_affineSkyMapAt_saturation B D g (f.base x) →
      h4c2c_affineSkyMapAt_saturation A D fg x) ∧
    (∀ (i : α) (y : P9Pt) (j : β),
      y ∈ f.Vsrc i → AtlasInChart B.O (f.f (i, y)) j →
      atlasCoord B.phi (f.f (i, y)) j ∈ g.Vsrc j →
      AtlasSame D.O D.phi (fg.f (i, y)) (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) ∧
      ∀ (k : γ), AtlasInChart D.O (fg.f (i, y)) k →
        AtlasInChart D.O (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k ∧
        atlasCoord D.phi (fg.f (i, y)) k = atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k ∧
        fg.unit i k y = g.unit j k (atlasCoord B.phi (f.f (i, y)) j) * f.unit i j y ∧
        fg.shift i k y =
          (g.unit j k (atlasCoord B.phi (f.f (i, y)) j))⁻¹ * f.shift i j y +
            g.shift j k (atlasCoord B.phi (f.f (i, y)) j)) ∧
    (∀ (k : γ) (w : P9Pt) (j : β),
      w ∈ g.Vtgt k → AtlasInChart B.O (g.fInv (k, w)) j →
      atlasCoord B.phi (g.fInv (k, w)) j ∈ f.Vtgt j →
      AtlasSame A.O A.phi (fg.fInv (k, w)) (f.fInv (j, atlasCoord B.phi (g.fInv (k, w)) j))) := by
  intro fg
  obtain ⟨hfSrc, hfTgt, hMap_f, hMap_fInv, hfForward, hfBackward, hfUS, hfContact, hfCocycle⟩ := hf
  obtain ⟨hgSrc, hgTgt, hMap_g, hMap_gInv, hgForward, hgBackward, hgUS, hgContact, hgCocycle⟩ := hg
  have hAtA := hA.1.1
  have hAtB := hB.1.1
  have hAtD := hD.1.1
  have hConB := hB.1.2.1
  have hTorB := hB.2.2.2.1
  have hVsrc_open : ∀ i, IsOpen (fg.Vsrc i) := by
    intro i; rw [Metric.isOpen_iff]; intro y ⟨hyf, j, hjIn, hjV⟩
    obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 (i, y) hyf
    have hIn_ev : ∀ᶠ y' in 𝓝 y, AtlasInChart B.O (f.f (i, y')) j := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_saturation hAtB hj0_at hjIn).1
      filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
      exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).1
    have hDiff_j : DifferentiableAt ℂ (fun y' => atlasCoord B.phi (f.f (i, y')) j) y := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_saturation hAtB hj0_at hjIn).1
      have hEq : (fun y' => atlasCoord B.phi (f.f (i, y')) j) =ᶠ[𝓝 y]
          (fun y' => B.phi j0 j (atlasCoord B.phi (f.f (i, y')) j0)) := by
        filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
        exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).2.symm
      exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp y hj0_diff).congr_of_eventuallyEq hEq
    have hMem_j := hDiff_j.continuousAt.preimage_mem_nhds ((hgSrc j).1.mem_nhds hjV)
    have hMem_f := (hfSrc i).1.mem_nhds hyf
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hMem_f (Filter.inter_mem hIn_ev hMem_j))
    exact ⟨r, hr, fun y' hy' => let ⟨h1, h2, h3⟩ := hsub (Metric.mem_ball.mp hy'); ⟨h1, j, h2, h3⟩⟩
  have hVtgt_open : ∀ k, IsOpen (fg.Vtgt k) := by
    intro k; rw [Metric.isOpen_iff]; intro w ⟨hwg, j, hjIn, hjV⟩
    obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_gInv.2 (k, w) hwg
    have hIn_ev : ∀ᶠ w' in 𝓝 w, AtlasInChart B.O (g.fInv (k, w')) j := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_saturation hAtB hj0_at hjIn).1
      filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
      exact (hAtB.2.2.2.2.2.2.1 (g.fInv (k, w')).1 j0 j (g.fInv (k, w')).2 h1 h2).1
    have hDiff_j : DifferentiableAt ℂ (fun w' => atlasCoord B.phi (g.fInv (k, w')) j) w := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_saturation hAtB hj0_at hjIn).1
      have hEq : (fun w' => atlasCoord B.phi (g.fInv (k, w')) j) =ᶠ[𝓝 w]
          (fun w' => B.phi j0 j (atlasCoord B.phi (g.fInv (k, w')) j0)) := by
        filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
        exact (hAtB.2.2.2.2.2.2.1 (g.fInv (k, w')).1 j0 j (g.fInv (k, w')).2 h1 h2).2.symm
      exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp w hj0_diff).congr_of_eventuallyEq hEq
    have hMem_j := hDiff_j.continuousAt.preimage_mem_nhds ((hfTgt j).1.mem_nhds hjV)
    have hMem_g := (hgTgt k).1.mem_nhds hwg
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
      h4c1_atlas_same_trans_saturation hAtB (h4c1_atlas_same_symm_saturation hAtB ⟨hj0.1, rfl⟩) ⟨hjIn, rfl⟩
    have hSameD : AtlasSame D.O D.phi (fg.f (i, y)) (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) := by
      have hfeq : fg.f (i, y) = g.f (j0, atlasCoord B.phi (f.f (i, y)) j0) := by
        dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
      rw [hfeq]; exact hMap_g.1 _ _ hj0.2 hjV hSameB
    refine ⟨hSameD, fun k hkIn => ?_⟩
    have hkIn_j : AtlasInChart D.O (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k := by
      have hSsym := h4c1_atlas_same_symm_saturation hAtD hSameD
      exact (hAtD.2.2.2.2.2.2.1 _ _ k _ hSsym.1 (by rw [hSsym.2]; exact hkIn)).1
    have hCoord_k : atlasCoord D.phi (fg.f (i, y)) k =
        atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k := by
      have hc := (hAtD.2.2.2.2.2.2.1 _ _ k _ hSameD.1 (by rw [hSameD.2]; exact hkIn_j)).2
      rw [hSameD.2] at hc; exact hc.symm
    have hfeq : fg.f (i, y) = g.f (j0, atlasCoord B.phi (f.f (i, y)) j0) := by
      dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
    have hkIn0 : AtlasInChart D.O (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k := by
      rwa [← hfeq]
    have hCoc_f := hfCocycle i i j0 j y y hyf hyf
      ⟨by rw [(hAtA.2.2.1 i).1]; exact (hfSrc i).2 hyf, (hAtA.2.2.1 i).2 _ ((hfSrc i).2 hyf)⟩
      hj0.1 hjIn
    have hCoc_g := hgCocycle j0 j k k _ _ hj0.2 hjV hSameB hkIn0 hkIn_j
    have hU_i : A.c i i y = 1 := hA.1.2.1.1.2.1 i y ((hfSrc i).2 hyf)
    have hA_i : A.a i i y = 0 := hA.2.2.2.1.2.1 i y ((hfSrc i).2 hyf)
    have hU_k : D.c k k (atlasCoord D.phi (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k) = 1 :=
      hD.1.2.1.1.2.1 k _ ((hAtD.2.1 k _).2 (hAtD.2.2.2.2.1 _ _ hkIn0))
    have hA_k : D.a k k (atlasCoord D.phi (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k) = 0 :=
      hD.2.2.2.1.2.1 k _ ((hAtD.2.1 k _).2 (hAtD.2.2.2.2.1 _ _ hkIn0))
    dsimp only at hCoc_f hCoc_g
    rw [hU_i, mul_one, hA_i, mul_zero, zero_add] at hCoc_f
    rw [hU_k, one_mul, inv_one, one_mul, hA_k, add_zero] at hCoc_g
    have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, y)) j) ≠ 0 :=
      (hgContact j _ k hjV hkIn_j).1
    have hBc_ne : B.c j0 j (atlasCoord B.phi (f.f (i, y)) j0) ≠ 0 := by
      intro h0
      have h1 := hConB.1.2.2 j0 j j0 _ hSameB.1 (hAtB.2.2.2.2.1 _ _ hSameB.1)
      rw [h0, mul_zero, hConB.1.2.1 j0 _ ((hgSrc j0).2 hj0.2)] at h1; exact one_ne_zero h1.symm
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
    have hSameB := h4c1_atlas_same_trans_saturation hAtB
      (h4c1_atlas_same_symm_saturation hAtB (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame B.O B.phi (g.fInv (k, w)) (hEx.choose, atlasCoord B.phi (g.fInv (k, w)) hEx.choose)))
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
         ⟨by rw [(hAtB.2.2.1 j).1]; exact (hgSrc j).2 hjV,
          (hAtB.2.2.1 j).2 _ ((hgSrc j).2 hjV)⟩,
         hjV, h4c1_atlas_same_trans_saturation hAtD (h4c1_atlas_same_symm_saturation hAtD hSameD) hSr⟩⟩
    · rintro ⟨q, ⟨p0, hSp, hp0f, hSq1⟩, ⟨q0, hSq2, hq0g, hSr⟩⟩
      have hSfq : AtlasSame B.O B.phi (f.f p0) q0 := h4c1_atlas_same_trans_saturation hAtB hSq1 hSq2
      have hV : p0.2 ∈ fg.Vsrc p0.1 := ⟨hp0f, q0.1, hSfq.1, by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0g⟩
      have hSameD := (hfg_indep p0.1 p0.2 q0.1 hp0f hSfq.1 (by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0g)).1
      refine ⟨p0, hSp, hV, h4c1_atlas_same_trans_saturation hAtD hSameD ?_⟩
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
         ⟨by rw [(hAtB.2.2.1 j).1]; exact (hfTgt j).2 hjV,
          (hAtB.2.2.1 j).2 _ ((hfTgt j).2 hjV)⟩,
         hjV, h4c1_atlas_same_trans_saturation hAtA (h4c1_atlas_same_symm_saturation hAtA hSameA) hSp⟩⟩
    · rintro ⟨q, ⟨r0, hSr, hr0g, hSq1⟩, ⟨q0, hSq2, hq0f, hSp⟩⟩
      have hSgq : AtlasSame B.O B.phi (g.fInv r0) q0 := h4c1_atlas_same_trans_saturation hAtB hSq1 hSq2
      have hV : r0.2 ∈ fg.Vtgt r0.1 := ⟨hr0g, q0.1, hSgq.1, by dsimp only [atlasCoord]; rw [hSgq.2]; exact hq0f⟩
      have hSameA := hfgInv_indep r0.1 r0.2 q0.1 hr0g hSgq.1 (by dsimp only [atlasCoord]; rw [hSgq.2]; exact hq0f)
      refine ⟨r0, hSr, hV, h4c1_atlas_same_trans_saturation hAtA hSameA ?_⟩
      dsimp only [atlasCoord]; rw [hSgq.2]; exact hSp
  -- Sky coverage at 0 for Vsrc & Vtgt
  have hMap_fg : IsAtlasMapOn A.O A.phi D.O D.phi fg.Vsrc fg.f := by
    refine ⟨fun p1 p2 ⟨hp1f, j1, hj1In, hj1V⟩ ⟨hp2f, j2, hj2In, hj2V⟩ hS => ?_,
      fun p ⟨hpf, j, hjIn, hjV⟩ => ?_⟩
    · have hD1 := (hfg_indep p1.1 p1.2 j1 hp1f hj1In hj1V).1
      have hD2 := (hfg_indep p2.1 p2.2 j2 hp2f hj2In hj2V).1
      have hSf := hMap_f.1 p1 p2 hp1f hp2f hS
      have hSB := h4c1_atlas_same_trans_saturation hAtB
        (h4c1_atlas_same_symm_saturation hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (f.f p1) (j1, atlasCoord B.phi (f.f p1) j1)))
        (h4c1_atlas_same_trans_saturation hAtB hSf (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (f.f p2) (j2, atlasCoord B.phi (f.f p2) j2)))
      exact h4c1_atlas_same_trans_saturation hAtD hD1
        (h4c1_atlas_same_trans_saturation hAtD (hMap_g.1 _ _ hj1V hj2V hSB) (h4c1_atlas_same_symm_saturation hAtD hD2))
    · obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 p hpf
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_saturation hAtB hj0_at hjIn).1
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
      have hMem_jV := hDiff_j.continuousAt.preimage_mem_nhds ((hgSrc j).1.mem_nhds hjV)
      have hMem_f := (hfSrc p.1).1.mem_nhds hpf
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
      have hSB := h4c1_atlas_same_trans_saturation hAtB
        (h4c1_atlas_same_symm_saturation hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (g.fInv r1) (j1, atlasCoord B.phi (g.fInv r1) j1)))
        (h4c1_atlas_same_trans_saturation hAtB hSg (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (g.fInv r2) (j2, atlasCoord B.phi (g.fInv r2) j2)))
      exact h4c1_atlas_same_trans_saturation hAtA hA1
        (h4c1_atlas_same_trans_saturation hAtA (hMap_fInv.1 _ _ hj1V hj2V hSB) (h4c1_atlas_same_symm_saturation hAtA hA2))
    · obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_gInv.2 r hrg
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_saturation hAtB hj0_at hjIn).1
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
      have hMem_jV := hDiff_j.continuousAt.preimage_mem_nhds ((hfTgt j).1.mem_nhds hjV)
      have hMem_g := (hgTgt r.1).1.mem_nhds hrg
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
      have hov := (h4c1_atlas_in_overlap_saturation hAtB hj0_at hjIn).1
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
      have hovk := (h4c1_atlas_in_overlap_saturation hAtD hk0_at hkIn_j).1
      have hk_ev_g : ∀ᶠ z' in 𝓝 (atlasCoord B.phi (f.f (i, y)) j),
          z' ∈ g.Vsrc j ∧ AtlasInChart D.O (g.f (j, z')) k := by
        filter_upwards [(hgSrc j).1.mem_nhds hjV, hk0_in,
          hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' hzV h1 h2
        exact ⟨hzV, (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).1⟩
      have hMem_f := (hfSrc i).1.mem_nhds hyf
      have hEv_f : ∀ᶠ y' in 𝓝 y, y' ∈ f.Vsrc i ∧ AtlasInChart B.O (f.f (i, y')) j :=
        Filter.inter_mem hMem_f hIn_j_ev
      have hDiff_fu : DifferentiableAt ℂ (f.unit i j) y :=
        (hfUS i j).1.differentiableAt hEv_f
      have hDiff_fs : DifferentiableAt ℂ (f.shift i j) y :=
        (hfUS i j).2.differentiableAt hEv_f
      have hDiff_gu : DifferentiableAt ℂ (g.unit j k) (atlasCoord B.phi (f.f (i, y)) j) :=
        (hgUS j k).1.differentiableAt hk_ev_g
      have hDiff_gs : DifferentiableAt ℂ (g.shift j k) (atlasCoord B.phi (f.f (i, y)) j) :=
        (hgUS j k).2.differentiableAt hk_ev_g
      have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, y)) j) ≠ 0 :=
        (hgContact j _ k hjV hkIn_j).1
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
  have hCore : h4c2c_affineAtlasCore_saturation A D fg := by
    refine ⟨fun i => ⟨hVsrc_open i, fun _ hy => (hfSrc i).2 hy.1⟩,
      fun k => ⟨hVtgt_open k, fun _ hy => (hgTgt k).2 hy.1⟩, hMap_fg, hMap_fgInv,
      fun p r h => let ⟨q, hpq, hqr⟩ := (hMapsTo_fg p r).mp h;
        (hMapsTo_fgInv r p).mpr ⟨q, hgForward q r hqr, hfForward p q hpq⟩,
      fun p r h => let ⟨q, hrq, hqp⟩ := (hMapsTo_fgInv r p).mp h;
        (hMapsTo_fg p r).mpr ⟨q, hfBackward p q hqp, hgBackward q r hrq⟩,
      hUS_diff, ?_, ?_⟩
    · intro i y k ⟨hyf, j, hjIn, hjV⟩ hkIn
      have hind := (hfg_indep i y j hyf hjIn hjV).2 k hkIn
      have hfu := hfContact i y j hyf hjIn
      have hgu := hgContact j (atlasCoord B.phi (f.f (i, y)) j) k hjV hind.1
      refine ⟨by rw [hind.2.2.1]; exact mul_ne_zero hgu.1 hfu.1, fun w => ?_⟩
      obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 (i, y) hyf
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_saturation hAtB hj0_at hjIn).1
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
      have hovk := (h4c1_atlas_in_overlap_saturation hAtD hk0_at hind.1).1
      have hDiff_k : DifferentiableAt ℂ (fun z' => atlasCoord D.phi (g.f (j, z')) k)
          (atlasCoord B.phi (f.f (i, y)) j) := by
        have hEq : (fun z' => atlasCoord D.phi (g.f (j, z')) k) =ᶠ[𝓝 (atlasCoord B.phi (f.f (i, y)) j)]
            (fun z' => D.phi k0 k (atlasCoord D.phi (g.f (j, z')) k0)) := by
          filter_upwards [hk0_in, hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' h1 h2
          exact (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).2.symm
        exact (((hAtD.2.2.2.1 k0 k).differentiableAt ((hAtD.2.1 k0 k).1.mem_nhds hovk)).comp (atlasCoord B.phi (f.f (i, y)) j) hk0_diff).congr_of_eventuallyEq hEq
      have hk_ev_g : ∀ᶠ z' in 𝓝 (atlasCoord B.phi (f.f (i, y)) j),
          z' ∈ g.Vsrc j ∧ AtlasInChart D.O (g.f (j, z')) k := by
        filter_upwards [(hgSrc j).1.mem_nhds hjV, hk0_in,
          hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' hzV h1 h2
        exact ⟨hzV, (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).1⟩
      have hEq_coord : (fun y' => atlasCoord D.phi (fg.f (i, y')) k) =ᶠ[𝓝 y]
          (fun y' => atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y')) j)) k) := by
        filter_upwards [(hfSrc i).1.mem_nhds hyf, hIn_j_ev, hDiff_j.continuousAt.eventually hk_ev_g]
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
        h4c1_atlas_same_trans_saturation hAtB
          (h4c1_atlas_same_symm_saturation hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (f.f (i, y)) (j1, atlasCoord B.phi (f.f (i, y)) j1)))
          (h4c1_atlas_same_trans_saturation hAtB hSf (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (f.f (i2, y2)) (j2, atlasCoord B.phi (f.f (i2, y2)) j2)))
      have hCoc_f := hfCocycle i i2 j1 j2 y y2 hyf1 hyf2 hS hj1In hj2In
      have hCoc_g := hgCocycle j1 j2 k k2 _ _ hj1V hj2V hSB hind1.1 hind2.1
      have hgu2_ne : g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) ≠ 0 :=
        (hgContact j2 _ k2 hj2V hind2.1).1
      have hDc_ne : D.c k k2 (atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k) ≠ 0 := by
        intro h0
        have hSD := hMap_g.1 _ _ hj1V hj2V hSB
        have hkk2 : atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k ∈ D.O k k2 :=
          (h4c1_atlas_same_trans_saturation hAtD
            (h4c1_atlas_same_symm_saturation hAtD (⟨hind1.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) (k, atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k)))
            (h4c1_atlas_same_trans_saturation hAtD hSD (⟨hind2.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j2, atlasCoord B.phi (f.f (i2, y2)) j2)) (k2, atlasCoord D.phi (g.f (j2, atlasCoord B.phi (f.f (i2, y2)) j2)) k2)))).1
        have h1 := hD.1.2.1.1.2.2 k k2 k _ hkk2 (hAtD.2.2.2.2.1 _ _ hkk2)
        rw [h0, mul_zero, hD.1.2.1.1.2.1 k _ ((hAtD.2.1 k k2).2 hkk2)] at h1; exact one_ne_zero h1.symm
      have hBc_ne : B.c j1 j2 (atlasCoord B.phi (f.f (i, y)) j1) ≠ 0 := by
        intro h0
        have h1 := hConB.1.2.2 j1 j2 j1 _ hSB.1 (hAtB.2.2.2.2.1 _ _ hSB.1)
        rw [h0, mul_zero, hConB.1.2.1 j1 _ ((hgSrc j1).2 hj1V)] at h1; exact one_ne_zero h1.symm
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
      · have hfu2_ne : f.unit i2 j2 y2 ≠ 0 := (hfContact i2 y2 j2 hyf2 hj2In).1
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
          (hgContact j1 _ k hj1V hind1.1).1
        field_simp [hDc_ne, hgu1_ne]; ring
  refine ⟨hCore, hMapsTo_fg, ?_, hfg_indep, hfgInv_indep⟩
  intro x hfx hgx
  obtain ⟨r1, r2, hr⟩ := hfx
  obtain ⟨s1, s2, hs⟩ := hgx
  refine ⟨fun a z1 => s1 (r1 a z1).1 (r1 a z1).2, fun b z2 => s2 (r2 b z2).1 (r2 b z2).2,
    fun ab1 ab2 z => ?_⟩
  have h1 := hr ab1 ab2 z
  have h2 := hs (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
  refine ⟨(hMapsTo_fg _ _).mpr ⟨_, h1.1, h2.1⟩, ?_⟩
  intro i k hi; dsimp only; intro ⟨hyf, j, hjIn, hjV⟩ hkIn hkInQ
  have hind := (hfg_indep i (atlasCoord A.phi (A.Q x ab1 ab2 z) i) j hyf hjIn hjV).2 k hkIn
  have hSB_Q : AtlasSame B.O B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i))
      (B.Q (f.base x) (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) := by
    obtain ⟨p0, hSp, hp0V, hSq⟩ := h1.1
    exact h4c1_atlas_same_trans_saturation hAtB (hMap_f.1 _ _ hyf hp0V
      (h4c1_atlas_same_trans_saturation hAtA (h4c1_atlas_same_symm_saturation hAtA ⟨hi, rfl⟩) hSp)) hSq
  have hjInQ : AtlasInChart B.O (B.Q (f.base x) (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) j := by
    have hSsym := h4c1_atlas_same_symm_saturation hAtB hSB_Q
    exact (hAtB.2.2.2.2.2.2.1 _ _ j _ hSsym.1 (by rw [hSsym.2]; exact hjIn)).1
  have hCoord_j : atlasCoord B.phi (B.Q (f.base x) (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) j =
      atlasCoord B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i)) j := by
    have hc := (hAtB.2.2.2.2.2.2.1 _ _ j _ hSB_Q.1 (by rw [hSB_Q.2]; exact hjInQ)).2
    rw [hSB_Q.2] at hc; exact hc
  have htau1 := h1.2 i j hi hyf hjIn hjInQ
  have htau2 := h2.2 j k hjInQ (by rw [hCoord_j]; exact hjV) (by rw [hCoord_j]; exact hind.1) hkInQ
  dsimp only [id] at htau1 htau2 ⊢
  rw [hCoord_j] at htau2
  have hbase : fg.base x = g.base (f.base x) := rfl
  rw [hbase, htau2, htau1, hind.2.2.1, hind.2.2.2]
  have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i)) j) ≠ 0 :=
    (hgContact j _ k hjV hind.1).1
  have hfu_ne : f.unit i j (atlasCoord A.phi (A.Q x ab1 ab2 z) i) ≠ 0 :=
    (hfContact i _ j hyf hjIn).1
  field_simp [hgu_ne, hfu_ne]; ring


private theorem h4c2c_sat_refl_saturation {ι : Type} {C : CalibratedAffineTuple ι}
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p : ι × P9Pt} (hp : p.2 ∈ C.U p.1) :
    AtlasSame C.O C.phi p p :=
  ⟨by rwa [(h.2.2.1 p.1).1], (h.2.2.1 p.1).2 _ hp⟩

private theorem h4c2c_sat_symm_saturation {ι : Type} {C : CalibratedAffineTuple ι}
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p q : ι × P9Pt} (hs : AtlasSame C.O C.phi p q) :
    AtlasSame C.O C.phi q p := by
  refine ⟨?_, ?_⟩
  · rw [← hs.2]; exact h.2.2.2.2.1 _ _ hs.1
  · rw [← hs.2]; exact h.2.2.2.2.2.1 _ _ _ hs.1

private theorem h4c2c_sat_trans_saturation {ι : Type} {C : CalibratedAffineTuple ι}
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p q r : ι × P9Pt}
    (hpq : AtlasSame C.O C.phi p q) (hqr : AtlasSame C.O C.phi q r) :
    AtlasSame C.O C.phi p r := by
  have hc := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (by rw [hpq.2]; exact hqr.1)
  exact ⟨hc.1, by rw [← hc.2, hpq.2, hqr.2]⟩

private theorem h4c2c_sat_chart_saturation {ι : Type} {C : CalibratedAffineTuple ι}
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p q : ι × P9Pt} {j : ι}
    (hs : AtlasSame C.O C.phi p q) (hj : AtlasInChart C.O q j) :
    AtlasInChart C.O p j ∧ atlasCoord C.phi p j = atlasCoord C.phi q j := by
  have hc := h.2.2.2.2.2.2.1 p.1 q.1 j p.2 hs.1 (by rw [hs.2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord]; rw [← hc.2, hs.2]⟩

private theorem h4c2c_sat_id_graph_saturation {ι : Type} {C : CalibratedAffineTuple ι}
    (hAt : IsHoloAtlas 5 C.U C.O C.phi) {p q : ι × P9Pt} :
    AtlasMapsTo C.O C.phi C.O C.phi (idCalibratedAffineHom C).Vsrc
      (idCalibratedAffineHom C).f p q ↔ AtlasSame C.O C.phi p q := by
  constructor
  · rintro ⟨p0, hp, _, hq⟩
    exact h4c2c_sat_trans_saturation hAt hp hq
  · intro hq
    have hpU := (hAt.2.1 p.1 q.1).2 hq.1
    exact ⟨p, h4c2c_sat_refl_saturation hAt hpU, hpU, hq⟩

/-- Saturating the comparison on the existing atlases retains the physical full-spin
arrow and its calibrated affine germ, and admits every chart representative of both
marked skies. -/
private theorem h4c2c_saturate_physical_arrow_saturation (hRecognition : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (hBase0 : h.base 0 = 0) :
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    let sat := h4CompAffHom D (h4CompAffHom C (idCalibratedAffineHom C) h) (idCalibratedAffineHom D)
    IsCalibratedAffinePhysicalArrow C D rho E phi psi sat A ∧ sat.base = h.base ∧
    CalibratedAffinePhysicalArrowGermEq C D (sat, A) (h, A) ∧
    (∀ a b z i, AtlasInChart C.O (C.Q 0 a b z) i → atlasCoord C.phi (C.Q 0 a b z) i ∈ sat.Vsrc i) ∧
    (∀ a b z j, AtlasInChart D.O (D.Q (h.base 0) a b z) j →
      atlasCoord D.phi (D.Q (h.base 0) a b z) j ∈ sat.Vtgt j) ∧
    (∀ p q, AtlasMapsTo C.O C.phi D.O D.phi sat.Vsrc sat.f p q ↔
      AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f p q) ∧
    (∀ i j x y, x ∈ sat.Vsrc i → AtlasSame C.O C.phi (i, x) (j, y) → y ∈ sat.Vsrc j) ∧
    (∀ i j x y, x ∈ sat.Vtgt i → AtlasSame D.O D.phi (i, x) (j, y) → y ∈ sat.Vtgt j) ∧
    (∀ (i i' : ι) (j : κ) (x x' : P9Pt), x ∈ sat.Vsrc i → x' ∈ h.Vsrc i' →
      AtlasSame C.O C.phi (i, x) (i', x') →
      AtlasInChart D.O (sat.f (i, x)) j → AtlasInChart D.O (h.f (i', x')) j →
      h.unit i' j x' * C.c i i' x = sat.unit i j x ∧
      (h.unit i' j x')⁻¹ * C.a i i' x + h.shift i' j x' = sat.shift i j x) := by
  intro C D sat
  let pre := h4CompAffHom C (idCalibratedAffineHom C) h
  have hC : IsCalibratedAffineObject Lam C := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD : IsCalibratedAffineObject Lam D := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtC := hC.1.1
  have hAtD := hD.1.1
  have hIdC := h4c2c_fixed_atlas_core_saturation (hRecognition.2.1.1 Lam ι C hC)
  have hIdD := h4c2c_fixed_atlas_core_saturation (hRecognition.2.1.1 Lam κ D hD)
  have hCore := h4c2c_physical_atlas_core_saturation hArr
  obtain ⟨hPre, hPreGraph, hPreSky, hPreChoice, _⟩ :=
    h4c2c_comp_affine_atlas_saturation hC hC hD hIdC.1 hCore.1
  obtain ⟨hSat, hSatGraph, hSatSky, hSatChoice, _⟩ :=
    h4c2c_comp_affine_atlas_saturation hC hD hD hPre hIdD.1
  have hB : sat.base = h.base := rfl
  obtain ⟨hAn, hBall, hInv, hDer, hSrc, hTgt, _, hI, _, _, _, _, _, _⟩ := hArr
  have hPreV (i : ι) (x : P9Pt) (hx : x ∈ C.U i) {i2 : ι} {x2 : P9Pt}
      (hx2 : x2 ∈ h.Vsrc i2) (hs : AtlasSame C.O C.phi (i, x) (i2, x2)) :
      x ∈ pre.Vsrc i := by
    refine ⟨hx, i2, hs.1, ?_⟩
    change C.phi i i2 x ∈ h.Vsrc i2
    exact hs.2.symm ▸ hx2
  have hSatV (i : ι) (x : P9Pt) (hx : x ∈ pre.Vsrc i) : x ∈ sat.Vsrc i := by
    obtain ⟨j, hj, _⟩ := hPre.2.2.1.2 (i, x) hx
    have hj0 := hj.self_of_nhds
    exact ⟨hx, j, hj0, (hAtD.2.1 j _).2 (hAtD.2.2.2.2.1 _ j hj0)⟩
  have hAllS : ∀ a b z i, AtlasInChart C.O (C.Q 0 a b z) i →
      atlasCoord C.phi (C.Q 0 a b z) i ∈ sat.Vsrc i := by
    intro a b z i hi
    obtain ⟨⟨i2, x2⟩, hp, hx2⟩ := hSrc.2 (C.Q 0 a b z) ⟨a, b, z, rfl⟩
    have hq : AtlasSame C.O C.phi (C.Q 0 a b z) (i, atlasCoord C.phi (C.Q 0 a b z) i) :=
      ⟨hi, rfl⟩
    exact hSatV _ _ (hPreV i _ ((hAtC.2.1 i _).2 (hAtC.2.2.2.2.1 _ i hi)) hx2
      (h4c2c_sat_trans_saturation hAtC (h4c2c_sat_symm_saturation hAtC hq) hp))
  have hAllT : ∀ a b z j, AtlasInChart D.O (D.Q (h.base 0) a b z) j →
      atlasCoord D.phi (D.Q (h.base 0) a b z) j ∈ sat.Vtgt j := by
    intro a b z j hj
    obtain ⟨⟨j2, y2⟩, hp, hy2⟩ := hTgt.2 (D.Q (h.base 0) a b z) ⟨a, b, z, rfl⟩
    have hq : AtlasSame D.O D.phi (D.Q (h.base 0) a b z)
        (j, atlasCoord D.phi (D.Q (h.base 0) a b z) j) := ⟨hj, rfl⟩
    have hs := h4c2c_sat_trans_saturation hAtD (h4c2c_sat_symm_saturation hAtD hq) hp
    refine ⟨(hAtD.2.1 j _).2 (hAtD.2.2.2.2.1 _ j hj), j2, hs.1, ?_⟩
    change D.phi j j2 (atlasCoord D.phi (D.Q (h.base 0) a b z) j) ∈ pre.Vtgt j2
    rw [hs.2]
    obtain ⟨i2, hi, _⟩ := hI.2 (j2, y2) hy2
    exact ⟨hy2, i2, hi.self_of_nhds, (hAtC.2.1 i2 _).2 (hAtC.2.2.2.2.1 _ _ hi.self_of_nhds)⟩
  have hSnb : IsAtlasNbhd C.U C.O C.phi sat.Vsrc {p | ∃ a b z, p = C.Q 0 a b z} := by
    refine ⟨hSat.1, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    obtain ⟨q, hpq, _⟩ := hSrc.2 (C.Q 0 a b z) ⟨a, b, z, rfl⟩
    exact ⟨(q.1, atlasCoord C.phi (C.Q 0 a b z) q.1), ⟨hpq.1, rfl⟩, hAllS a b z q.1 hpq.1⟩
  have hTnb : IsAtlasNbhd D.U D.O D.phi sat.Vtgt {p | ∃ a b z, p = D.Q (sat.base 0) a b z} := by
    rw [hB]
    refine ⟨hSat.2.1, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    obtain ⟨q, hpq, _⟩ := hTgt.2 (D.Q (h.base 0) a b z) ⟨a, b, z, rfl⟩
    exact ⟨(q.1, atlasCoord D.phi (D.Q (h.base 0) a b z) q.1), ⟨hpq.1, rfl⟩, hAllT a b z q.1 hpq.1⟩
  have hSameGraph : ∀ p q, AtlasMapsTo C.O C.phi D.O D.phi sat.Vsrc sat.f p q ↔
      AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f p q := by
    intro p q
    constructor
    · intro hm
      obtain ⟨b, hb, hbq⟩ := (hSatGraph p q).1 hm
      obtain ⟨a, hpa, hab⟩ := (hPreGraph p b).1 hb
      obtain ⟨p0, hp0, h0, hq0⟩ := hab
      exact ⟨p0, h4c2c_sat_trans_saturation hAtC ((h4c2c_sat_id_graph_saturation hAtC).1 hpa) hp0, h0,
        h4c2c_sat_trans_saturation hAtD hq0 ((h4c2c_sat_id_graph_saturation hAtD).1 hbq)⟩
    · rintro ⟨p0, hp0, h0, hq0⟩
      have hqU := (hAtD.2.1 q.1 _).2 (hAtD.2.2.2.2.1 _ _ hq0.1)
      rw [hq0.2] at hqU
      have h0U := (hSrc.1 p0.1).2 h0
      refine (hSatGraph p q).2 ⟨q, ?_,
        (h4c2c_sat_id_graph_saturation hAtD).2 (h4c2c_sat_refl_saturation hAtD hqU)⟩
      exact (hPreGraph p q).2 ⟨p0, (h4c2c_sat_id_graph_saturation hAtC).2 hp0,
        p0, h4c2c_sat_refl_saturation hAtC h0U, h0, hq0⟩
  have hSMap : ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt_saturation C D sat x := by
    have hBaseTendsto : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      simpa only [hBase0] using hAn.continuousAt.tendsto
    filter_upwards [hIdC.2, hCore.2, hBaseTendsto.eventually hIdD.2] with x hxId hxH hxTarget
    exact hSatSky x (hPreSky x hxId hxH) hxTarget
  have hSatArrow : IsCalibratedAffinePhysicalArrow C D rho E phi psi sat A := by
    obtain ⟨_, _, hSF, hSI, hSFI, hSIF, hSD, hSC, hSCo⟩ := hSat
    exact ⟨hAn, hBall, hInv, hDer, hSnb, hTnb, hSF, hSI, hSFI, hSIF, hSD, hSC, hSCo, hSMap⟩
  have hSrcStable : ∀ i j x y, x ∈ sat.Vsrc i → AtlasSame C.O C.phi (i, x) (j, y) →
      y ∈ sat.Vsrc j := by
    intro i j x y hx hxy
    obtain ⟨_, k, hk, hkV⟩ := hx.1
    have hxy' := h4c2c_sat_symm_saturation hAtC hxy
    have hs := h4c2c_sat_trans_saturation hAtC hxy'
      (show AtlasSame C.O C.phi (i, x) (k, atlasCoord C.phi (i, x) k) from ⟨hk, rfl⟩)
    exact hSatV _ _ (hPreV _ _ ((hAtC.2.1 j i).2 hxy'.1) hkV hs)
  have hTgtStable : ∀ i j x y, x ∈ sat.Vtgt i → AtlasSame D.O D.phi (i, x) (j, y) →
      y ∈ sat.Vtgt j := by
    intro i j x y hx hxy
    obtain ⟨_, k, hk, hkV⟩ := hx
    have hxy' := h4c2c_sat_symm_saturation hAtD hxy
    have hs := h4c2c_sat_trans_saturation hAtD hxy'
      (show AtlasSame D.O D.phi (i, x) (k, atlasCoord D.phi (i, x) k) from ⟨hk, rfl⟩)
    refine ⟨(hAtD.2.1 j i).2 hxy'.1, k, hs.1, ?_⟩
    change D.phi j k y ∈ pre.Vtgt k
    rw [hs.2]
    exact hkV
  have hAffine : ∀ (i i' : ι) (j : κ) (x x' : P9Pt), x ∈ sat.Vsrc i → x' ∈ h.Vsrc i' →
      AtlasSame C.O C.phi (i, x) (i', x') →
      AtlasInChart D.O (sat.f (i, x)) j → AtlasInChart D.O (h.f (i', x')) j →
      h.unit i' j x' * C.c i i' x = sat.unit i j x ∧
      (h.unit i' j x')⁻¹ * C.a i i' x + h.shift i' j x' = sat.shift i j x := by
    intro i i2 j x x2 hx hx2 hxx2 hSatJ hHJ
    have hxU : x ∈ C.U i := (hSat.1 i).2 hx
    have hCoord : atlasCoord C.phi ((idCalibratedAffineHom C).f (i, x)) i2 = x2 := hxx2.2
    have hV : atlasCoord C.phi ((idCalibratedAffineHom C).f (i, x)) i2 ∈ h.Vsrc i2 := hCoord.symm ▸ hx2
    have hPreLaws := (hPreChoice i x i2 hxU hxx2.1 hV).2
    rw [hCoord] at hPreLaws
    obtain ⟨k, hk, hkU⟩ := hx.2
    have hSatSame := (hSatChoice i x k hx.1 hk hkU).1
    have hSP : AtlasSame D.O D.phi (sat.f (i, x)) (pre.f (i, x)) :=
      h4c2c_sat_trans_saturation hAtD hSatSame (h4c2c_sat_symm_saturation hAtD ⟨hk, rfl⟩)
    have hpJ := (h4c2c_sat_chart_saturation hAtD (h4c2c_sat_symm_saturation hAtD hSP) hSatJ).1
    have hY : atlasCoord D.phi (pre.f (i, x)) j ∈ D.U j :=
      (hAtD.2.1 j _).2 (hAtD.2.2.2.2.1 _ j hpJ)
    have hUnitD := hD.1.2.1.1.2.1 j _ hY
    have hShiftD := hD.2.2.2.1.2.1 j _ hY
    obtain ⟨_, _, hSatU, hSatA⟩ := (hSatChoice i x j hx.1 hpJ hY).2 j hSatJ
    obtain ⟨_, _, hPreU, hPreA⟩ := hPreLaws j hpJ
    change sat.unit i j x = D.c j j _ * pre.unit i j x at hSatU
    change sat.shift i j x = (D.c j j _)⁻¹ * pre.shift i j x + D.a j j _ at hSatA
    change pre.unit i j x = h.unit i2 j x2 * C.c i i2 x at hPreU
    change pre.shift i j x = (h.unit i2 j x2)⁻¹ * C.a i i2 x + h.shift i2 j x2 at hPreA
    rw [hUnitD, one_mul] at hSatU
    rw [hUnitD, inv_one, one_mul, hShiftD, add_zero] at hSatA
    exact ⟨hPreU.symm.trans hSatU.symm, hPreA.symm.trans hSatA.symm⟩
  refine ⟨hSatArrow, hB, ⟨?_, rfl⟩, hAllS, hAllT, hSameGraph, hSrcStable, hTgtStable, hAffine⟩
  refine ⟨Filter.Eventually.of_forall (congrFun hB), h.Vsrc, hSrc, ?_, ?_, ?_⟩
  · rintro p ⟨q, hq, hqV⟩
    have hqU := (hSrc.1 q.1).2 hqV
    exact ⟨⟨q, hq, hSatV _ _ (hPreV _ _ hqU hqV (h4c2c_sat_refl_saturation hAtC hqU))⟩, q, hq, hqV⟩
  · exact fun p q _ => hSameGraph p q
  · exact fun i i' j x x' hx hx' _ => hAffine i i' j x x' hx hx'

/-- Compose the given arrow with the calibrated identity on each side. The
holomorphic-atlas and affine cocycle laws preserve the comparison's germ. -/
private theorem S_h_4c2c_fixed_mark_physical_chart_saturation_v1_v1
    (hRecognition : T_5_7_affine_recognition_v1) : T_h_4c2c_fixed_mark_physical_chart_saturation_v1 := by
  intro Lam ι κ O1 O2 rho E phi psi h A hO1 hO2 hArr hBase0
  exact h4c2c_saturate_physical_arrow_saturation hRecognition hO1 hO2 hArr hBase0

/-- Select one finite pair of ball charts for the given physical arrow, also
quantizing against any supplied finite target cells. The source balls lie
inside the specified parents, retaining their chart labels and module patches. -/
private def T_h_4c2c_independent_quantized_chart_cells_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ α : Type) (d : ℕ)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin)
    (parent1 : α → ι) (U : α → Set P9Pt) (refExtra : Fin d → κ) (KExtra : Fin d → Set P9Pt),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i) →
    (∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j) →
    (∀ p, IsOpen (U p)) → h4c2c_chartsCoverSky O1 0 parent1 U →
    (∀ b, IsCompact (KExtra b) ∧ KExtra b ⊆ O2.UY (refExtra b)) →
    ∃ (m n : ℕ) (parent : Fin m → α) (ref2 : Fin n → κ)
      (c1 : Fin m → P9Pt) (c2 : Fin n → P9Pt) (r1 : Fin m → ℝ) (r2 : Fin n → ℝ)
      (k : Fin m → Fin n → F1ZSym → F1ZSym) (kExtra : Fin m → Fin d → F1ZSym → F1ZSym),
      let ref1 := parent1 ∘ parent
      let V1 := fun a => Metric.ball (c1 a) (r1 a)
      let V2 := fun b => Metric.ball (c2 b) (r2 b)
      (∀ a, 0 < r1 a ∧ Metric.closedBall (c1 a) (r1 a) ⊆ U (parent a) ∧
        Metric.closedBall (c1 a) (r1 a) ⊆ h.Vsrc (ref1 a)) ∧
      (∀ b, 0 < r2 b ∧ Metric.closedBall (c2 b) (r2 b) ⊆ O2.UY (ref2 b)) ∧
      h4c2c_chartsCoverSky O1 0 ref1 V1 ∧
      h4c2c_chartsCoverSky O2 0 ref2 V2 ∧
      h4c2c_chartsCoverSky O2 (h.base 0) ref2 V2 ∧
      (∀ a b, f1IsSheafLocalOpMap (O1.UOp (ref1 a))
        (h4c2c_cellPhase O1 O2 h (ref1 a) (ref2 b) (V1 a) (V2 b)) (k a b)
        (opCompPhaseMap O1 h (ref1 a) (ref2 b))) ∧
      ∀ a b, f1IsSheafLocalOpMap (O1.UOp (ref1 a))
        (h4c2c_cellPhase O1 O2 h (ref1 a) (refExtra b) (V1 a) (KExtra b)) (kExtra a b)
        (opCompPhaseMap O1 h (ref1 a) (refExtra b))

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

/-- The balls cover the specified sky in the module patches of their parent charts. -/
private def h4c2c_ballsCoverSky_cells {ι β : Type} (O : IndependentOperatorTuple ι) (x : MPt)
    (ref : β → ι) (c : β → P9Pt) (r : β → ℝ) : Prop :=
  ∀ (a b : Bool) (z : ℂ × ℂ), ∃ w : β,
    let τ := O.modPatch (ref w)
    (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
    AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) (ref w) ∧
    atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) (ref w) ∈ Metric.ball (c w) (r w)

private theorem h4c2c_plain_ball_cover_cells {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY) (hNear : h4HasLocalSkyModuleDataV1 O x) :
    ∃ (n : ℕ) (ref : Fin n → ι) (c : Fin n → P9Pt) (r : Fin n → ℝ),
      (∀ a, 0 < r a ∧ Metric.closedBall (c a) (r a) ⊆ O.UY (ref a)) ∧
      h4c2c_ballsCoverSky_cells O x ref c r := by
  obtain ⟨W, hW, _, hHol, hAll⟩ := hNear
  have hx := mem_of_mem_nhds hW
  have hMod := (hAll x hx).2.2
  have hCov (a b : Bool) (z : ℂ × ℂ) : ∃ i : ι,
      let τ := O.modPatch i
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) i ∧
      let c := atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) i
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall c r ⊆ O.UY i ∧ True := by
    obtain ⟨i, ha, hb, hi⟩ := hMod.2.2.2.1 a b z
    refine ⟨i, ha, hb, hi, ?_⟩
    let τ := O.modPatch i
    let c := atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (a, b) τ z)) i
    have hc : c ∈ O.UY i := (hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ i hi)
    obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp ((hAt.1 i).mem_nhds hc)
    refine ⟨r / 2, half_pos hr, ?_, trivial⟩
    exact fun _ hy => hR (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr)))
  obtain ⟨n, ref, c, r, hCells, hCov⟩ :=
    h4c2c_extract_finite_certified_ball_cover_cells O (fun _ _ _ => True) hx hAt hHol hCov
  exact ⟨n, ref, c, r, fun a => ⟨(hCells a).1, (hCells a).2.1⟩, hCov⟩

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
      h4c2c_ballsCoverSky_cells O1 0 (parent1 ∘ parent) c r ∧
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

/-- Choose target cells for the two indicated skies, then quantize against
them and the additional prescribed cells in one finite source selection. -/
private theorem S_h_4c2c_independent_quantized_chart_cells_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) : T_h_4c2c_independent_quantized_chart_cells_v1 := by
  classical
  intro Lam ι κ α d O1 O2 rho E phi psi h A parent1 U refExtra KExtra hO1 hO2 hArr
    hLoc1 hLoc2 hLocM hKeep1 hKeep2 hOpen hCover hExtra
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨na, ida, ca, ra, hCa, hCovA⟩ := h4c2c_plain_ball_cover_cells hAt2 hLoc2
  obtain ⟨nb, idb, cb, rb, hCb, hCovB⟩ := h4c2c_plain_ball_cover_cells hAt2 hLocM
  let ref2 : Fin (na + nb) → κ := Fin.addCases ida idb
  let c2 : Fin (na + nb) → P9Pt := Fin.addCases ca cb
  let r2 : Fin (na + nb) → ℝ := Fin.addCases ra rb
  have hC2 : ∀ q, 0 < r2 q ∧ Metric.closedBall (c2 q) (r2 q) ⊆ O2.UY (ref2 q) := by
    intro q
    refine Fin.addCases (fun a => ?_) (fun b => ?_) q
    · simpa [ref2, c2, r2] using hCa a
    · simpa [ref2, c2, r2] using hCb b
  have hCov2a : h4c2c_ballsCoverSky_cells O2 0 ref2 c2 r2 := by
    intro a b z
    obtain ⟨q, hq⟩ := hCovA a b z
    exact ⟨Fin.castAdd nb q, by simpa [ref2, c2, r2] using hq⟩
  have hCov2b : h4c2c_ballsCoverSky_cells O2 (h.base 0) ref2 c2 r2 := by
    intro a b z
    obtain ⟨q, hq⟩ := hCovB a b z
    exact ⟨Fin.natAdd na q, by simpa [ref2, c2, r2] using hq⟩
  let ref : Fin (na + nb) ⊕ Fin d → κ := Sum.elim ref2 refExtra
  let K : Fin (na + nb) ⊕ Fin d → Set P9Pt :=
    Sum.elim (fun q => Metric.closedBall (c2 q) (r2 q)) KExtra
  have hK : ∀ q, IsCompact (K q) := by
    rintro (q | q)
    · exact isCompact_closedBall _ _
    · exact (hExtra q).1
  have hKU : ∀ q, K q ⊆ O2.UY (ref q) := by
    rintro (q | q)
    · exact (hC2 q).2
    · exact (hExtra q).2
  obtain ⟨m, parent, c1, r1, k, hC1, hCov1, hKall⟩ :=
    h4c2c_quantize_against_fixed_target_cells_cells hC2a hO1 hO2 hArr hLoc1 hLocM hKeep1 hKeep2
      parent1 U hOpen hCover ref K hK hKU
  refine ⟨m, na + nb, parent, ref2, c1, c2, r1, r2, (fun a b => k a (.inl b)),
    (fun a b => k a (.inr b)), hC1, hC2, hCov1, hCov2a, hCov2b, ?_, ?_⟩
  · intro a b Vs Vt hVso hVsc hs hVto hVtc ht hm
    refine (hKall a (.inl b)).2 Vs Vt hVso hVsc hs hVto hVtc ?_ hm
    intro q hq
    have hq' := ht hq
    exact ⟨hq'.1, Metric.ball_subset_closedBall hq'.2.1, hq'.2.2⟩
  · intro a b
    exact (hKall a (.inr b)).2

/-- Transport the fixed-mark physical arrow and the whole-domain quantizers onto the
specified finite pair. A second representative of the same parent graph
and affine chart law gives the same refined germ. -/
private def T_h_4c2c_fixed_mark_independent_chart_transport_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type) (m n : ℕ)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (ref1 : Fin m → ι) (ref2 : Fin n → κ) (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
    (R1 : H4C2cChosenRefinement Lam O1 ref1 U1) (R2 : H4C2cChosenRefinement Lam O2 ref2 U2)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : Fin m → Fin n → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A →
    (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i) →
    (∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j) →
    (∀ i j x y, x ∈ h.Vtgt i → AtlasSame O2.OY O2.phiY (i, x) (j, y) → y ∈ h.Vtgt j) →
    (∀ a, U1 a ⊆ h.Vsrc (ref1 a)) →
    (∀ i j, f1IsSheafLocalOpMap (O1.UOp (ref1 i))
      (h4c2c_cellPhase O1 O2 h (ref1 i) (ref2 j) (U1 i) (U2 j)) (k i j)
      (opCompPhaseMap O1 h (ref1 i) (ref2 j))) →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    let H := h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom
    H.base = h.base ∧
    h4c2cIsQuantizedOperatorArrow R1.object R2.object rho E phi psi H A k ∧
    ∀ q : CalibratedAffineHom ι κ,
      IsCalibratedAffinePhysicalArrow C D rho E phi psi q A →
      h.base = q.base →
      (∀ x y, AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f x y ↔
        AtlasMapsTo C.O C.phi D.O D.phi q.Vsrc q.f x y) →
      (∀ i i' j x x', x ∈ h.Vsrc i → x' ∈ q.Vsrc i' →
        AtlasSame C.O C.phi (i, x) (i', x') →
        AtlasInChart D.O (h.f (i, x)) j → AtlasInChart D.O (q.f (i', x')) j →
        q.unit i' j x' * C.c i i' x = h.unit i j x ∧
        (q.unit i' j x')⁻¹ * C.a i i' x + q.shift i' j x' = h.shift i j x) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine R1.object) (opToCalibratedAffine R2.object)
        (H, A) (h4CompAffHom D (h4CompAffHom C R1.fromHom q) R2.toHom, A)

private theorem h4c2_atlasSame_symm_transport {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans_transport {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same_transport {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans_transport hAt (h4c2_atlasSame_symm_transport hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private theorem h4c2_atlasMapsTo_coord_transport {ι κ : Type}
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
    h4c2_atlasSame_trans_transport hAt1 (h4c2_atlasSame_symm_transport hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans_transport hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same_transport hAt2 (h4c2_atlasSame_symm_transport hAt2 hsame2) hj

private def opCompDgood_transport {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private lemma h4c1_atlas_in_overlap_transport {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private lemma h4c1_atlas_same_symm_transport {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩

private lemma h4c1_atlas_same_trans_transport {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

/-- The chartwise contact-affine data of a comparison, independent of its
source mark and of the target point of the base map. -/
private def h4c2c_affineAtlasCore_transport {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) : Prop :=
  (∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ C1.U i) ∧
  (∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ C2.U j) ∧
  IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f ∧
  IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv ∧
  (∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q →
    AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p) ∧
  (∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p →
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q) ∧
  (∀ (i : ι) (j : κ),
    DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} ∧
    DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j}) ∧
  (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
    h.unit i j y ≠ 0 ∧
    ∀ w : Fin 5 → ℂ,
      C2.alpha j (atlasCoord C2.phi (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord C2.phi (h.f (i, y')) j) y w) =
      h.unit i j y * C1.alpha i y w) ∧
  (∀ (i i2 : ι) (j j2 : κ) (y y2 : Fin 5 → ℂ),
    y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
    AtlasSame C1.O C1.phi (i, y) (i2, y2) →
    AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
    let y' := atlasCoord C2.phi (h.f (i, y)) j
    h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 y' * h.unit i j y ∧
    (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 =
      (C2.c j j2 y')⁻¹ * h.shift i j y + C2.a j j2 y')

/-- The fixed-mark comparison supplies the same atlas core and its marked sky family. -/
private theorem h4c2c_fixed_atlas_core_transport {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    h4c2c_affineAtlasCore_transport C1 C2 h ∧ ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt C1 C2 h x := by
  obtain ⟨_, _, _, hS, hT, hF, hI, hFI, hIF, hD, hC, hCo, hSky⟩ := hh
  exact ⟨⟨hS.1, hT.1, hF, hI, hFI, hIF, hD, hC, hCo⟩, hSky⟩

/-- Physical comparisons supply the chartwise core over the original moving base map. -/
private theorem h4c2c_physical_atlas_core_transport {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hh : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    h4c2c_affineAtlasCore_transport C1 C2 h ∧ ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt C1 C2 h x := by
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hFI, hIF, hD, hC, hCo, hSky⟩ := hh
  exact ⟨⟨hS.1, hT.1, hF, hI, hFI, hIF, hD, hC, hCo⟩, hSky⟩

/-- Composition on chartwise affine data and on the same moving sky, with the
exact atlas-map relation of the two supplied comparisons. -/
private theorem h4c2c_comp_affine_atlas_transport {Lam : ℂ} {α β γ : Type}
    {A : CalibratedAffineTuple α} {B : CalibratedAffineTuple β} {D : CalibratedAffineTuple γ}
    (hA : IsCalibratedAffineObject Lam A) (hB : IsCalibratedAffineObject Lam B)
    (hD : IsCalibratedAffineObject Lam D)
    {f : CalibratedAffineHom α β} {g : CalibratedAffineHom β γ}
    (hf : h4c2c_affineAtlasCore_transport A B f) (hg : h4c2c_affineAtlasCore_transport B D g) :
    let fg := h4CompAffHom B f g
    h4c2c_affineAtlasCore_transport A D fg ∧
    (∀ p r,
      AtlasMapsTo A.O A.phi D.O D.phi fg.Vsrc fg.f p r ↔
        ∃ q, AtlasMapsTo A.O A.phi B.O B.phi f.Vsrc f.f p q ∧
          AtlasMapsTo B.O B.phi D.O D.phi g.Vsrc g.f q r) ∧
    (∀ x, h4c2c_affineSkyMapAt A B f x → h4c2c_affineSkyMapAt B D g (f.base x) →
      h4c2c_affineSkyMapAt A D fg x) ∧
    (∀ (i : α) (y : P9Pt) (j : β),
      y ∈ f.Vsrc i → AtlasInChart B.O (f.f (i, y)) j →
      atlasCoord B.phi (f.f (i, y)) j ∈ g.Vsrc j →
      AtlasSame D.O D.phi (fg.f (i, y)) (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) ∧
      ∀ (k : γ), AtlasInChart D.O (fg.f (i, y)) k →
        AtlasInChart D.O (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k ∧
        atlasCoord D.phi (fg.f (i, y)) k = atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k ∧
        fg.unit i k y = g.unit j k (atlasCoord B.phi (f.f (i, y)) j) * f.unit i j y ∧
        fg.shift i k y =
          (g.unit j k (atlasCoord B.phi (f.f (i, y)) j))⁻¹ * f.shift i j y +
            g.shift j k (atlasCoord B.phi (f.f (i, y)) j)) ∧
    (∀ (k : γ) (w : P9Pt) (j : β),
      w ∈ g.Vtgt k → AtlasInChart B.O (g.fInv (k, w)) j →
      atlasCoord B.phi (g.fInv (k, w)) j ∈ f.Vtgt j →
      AtlasSame A.O A.phi (fg.fInv (k, w)) (f.fInv (j, atlasCoord B.phi (g.fInv (k, w)) j))) := by
  intro fg
  obtain ⟨hfSrc, hfTgt, hMap_f, hMap_fInv, hfForward, hfBackward, hfUS, hfContact, hfCocycle⟩ := hf
  obtain ⟨hgSrc, hgTgt, hMap_g, hMap_gInv, hgForward, hgBackward, hgUS, hgContact, hgCocycle⟩ := hg
  have hAtA := hA.1.1
  have hAtB := hB.1.1
  have hAtD := hD.1.1
  have hConB := hB.1.2.1
  have hTorB := hB.2.2.2.1
  have hVsrc_open : ∀ i, IsOpen (fg.Vsrc i) := by
    intro i; rw [Metric.isOpen_iff]; intro y ⟨hyf, j, hjIn, hjV⟩
    obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 (i, y) hyf
    have hIn_ev : ∀ᶠ y' in 𝓝 y, AtlasInChart B.O (f.f (i, y')) j := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_transport hAtB hj0_at hjIn).1
      filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
      exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).1
    have hDiff_j : DifferentiableAt ℂ (fun y' => atlasCoord B.phi (f.f (i, y')) j) y := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_transport hAtB hj0_at hjIn).1
      have hEq : (fun y' => atlasCoord B.phi (f.f (i, y')) j) =ᶠ[𝓝 y]
          (fun y' => B.phi j0 j (atlasCoord B.phi (f.f (i, y')) j0)) := by
        filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
        exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).2.symm
      exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp y hj0_diff).congr_of_eventuallyEq hEq
    have hMem_j := hDiff_j.continuousAt.preimage_mem_nhds ((hgSrc j).1.mem_nhds hjV)
    have hMem_f := (hfSrc i).1.mem_nhds hyf
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hMem_f (Filter.inter_mem hIn_ev hMem_j))
    exact ⟨r, hr, fun y' hy' => let ⟨h1, h2, h3⟩ := hsub (Metric.mem_ball.mp hy'); ⟨h1, j, h2, h3⟩⟩
  have hVtgt_open : ∀ k, IsOpen (fg.Vtgt k) := by
    intro k; rw [Metric.isOpen_iff]; intro w ⟨hwg, j, hjIn, hjV⟩
    obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_gInv.2 (k, w) hwg
    have hIn_ev : ∀ᶠ w' in 𝓝 w, AtlasInChart B.O (g.fInv (k, w')) j := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_transport hAtB hj0_at hjIn).1
      filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
      exact (hAtB.2.2.2.2.2.2.1 (g.fInv (k, w')).1 j0 j (g.fInv (k, w')).2 h1 h2).1
    have hDiff_j : DifferentiableAt ℂ (fun w' => atlasCoord B.phi (g.fInv (k, w')) j) w := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_transport hAtB hj0_at hjIn).1
      have hEq : (fun w' => atlasCoord B.phi (g.fInv (k, w')) j) =ᶠ[𝓝 w]
          (fun w' => B.phi j0 j (atlasCoord B.phi (g.fInv (k, w')) j0)) := by
        filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
        exact (hAtB.2.2.2.2.2.2.1 (g.fInv (k, w')).1 j0 j (g.fInv (k, w')).2 h1 h2).2.symm
      exact (((hAtB.2.2.2.1 j0 j).differentiableAt ((hAtB.2.1 j0 j).1.mem_nhds hov)).comp w hj0_diff).congr_of_eventuallyEq hEq
    have hMem_j := hDiff_j.continuousAt.preimage_mem_nhds ((hfTgt j).1.mem_nhds hjV)
    have hMem_g := (hgTgt k).1.mem_nhds hwg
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
      h4c1_atlas_same_trans_transport hAtB (h4c1_atlas_same_symm_transport hAtB ⟨hj0.1, rfl⟩) ⟨hjIn, rfl⟩
    have hSameD : AtlasSame D.O D.phi (fg.f (i, y)) (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) := by
      have hfeq : fg.f (i, y) = g.f (j0, atlasCoord B.phi (f.f (i, y)) j0) := by
        dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
      rw [hfeq]; exact hMap_g.1 _ _ hj0.2 hjV hSameB
    refine ⟨hSameD, fun k hkIn => ?_⟩
    have hkIn_j : AtlasInChart D.O (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k := by
      have hSsym := h4c1_atlas_same_symm_transport hAtD hSameD
      exact (hAtD.2.2.2.2.2.2.1 _ _ k _ hSsym.1 (by rw [hSsym.2]; exact hkIn)).1
    have hCoord_k : atlasCoord D.phi (fg.f (i, y)) k =
        atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k := by
      have hc := (hAtD.2.2.2.2.2.2.1 _ _ k _ hSameD.1 (by rw [hSameD.2]; exact hkIn_j)).2
      rw [hSameD.2] at hc; exact hc.symm
    have hfeq : fg.f (i, y) = g.f (j0, atlasCoord B.phi (f.f (i, y)) j0) := by
      dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
    have hkIn0 : AtlasInChart D.O (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k := by
      rwa [← hfeq]
    have hCoc_f := hfCocycle i i j0 j y y hyf hyf
      ⟨by rw [(hAtA.2.2.1 i).1]; exact (hfSrc i).2 hyf, (hAtA.2.2.1 i).2 _ ((hfSrc i).2 hyf)⟩
      hj0.1 hjIn
    have hCoc_g := hgCocycle j0 j k k _ _ hj0.2 hjV hSameB hkIn0 hkIn_j
    have hU_i : A.c i i y = 1 := hA.1.2.1.1.2.1 i y ((hfSrc i).2 hyf)
    have hA_i : A.a i i y = 0 := hA.2.2.2.1.2.1 i y ((hfSrc i).2 hyf)
    have hU_k : D.c k k (atlasCoord D.phi (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k) = 1 :=
      hD.1.2.1.1.2.1 k _ ((hAtD.2.1 k _).2 (hAtD.2.2.2.2.1 _ _ hkIn0))
    have hA_k : D.a k k (atlasCoord D.phi (g.f (j0, atlasCoord B.phi (f.f (i, y)) j0)) k) = 0 :=
      hD.2.2.2.1.2.1 k _ ((hAtD.2.1 k _).2 (hAtD.2.2.2.2.1 _ _ hkIn0))
    dsimp only at hCoc_f hCoc_g
    rw [hU_i, mul_one, hA_i, mul_zero, zero_add] at hCoc_f
    rw [hU_k, one_mul, inv_one, one_mul, hA_k, add_zero] at hCoc_g
    have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, y)) j) ≠ 0 :=
      (hgContact j _ k hjV hkIn_j).1
    have hBc_ne : B.c j0 j (atlasCoord B.phi (f.f (i, y)) j0) ≠ 0 := by
      intro h0
      have h1 := hConB.1.2.2 j0 j j0 _ hSameB.1 (hAtB.2.2.2.2.1 _ _ hSameB.1)
      rw [h0, mul_zero, hConB.1.2.1 j0 _ ((hgSrc j0).2 hj0.2)] at h1; exact one_ne_zero h1.symm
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
    have hSameB := h4c1_atlas_same_trans_transport hAtB
      (h4c1_atlas_same_symm_transport hAtB (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame B.O B.phi (g.fInv (k, w)) (hEx.choose, atlasCoord B.phi (g.fInv (k, w)) hEx.choose)))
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
         ⟨by rw [(hAtB.2.2.1 j).1]; exact (hgSrc j).2 hjV,
          (hAtB.2.2.1 j).2 _ ((hgSrc j).2 hjV)⟩,
         hjV, h4c1_atlas_same_trans_transport hAtD (h4c1_atlas_same_symm_transport hAtD hSameD) hSr⟩⟩
    · rintro ⟨q, ⟨p0, hSp, hp0f, hSq1⟩, ⟨q0, hSq2, hq0g, hSr⟩⟩
      have hSfq : AtlasSame B.O B.phi (f.f p0) q0 := h4c1_atlas_same_trans_transport hAtB hSq1 hSq2
      have hV : p0.2 ∈ fg.Vsrc p0.1 := ⟨hp0f, q0.1, hSfq.1, by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0g⟩
      have hSameD := (hfg_indep p0.1 p0.2 q0.1 hp0f hSfq.1 (by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0g)).1
      refine ⟨p0, hSp, hV, h4c1_atlas_same_trans_transport hAtD hSameD ?_⟩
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
         ⟨by rw [(hAtB.2.2.1 j).1]; exact (hfTgt j).2 hjV,
          (hAtB.2.2.1 j).2 _ ((hfTgt j).2 hjV)⟩,
         hjV, h4c1_atlas_same_trans_transport hAtA (h4c1_atlas_same_symm_transport hAtA hSameA) hSp⟩⟩
    · rintro ⟨q, ⟨r0, hSr, hr0g, hSq1⟩, ⟨q0, hSq2, hq0f, hSp⟩⟩
      have hSgq : AtlasSame B.O B.phi (g.fInv r0) q0 := h4c1_atlas_same_trans_transport hAtB hSq1 hSq2
      have hV : r0.2 ∈ fg.Vtgt r0.1 := ⟨hr0g, q0.1, hSgq.1, by dsimp only [atlasCoord]; rw [hSgq.2]; exact hq0f⟩
      have hSameA := hfgInv_indep r0.1 r0.2 q0.1 hr0g hSgq.1 (by dsimp only [atlasCoord]; rw [hSgq.2]; exact hq0f)
      refine ⟨r0, hSr, hV, h4c1_atlas_same_trans_transport hAtA hSameA ?_⟩
      dsimp only [atlasCoord]; rw [hSgq.2]; exact hSp
  -- Sky coverage at 0 for Vsrc & Vtgt
  have hMap_fg : IsAtlasMapOn A.O A.phi D.O D.phi fg.Vsrc fg.f := by
    refine ⟨fun p1 p2 ⟨hp1f, j1, hj1In, hj1V⟩ ⟨hp2f, j2, hj2In, hj2V⟩ hS => ?_,
      fun p ⟨hpf, j, hjIn, hjV⟩ => ?_⟩
    · have hD1 := (hfg_indep p1.1 p1.2 j1 hp1f hj1In hj1V).1
      have hD2 := (hfg_indep p2.1 p2.2 j2 hp2f hj2In hj2V).1
      have hSf := hMap_f.1 p1 p2 hp1f hp2f hS
      have hSB := h4c1_atlas_same_trans_transport hAtB
        (h4c1_atlas_same_symm_transport hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (f.f p1) (j1, atlasCoord B.phi (f.f p1) j1)))
        (h4c1_atlas_same_trans_transport hAtB hSf (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (f.f p2) (j2, atlasCoord B.phi (f.f p2) j2)))
      exact h4c1_atlas_same_trans_transport hAtD hD1
        (h4c1_atlas_same_trans_transport hAtD (hMap_g.1 _ _ hj1V hj2V hSB) (h4c1_atlas_same_symm_transport hAtD hD2))
    · obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 p hpf
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_transport hAtB hj0_at hjIn).1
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
      have hMem_jV := hDiff_j.continuousAt.preimage_mem_nhds ((hgSrc j).1.mem_nhds hjV)
      have hMem_f := (hfSrc p.1).1.mem_nhds hpf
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
      have hSB := h4c1_atlas_same_trans_transport hAtB
        (h4c1_atlas_same_symm_transport hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (g.fInv r1) (j1, atlasCoord B.phi (g.fInv r1) j1)))
        (h4c1_atlas_same_trans_transport hAtB hSg (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (g.fInv r2) (j2, atlasCoord B.phi (g.fInv r2) j2)))
      exact h4c1_atlas_same_trans_transport hAtA hA1
        (h4c1_atlas_same_trans_transport hAtA (hMap_fInv.1 _ _ hj1V hj2V hSB) (h4c1_atlas_same_symm_transport hAtA hA2))
    · obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_gInv.2 r hrg
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_transport hAtB hj0_at hjIn).1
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
      have hMem_jV := hDiff_j.continuousAt.preimage_mem_nhds ((hfTgt j).1.mem_nhds hjV)
      have hMem_g := (hgTgt r.1).1.mem_nhds hrg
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
      have hov := (h4c1_atlas_in_overlap_transport hAtB hj0_at hjIn).1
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
      have hovk := (h4c1_atlas_in_overlap_transport hAtD hk0_at hkIn_j).1
      have hk_ev_g : ∀ᶠ z' in 𝓝 (atlasCoord B.phi (f.f (i, y)) j),
          z' ∈ g.Vsrc j ∧ AtlasInChart D.O (g.f (j, z')) k := by
        filter_upwards [(hgSrc j).1.mem_nhds hjV, hk0_in,
          hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' hzV h1 h2
        exact ⟨hzV, (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).1⟩
      have hMem_f := (hfSrc i).1.mem_nhds hyf
      have hEv_f : ∀ᶠ y' in 𝓝 y, y' ∈ f.Vsrc i ∧ AtlasInChart B.O (f.f (i, y')) j :=
        Filter.inter_mem hMem_f hIn_j_ev
      have hDiff_fu : DifferentiableAt ℂ (f.unit i j) y :=
        (hfUS i j).1.differentiableAt hEv_f
      have hDiff_fs : DifferentiableAt ℂ (f.shift i j) y :=
        (hfUS i j).2.differentiableAt hEv_f
      have hDiff_gu : DifferentiableAt ℂ (g.unit j k) (atlasCoord B.phi (f.f (i, y)) j) :=
        (hgUS j k).1.differentiableAt hk_ev_g
      have hDiff_gs : DifferentiableAt ℂ (g.shift j k) (atlasCoord B.phi (f.f (i, y)) j) :=
        (hgUS j k).2.differentiableAt hk_ev_g
      have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, y)) j) ≠ 0 :=
        (hgContact j _ k hjV hkIn_j).1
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
  have hCore : h4c2c_affineAtlasCore_transport A D fg := by
    refine ⟨fun i => ⟨hVsrc_open i, fun _ hy => (hfSrc i).2 hy.1⟩,
      fun k => ⟨hVtgt_open k, fun _ hy => (hgTgt k).2 hy.1⟩, hMap_fg, hMap_fgInv,
      fun p r h => let ⟨q, hpq, hqr⟩ := (hMapsTo_fg p r).mp h;
        (hMapsTo_fgInv r p).mpr ⟨q, hgForward q r hqr, hfForward p q hpq⟩,
      fun p r h => let ⟨q, hrq, hqp⟩ := (hMapsTo_fgInv r p).mp h;
        (hMapsTo_fg p r).mpr ⟨q, hfBackward p q hqp, hgBackward q r hrq⟩,
      hUS_diff, ?_, ?_⟩
    · intro i y k ⟨hyf, j, hjIn, hjV⟩ hkIn
      have hind := (hfg_indep i y j hyf hjIn hjV).2 k hkIn
      have hfu := hfContact i y j hyf hjIn
      have hgu := hgContact j (atlasCoord B.phi (f.f (i, y)) j) k hjV hind.1
      refine ⟨by rw [hind.2.2.1]; exact mul_ne_zero hgu.1 hfu.1, fun w => ?_⟩
      obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 (i, y) hyf
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap_transport hAtB hj0_at hjIn).1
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
      have hovk := (h4c1_atlas_in_overlap_transport hAtD hk0_at hind.1).1
      have hDiff_k : DifferentiableAt ℂ (fun z' => atlasCoord D.phi (g.f (j, z')) k)
          (atlasCoord B.phi (f.f (i, y)) j) := by
        have hEq : (fun z' => atlasCoord D.phi (g.f (j, z')) k) =ᶠ[𝓝 (atlasCoord B.phi (f.f (i, y)) j)]
            (fun z' => D.phi k0 k (atlasCoord D.phi (g.f (j, z')) k0)) := by
          filter_upwards [hk0_in, hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' h1 h2
          exact (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).2.symm
        exact (((hAtD.2.2.2.1 k0 k).differentiableAt ((hAtD.2.1 k0 k).1.mem_nhds hovk)).comp (atlasCoord B.phi (f.f (i, y)) j) hk0_diff).congr_of_eventuallyEq hEq
      have hk_ev_g : ∀ᶠ z' in 𝓝 (atlasCoord B.phi (f.f (i, y)) j),
          z' ∈ g.Vsrc j ∧ AtlasInChart D.O (g.f (j, z')) k := by
        filter_upwards [(hgSrc j).1.mem_nhds hjV, hk0_in,
          hk0_diff.continuousAt.preimage_mem_nhds ((hAtD.2.1 k0 k).1.mem_nhds hovk)] with z' hzV h1 h2
        exact ⟨hzV, (hAtD.2.2.2.2.2.2.1 (g.f (j, z')).1 k0 k (g.f (j, z')).2 h1 h2).1⟩
      have hEq_coord : (fun y' => atlasCoord D.phi (fg.f (i, y')) k) =ᶠ[𝓝 y]
          (fun y' => atlasCoord D.phi (g.f (j, atlasCoord B.phi (f.f (i, y')) j)) k) := by
        filter_upwards [(hfSrc i).1.mem_nhds hyf, hIn_j_ev, hDiff_j.continuousAt.eventually hk_ev_g]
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
        h4c1_atlas_same_trans_transport hAtB
          (h4c1_atlas_same_symm_transport hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (f.f (i, y)) (j1, atlasCoord B.phi (f.f (i, y)) j1)))
          (h4c1_atlas_same_trans_transport hAtB hSf (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (f.f (i2, y2)) (j2, atlasCoord B.phi (f.f (i2, y2)) j2)))
      have hCoc_f := hfCocycle i i2 j1 j2 y y2 hyf1 hyf2 hS hj1In hj2In
      have hCoc_g := hgCocycle j1 j2 k k2 _ _ hj1V hj2V hSB hind1.1 hind2.1
      have hgu2_ne : g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) ≠ 0 :=
        (hgContact j2 _ k2 hj2V hind2.1).1
      have hDc_ne : D.c k k2 (atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k) ≠ 0 := by
        intro h0
        have hSD := hMap_g.1 _ _ hj1V hj2V hSB
        have hkk2 : atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k ∈ D.O k k2 :=
          (h4c1_atlas_same_trans_transport hAtD
            (h4c1_atlas_same_symm_transport hAtD (⟨hind1.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) (k, atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k)))
            (h4c1_atlas_same_trans_transport hAtD hSD (⟨hind2.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j2, atlasCoord B.phi (f.f (i2, y2)) j2)) (k2, atlasCoord D.phi (g.f (j2, atlasCoord B.phi (f.f (i2, y2)) j2)) k2)))).1
        have h1 := hD.1.2.1.1.2.2 k k2 k _ hkk2 (hAtD.2.2.2.2.1 _ _ hkk2)
        rw [h0, mul_zero, hD.1.2.1.1.2.1 k _ ((hAtD.2.1 k k2).2 hkk2)] at h1; exact one_ne_zero h1.symm
      have hBc_ne : B.c j1 j2 (atlasCoord B.phi (f.f (i, y)) j1) ≠ 0 := by
        intro h0
        have h1 := hConB.1.2.2 j1 j2 j1 _ hSB.1 (hAtB.2.2.2.2.1 _ _ hSB.1)
        rw [h0, mul_zero, hConB.1.2.1 j1 _ ((hgSrc j1).2 hj1V)] at h1; exact one_ne_zero h1.symm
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
      · have hfu2_ne : f.unit i2 j2 y2 ≠ 0 := (hfContact i2 y2 j2 hyf2 hj2In).1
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
          (hgContact j1 _ k hj1V hind1.1).1
        field_simp [hDc_ne, hgu1_ne]; ring
  refine ⟨hCore, hMapsTo_fg, ?_, hfg_indep, hfgInv_indep⟩
  intro x hfx hgx
  obtain ⟨r1, r2, hr⟩ := hfx
  obtain ⟨s1, s2, hs⟩ := hgx
  refine ⟨fun a z1 => s1 (r1 a z1).1 (r1 a z1).2, fun b z2 => s2 (r2 b z2).1 (r2 b z2).2,
    fun ab1 ab2 z => ?_⟩
  have h1 := hr ab1 ab2 z
  have h2 := hs (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
  refine ⟨(hMapsTo_fg _ _).mpr ⟨_, h1.1, h2.1⟩, ?_⟩
  intro i k hi; dsimp only; intro ⟨hyf, j, hjIn, hjV⟩ hkIn hkInQ
  have hind := (hfg_indep i (atlasCoord A.phi (A.Q x ab1 ab2 z) i) j hyf hjIn hjV).2 k hkIn
  have hSB_Q : AtlasSame B.O B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i))
      (B.Q (f.base x) (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) := by
    obtain ⟨p0, hSp, hp0V, hSq⟩ := h1.1
    exact h4c1_atlas_same_trans_transport hAtB (hMap_f.1 _ _ hyf hp0V
      (h4c1_atlas_same_trans_transport hAtA (h4c1_atlas_same_symm_transport hAtA ⟨hi, rfl⟩) hSp)) hSq
  have hjInQ : AtlasInChart B.O (B.Q (f.base x) (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) j := by
    have hSsym := h4c1_atlas_same_symm_transport hAtB hSB_Q
    exact (hAtB.2.2.2.2.2.2.1 _ _ j _ hSsym.1 (by rw [hSsym.2]; exact hjIn)).1
  have hCoord_j : atlasCoord B.phi (B.Q (f.base x) (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) j =
      atlasCoord B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i)) j := by
    have hc := (hAtB.2.2.2.2.2.2.1 _ _ j _ hSB_Q.1 (by rw [hSB_Q.2]; exact hjInQ)).2
    rw [hSB_Q.2] at hc; exact hc
  have htau1 := h1.2 i j hi hyf hjIn hjInQ
  have htau2 := h2.2 j k hjInQ (by rw [hCoord_j]; exact hjV) (by rw [hCoord_j]; exact hind.1) hkInQ
  dsimp only [id] at htau1 htau2 ⊢
  rw [hCoord_j] at htau2
  have hbase : fg.base x = g.base (f.base x) := rfl
  rw [hbase, htau2, htau1, hind.2.2.1, hind.2.2.2]
  have hgu_ne : g.unit j k (atlasCoord B.phi (f.f (i, atlasCoord A.phi (A.Q x ab1 ab2 z) i)) j) ≠ 0 :=
    (hgContact j _ k hjV hind.1).1
  have hfu_ne : f.unit i j (atlasCoord A.phi (A.Q x ab1 ab2 z) i) ≠ 0 :=
    (hfContact i _ j hyf hjIn).1
  field_simp [hgu_ne, hfu_ne]; ring

private theorem h4c2c_restriction_atlasSame_transport {ι α : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple α} {ref : α → ι}
    (hO : ∀ a b, D.O a b ⊆ C.O (ref a) (ref b))
    (hφ : ∀ a b, D.phi a b = C.phi (ref a) (ref b))
    {p q : α × P9Pt} (h : AtlasSame D.O D.phi p q) :
    AtlasSame C.O C.phi (ref p.1, p.2) (ref q.1, q.2) :=
  ⟨hO _ _ h.1, by simpa only [← hφ p.1 q.1] using h.2⟩

private theorem h4c2c_restriction_refl_transport {ι : Type} {C : CalibratedAffineTuple ι}
    (hAt : IsHoloAtlas 5 C.U C.O C.phi) {p : ι × P9Pt} (hp : p.2 ∈ C.U p.1) :
    AtlasSame C.O C.phi p p :=
  ⟨by rwa [(hAt.2.2.1 p.1).1], (hAt.2.2.1 p.1).2 _ hp⟩

/-- The inverse of a restriction comparison represents the same parent atlas
point everywhere it is defined. -/
private theorem h4c2c_refinement_inverse_parent_transport {ι α : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple α} {ref : α → ι}
    {g : CalibratedAffineHom α ι}
    (hAtC : IsHoloAtlas 5 C.U C.O C.phi) (hAtD : IsHoloAtlas 5 D.U D.O D.phi)
    (hg : h4c2c_affineAtlasCore_transport D C g)
    (hO : ∀ a b, D.O a b ⊆ C.O (ref a) (ref b))
    (hφ : ∀ a b, D.phi a b = C.phi (ref a) (ref b))
    (hf : g.f = (fun p => (ref p.1, p.2)))
    {p : ι × P9Pt} (hp : p.2 ∈ g.Vtgt p.1) :
    AtlasSame C.O C.phi (ref (g.fInv p).1, (g.fInv p).2) p := by
  obtain ⟨_, hTgt, _, hInv, _, hBack, _, _, _⟩ := hg
  obtain ⟨a, ha, _⟩ := hInv.2 p hp
  have hU := (hAtD.2.1 _ a).2 ha.self_of_nhds
  have hReflP : AtlasSame C.O C.phi p p := h4c2c_restriction_refl_transport hAtC ((hTgt p.1).2 hp)
  have hReflQ : AtlasSame D.O D.phi (g.fInv p) (g.fInv p) := h4c2c_restriction_refl_transport hAtD hU
  have hGraph : AtlasMapsTo C.O C.phi D.O D.phi g.Vtgt g.fInv p (g.fInv p) :=
    ⟨p, hReflP, hp, hReflQ⟩
  obtain ⟨q0, hS, _, hImg⟩ := hBack _ _ hGraph
  rw [hf] at hImg
  exact h4c2_atlasSame_trans_transport hAtC (h4c2c_restriction_atlasSame_transport hO hφ hS) hImg

/-- Inverse coordinates and the full contact phase map of the exact composite
are restrictions of the original comparison. This holds on its entire target
phase domain for every chart pair. -/
private theorem h4c2c_refined_phase_agrees_transport {Lam : ℂ} {ι κ α β : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ} {U1 : α → Set P9Pt} {U2 : β → Set P9Pt}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom α ι} {l : CalibratedAffineHom κ β}
    (h1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O1))
    (h2 : IsCalibratedAffineObject Lam (opToCalibratedAffine O2))
    (h1' : IsCalibratedAffineObject Lam (opToCalibratedAffine O1'))
    (h2' : IsCalibratedAffineObject Lam (opToCalibratedAffine O2'))
    (hh : h4c2c_affineAtlasCore_transport (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hg : h4c2c_affineAtlasCore_transport (opToCalibratedAffine O1') (opToCalibratedAffine O1) g)
    (hl : h4c2c_affineAtlasCore_transport (opToCalibratedAffine O2) (opToCalibratedAffine O2') l)
    (hTgtStable : ∀ i j x y, x ∈ h.Vtgt i → AtlasSame O2.OY O2.phiY (i, x) (j, y) → y ∈ h.Vtgt j)
    (h1U : O1'.UY = U1) (h2U : O2'.UY = U2)
    (h1O : ∀ a b, O1'.OY a b ⊆ O1.OY (ref1 a) (ref1 b))
    (h1φ : ∀ a b, O1'.phiY a b = O1.phiY (ref1 a) (ref1 b))
    (h1P : ∀ a, O1'.UOp a = {q ∈ O1.UOp (ref1 a) | f1PhaseToContact q ∈ U1 a})
    (h2P : ∀ b, O2'.UOp b = {q ∈ O2.UOp (ref2 b) | f1PhaseToContact q ∈ U2 b})
    (hU1 : ∀ a, U1 a ⊆ h.Vsrc (ref1 a))
    (hgDomain : g.Vsrc = U1) (hgF : g.f = (fun p => (ref1 p.1, p.2)))
    (hgUnit : ∀ a i y, g.unit a i y = O1.cY (ref1 a) i y)
    (hlDomain : l.Vtgt = U2) (hlInv : l.fInv = (fun p => (ref2 p.1, p.2)))
    (hlSrc : ∀ j, l.Vsrc j = {y ∈ O2.UY j | ∃ b : β, y ∈ O2.OY j (ref2 b) ∧ O2.phiY j (ref2 b) y ∈ U2 b})
    (hlUnit : ∀ j b y, l.unit j b y = O2.cY j (ref2 b) y) :
    let H := h4CompAffHom (opToCalibratedAffine O2)
      (h4CompAffHom (opToCalibratedAffine O1) g h) l
    ∀ a b, ∀ q ∈ opCompDtgt O1' O2' H a b,
      q ∈ h4c2c_cellPhase O1 O2 h (ref1 a) (ref2 b) (U1 a) (U2 b) ∧
      q ∈ opCompDgood_transport O1' O2' H a b ∧
      opCompPhaseMap O1' H a b q = opCompPhaseMap O1 h (ref1 a) (ref2 b) q := by
  intro H a b q hq
  let G := h4CompAffHom (opToCalibratedAffine O1) g h
  let y := f1PhaseToContact q
  let x := atlasCoord O1'.phiY (H.fInv (b, y)) a
  let j := ref2 b
  let i := ref1 a
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := h1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := h2.1.1
  have hAt1' : IsHoloAtlas 5 O1'.UY O1'.OY O1'.phiY := h1'.1.1
  have hCoreG := h4c2c_comp_affine_atlas_transport h1' h1 h2 hg hh
  have hCoreH := h4c2c_comp_affine_atlas_transport h1' h2 h2' hCoreG.1 hl
  have hVt : y ∈ H.Vtgt b := hq.2.1
  change y ∈ l.Vtgt b ∧ ∃ j0, AtlasInChart O2.OY (l.fInv (b, y)) j0 ∧
    atlasCoord O2.phiY (l.fInv (b, y)) j0 ∈ G.Vtgt j0 at hVt
  obtain ⟨hV, j0, hj0, hj0G⟩ := hVt
  have hV' : y ∈ U2 b := hlDomain ▸ hV
  have hParentInv : l.fInv (b, y) = (j, y) := congrFun hlInv (b, y)
  have hJ0 : AtlasSame O2.OY O2.phiY (j, y) (j0, atlasCoord O2.phiY (j, y) j0) :=
    ⟨hParentInv ▸ hj0, rfl⟩
  let y0 := atlasCoord O2.phiY (j, y) j0
  have hy0G : y0 ∈ G.Vtgt j0 := by
    rwa [hParentInv] at hj0G
  have hInvH : AtlasSame O1'.OY O1'.phiY (H.fInv (b, y))
      (G.fInv (j0, atlasCoord O2.phiY (l.fInv (b, y)) j0)) :=
    hCoreH.2.2.2.2 b y j0 hV hj0 hj0G
  have hInvH' : AtlasSame O1'.OY O1'.phiY (H.fInv (b, y)) (G.fInv (j0, y0)) := by
    rw [hParentInv] at hInvH
    exact hInvH
  obtain ⟨hy0, i0, hi0, hx0⟩ := hy0G
  let x0 := atlasCoord O1.phiY (h.fInv (j0, y0)) i0
  have hInvG : AtlasSame O1'.OY O1'.phiY (G.fInv (j0, y0)) (g.fInv (i0, x0)) :=
    hCoreG.2.2.2.2 j0 y0 i0 hy0 hi0 hx0
  have hRefSame := h4c2c_refinement_inverse_parent_transport hAt1 hAt1' hg h1O h1φ hgF
    (p := (i0, x0)) hx0
  have hParentSame {p q : α × P9Pt} (hpq : AtlasSame O1'.OY O1'.phiY p q) :
      AtlasSame O1.OY O1.phiY (ref1 p.1, p.2) (ref1 q.1, q.2) :=
    h4c2c_restriction_atlasSame_transport (C := opToCalibratedAffine O1) (D := opToCalibratedAffine O1')
      (ref := ref1) h1O h1φ hpq
  have hAtOldH : AtlasSame O1.OY O1.phiY (ref1 (H.fInv (b, y)).1, (H.fInv (b, y)).2) (i0, x0) :=
    h4c2_atlasSame_trans_transport hAt1 (hParentSame
      (h4c2_atlasSame_trans_transport hAt1' hInvH' hInvG)) hRefSame
  have hOldTgt : y ∈ h.Vtgt j := hTgtStable _ _ _ _ hy0 (h4c2_atlasSame_symm_transport hAt2 hJ0)
  have hSatInv := hh.2.2.2.1.1 _ _ hOldTgt hy0 hJ0
  have hInvOld : AtlasSame O1.OY O1.phiY (h.fInv (j, y)) (i, x) :=
    h4c2_atlasSame_trans_transport hAt1 hSatInv (h4c2_atlasSame_trans_transport hAt1 (show
      AtlasSame O1.OY O1.phiY (h.fInv (j0, y0)) (i0, x0) from ⟨hi0, rfl⟩)
      (h4c2_atlasSame_trans_transport hAt1 (h4c2_atlasSame_symm_transport hAt1 hAtOldH)
        (hParentSame (q := (a, x)) ⟨hq.2.2.1, rfl⟩)))
  have hInvCoord : atlasCoord O1.phiY (h.fInv (j, y)) i = x := hInvOld.2
  have hx : x ∈ U1 a := by
    rw [← h1U]
    exact (hAt1'.2.1 a _).2 (hAt1'.2.2.2.2.1 _ a hq.2.2.1)
  have hxV : x ∈ h.Vsrc i := hU1 a hx
  have hyU : y ∈ O2.UY j := (hh.2.1 j).2 hOldTgt
  have hxU : x ∈ O1.UY i := (hh.1 i).2 hxV
  have hSg : x ∈ g.Vsrc a := hgDomain.symm ▸ hx
  have hGI : AtlasInChart O1.OY (g.f (a, x)) i := by
    rw [hgF]
    exact (h4c2c_restriction_refl_transport (C := opToCalibratedAffine O1) hAt1 (p := (i, x)) hxU).1
  have hGIx : atlasCoord O1.phiY (g.f (a, x)) i = x := by rw [hgF]; exact (hAt1.2.2.1 i).2 _ hxU
  have hVx : atlasCoord O1.phiY (g.f (a, x)) i ∈ h.Vsrc i := hGIx.symm ▸ hxV
  have hGV : x ∈ G.Vsrc a := ⟨hSg, i, hGI, hVx⟩
  have hR1 : AtlasSame O1.OY O1.phiY (i, x) (i, x) :=
    h4c2c_restriction_refl_transport (C := opToCalibratedAffine O1) hAt1 hxU
  have hR2 : AtlasSame O2.OY O2.phiY (j, y) (j, y) :=
    h4c2c_restriction_refl_transport (C := opToCalibratedAffine O2) hAt2 hyU
  have hOldInvMap : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y) (i, x) :=
    ⟨(j, y), hR2, hOldTgt, hInvOld⟩
  have hOldMap := hh.2.2.2.2.2.1 _ _ hOldInvMap
  have hA := h4c2_atlasMapsTo_coord_transport hAt1 hAt2 hh.2.2.1 hR1.1
    (show atlasCoord O1.phiY (i, x) i ∈ h.Vsrc i from by rw [show atlasCoord O1.phiY (i, x) i = x from (hAt1.2.2.1 i).2 _ hxU]; exact hxV)
    hR2.1 hOldMap
  rw [show atlasCoord O1.phiY (i, x) i = x from (hAt1.2.2.1 i).2 _ hxU,
    show atlasCoord O2.phiY (j, y) j = y from (hAt2.2.2.1 j).2 _ hyU] at hA
  have hAff1 := hCoreG.2.2.2.1 a x i hSg hGI hVx
  have hSameG' : AtlasSame O2.OY O2.phiY (G.f (a, x)) (h.f (i, atlasCoord O1.phiY (g.f (a, x)) i)) :=
    hAff1.1
  have hSameG : AtlasSame O2.OY O2.phiY (G.f (a, x)) (h.f (i, x)) := by
    rwa [hGIx] at hSameG'
  obtain ⟨hGJ, hGCoord⟩ := h4c2_atlasInChart_of_same_transport hAt2 (h4c2_atlasSame_symm_transport hAt2 hSameG) hA.1
  have hGY : atlasCoord O2.phiY (G.f (a, x)) j = y := hGCoord.trans hA.2
  have hyL : y ∈ l.Vsrc j := by
    rw [hlSrc]
    exact ⟨hyU, b, hR2.1, hR2.2.symm ▸ hV'⟩
  have hyG : atlasCoord O2.phiY (G.f (a, x)) j ∈ l.Vsrc j := hGY.symm ▸ hyL
  have hxH : x ∈ H.Vsrc a := ⟨hGV, j, hGJ, hyG⟩
  have hOut : AtlasInChart O2'.OY (H.f (a, x)) b := by
    have hY' : y ∈ O2'.UY b := h2U.symm ▸ hV'
    have hX' : x ∈ O1'.UY a := h1U.symm ▸ hx
    have hRefY : AtlasSame O2'.OY O2'.phiY (b, y) (b, y) :=
      h4c2c_restriction_refl_transport (C := opToCalibratedAffine O2') h2'.1.1 hY'
    have hRefX : AtlasSame O1'.OY O1'.phiY (a, x) (a, x) :=
      h4c2c_restriction_refl_transport (C := opToCalibratedAffine O1') hAt1' hX'
    have hIm : AtlasMapsTo O2'.OY O2'.phiY O1'.OY O1'.phiY H.Vtgt H.fInv (b, y) (a, x) :=
      ⟨(b, y), hRefY, hq.2.1, ⟨hq.2.2.1, rfl⟩⟩
    have hForward := hCoreH.1.2.2.2.2.2.1 _ _ hIm
    have hXDiag : atlasCoord O1'.phiY (a, x) a = x := (hAt1'.2.2.1 a).2 x hX'
    have hF := h4c2_atlasMapsTo_coord_transport hAt1' h2'.1.1 hCoreH.1.2.2.1 hRefX.1
      (show atlasCoord O1'.phiY (a, x) a ∈ H.Vsrc a from hXDiag.symm ▸ hxH) hRefY.1 hForward
    rw [hXDiag] at hF
    exact hF.1
  have hMul1 : G.unit a j x =
      h.unit i j (atlasCoord O1.phiY (g.f (a, x)) i) * g.unit a i x :=
    (hAff1.2 j hGJ).2.2.1
  have hMul2 : H.unit a b x =
      l.unit j b (atlasCoord O2.phiY (G.f (a, x)) j) * G.unit a j x :=
    ((hCoreH.2.2.2.1 a x j hGV hGJ hyG).2 b hOut).2.2.1
  have hC1 : O1.cY i i x = 1 := h1.1.2.1.1.2.1 i x hxU
  have hC2 : O2.cY j j y = 1 := h2.1.2.1.1.2.1 j y hyU
  have hMulG : G.unit a j x = h.unit i j x := by
    rwa [hGIx, hgUnit, hC1, mul_one] at hMul1
  have hMul : H.unit a b x = h.unit i j x := by
    rwa [hGY, hlUnit, hC2, one_mul, hMulG] at hMul2
  have hPhase : opCompPhaseMap O1' H a b q = opCompPhaseMap O1 h i j q := by
    change f1ContactToPhase x (H.unit a b x * q.2 0) =
      f1ContactToPhase (atlasCoord O1.phiY (h.fInv (j, y)) i)
        (h.unit i j (atlasCoord O1.phiY (h.fInv (j, y)) i) * q.2 0)
    rw [hInvCoord, hMul]
  have hP2 := hq.1
  have hP1 := hq.2.2.2
  rw [h2P] at hP2
  rw [h1P] at hP1
  refine ⟨⟨⟨hP2.1, hOldTgt, hInvOld.1, ?_⟩, hP2.2, ?_⟩, ⟨hq, hxH⟩, hPhase⟩
  · rw [← hPhase]
    exact hP1.1
  · change atlasCoord O1.phiY (h.fInv (j, y)) i ∈ U1 a
    rwa [hInvCoord]

private def h4c2c_same_affine_chart_laws_transport {ι κ : Type}
    (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (h h' : CalibratedAffineHom ι κ) : Prop :=
  ∀ i i' j x x', x ∈ h.Vsrc i → x' ∈ h'.Vsrc i' →
    AtlasSame C.O C.phi (i, x) (i', x') →
    AtlasInChart D.O (h.f (i, x)) j → AtlasInChart D.O (h'.f (i', x')) j →
    h'.unit i' j x' * C.c i i' x = h.unit i j x ∧
    (h'.unit i' j x')⁻¹ * C.a i i' x + h'.shift i' j x' = h.shift i j x

private theorem h4c2c_same_graph_affine_precompose_transport
    {Lam : ℂ} {α ι κ : Type}
    {B : CalibratedAffineTuple α} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {g : CalibratedAffineHom α ι} {p q : CalibratedAffineHom ι κ}
    (hB : IsCalibratedAffineObject Lam B) (hC : IsCalibratedAffineObject Lam C)
    (hD : IsCalibratedAffineObject Lam D)
    (hg : h4c2c_affineAtlasCore_transport B C g)
    (hp : h4c2c_affineAtlasCore_transport C D p) (hq : h4c2c_affineAtlasCore_transport C D q)
    (hAff : h4c2c_same_affine_chart_laws_transport C D p q) :
    h4c2c_same_affine_chart_laws_transport B D (h4CompAffHom C g p) (h4CompAffHom C g q) := by
  let P := h4CompAffHom C g p
  let Q := h4CompAffHom C g q
  have hP := h4c2c_comp_affine_atlas_transport hB hC hD hg hp
  have hQ := h4c2c_comp_affine_atlas_transport hB hC hD hg hq
  intro a b j x y hx hy hxy hPj hQj
  obtain ⟨hxG, i, hi, hxP⟩ := hx
  obtain ⟨hyG, k, hk, hyQ⟩ := hy
  let u := atlasCoord C.phi (g.f (a, x)) i
  let v := atlasCoord C.phi (g.f (b, y)) k
  have hGS := hg.2.2.1.1 _ _ hxG hyG hxy
  have hUV : AtlasSame C.O C.phi (i, u) (k, v) := h4c2_atlasSame_trans_transport hC.1.1
    (h4c2_atlasSame_symm_transport hC.1.1 (show AtlasSame C.O C.phi (g.f (a, x)) (i, u) from ⟨hi, rfl⟩))
    (h4c2_atlasSame_trans_transport hC.1.1 hGS
      (show AtlasSame C.O C.phi (g.f (b, y)) (k, v) from ⟨hk, rfl⟩))
  obtain ⟨_, hPL⟩ := hP.2.2.2.1 a x i hxG hi hxP
  obtain ⟨_, hQL⟩ := hQ.2.2.2.1 b y k hyG hk hyQ
  obtain ⟨hpj, _, hPU, hPA⟩ := hPL j hPj
  obtain ⟨hqj, _, hQU, hQA⟩ := hQL j hQj
  have hPU' : P.unit a j x = p.unit i j u * g.unit a i x := hPU
  have hQU' : Q.unit b j y = q.unit k j v * g.unit b k y := hQU
  have hPA' : P.shift a j x = (p.unit i j u)⁻¹ * g.shift a i x + p.shift i j u := hPA
  have hQA' : Q.shift b j y = (q.unit k j v)⁻¹ * g.shift b k y + q.shift k j v := hQA
  have hA := hAff i k j u v hxP hyQ hUV hpj hqj
  have hG := hg.2.2.2.2.2.2.2.2 a b i k x y hxG hyG hxy hi hk
  have hgu := (hg.2.2.2.2.2.2.2.1 b y k hyG hk).1
  have hqu := (hq.2.2.2.2.2.2.2.1 k v j hyQ hqj).1
  refine ⟨?_, ?_⟩
  · rw [hQU', hPU', mul_assoc, hG.1, ← mul_assoc, hA.1]
  · rw [hQU', hQA', hPA', ← hA.2, ← hA.1]
    have hBshift : g.shift b k y =
        (C.c i k u)⁻¹ * g.shift a i x + C.a i k u - (g.unit b k y)⁻¹ * B.a a b x := by
      linear_combination hG.2
    rw [hBshift]
    have hc : C.c i k u ≠ 0 := by
      have hInv := hC.1.2.1.1.2.2 i k i u hUV.1 (hC.1.1.2.2.2.2.1 i k hUV.1)
      rw [hC.1.2.1.1.2.1 i u ((hC.1.1.2.1 i k).2 hUV.1)] at hInv
      intro hc
      rw [hc, mul_zero] at hInv
      exact one_ne_zero hInv.symm
    field_simp [hgu, hqu, hc]
    ring

private theorem h4c2c_same_graph_affine_postcompose_transport
    {Lam : ℂ} {ι κ β : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ} {E : CalibratedAffineTuple β}
    {p q : CalibratedAffineHom ι κ} {l : CalibratedAffineHom κ β}
    (hC : IsCalibratedAffineObject Lam C) (hD : IsCalibratedAffineObject Lam D)
    (hE : IsCalibratedAffineObject Lam E)
    (hp : h4c2c_affineAtlasCore_transport C D p) (hq : h4c2c_affineAtlasCore_transport C D q)
    (hl : h4c2c_affineAtlasCore_transport D E l)
    (hGraph : ∀ x y, AtlasMapsTo C.O C.phi D.O D.phi p.Vsrc p.f x y ↔
      AtlasMapsTo C.O C.phi D.O D.phi q.Vsrc q.f x y)
    (hAff : h4c2c_same_affine_chart_laws_transport C D p q) :
    h4c2c_same_affine_chart_laws_transport C E (h4CompAffHom D p l) (h4CompAffHom D q l) := by
  let P := h4CompAffHom D p l
  let Q := h4CompAffHom D q l
  have hP := h4c2c_comp_affine_atlas_transport hC hD hE hp hl
  have hQ := h4c2c_comp_affine_atlas_transport hC hD hE hq hl
  have hAt := hC.1.1
  intro i i' a x y hx hy hxy hPa hQa
  obtain ⟨hxP, j, hj, hjL⟩ := hx
  have hyQ := hy.1
  let u := atlasCoord D.phi (p.f (i, x)) j
  have hxU := (hp.1 i).2 hxP
  have hSameX : AtlasSame C.O C.phi (i, x) (i, x) :=
    ⟨by rw [(hAt.2.2.1 i).1]; exact hxU, (hAt.2.2.1 i).2 _ hxU⟩
  have hIm : AtlasMapsTo C.O C.phi D.O D.phi p.Vsrc p.f (i, x) (j, u) :=
    ⟨(i, x), hSameX, hxP, ⟨hj, rfl⟩⟩
  obtain ⟨z, hz, hzQ, hzIm⟩ := (hGraph (i, x) (j, u)).1 hIm
  have hImQ : AtlasSame D.O D.phi (q.f (i', y)) (j, u) :=
    h4c2_atlasSame_trans_transport hD.1.1 (hq.2.2.1.1 _ _ hyQ hzQ
      (h4c2_atlasSame_trans_transport hAt (h4c2_atlasSame_symm_transport hAt hxy) hz)) hzIm
  have hCoord : atlasCoord D.phi (q.f (i', y)) j = u := hImQ.2
  have hjL' : atlasCoord D.phi (q.f (i', y)) j ∈ l.Vsrc j := hCoord.symm ▸ hjL
  obtain ⟨_, _, hPU, hPA⟩ := (hP.2.2.2.1 i x j hxP hj hjL).2 a hPa
  obtain ⟨hOut, _, hQU, hQA⟩ := (hQ.2.2.2.1 i' y j hyQ hImQ.1 hjL').2 a hQa
  rw [hCoord] at hQU hQA hOut
  have hPU' : P.unit i a x = l.unit j a u * p.unit i j x := hPU
  have hQU' : Q.unit i' a y = l.unit j a u * q.unit i' j y := hQU
  have hPA' : P.shift i a x = (l.unit j a u)⁻¹ * p.shift i j x + l.shift j a u := hPA
  have hQA' : Q.shift i' a y = (l.unit j a u)⁻¹ * q.shift i' j y + l.shift j a u := hQA
  obtain ⟨hU, hA⟩ := hAff i i' j x y hxP hyQ hxy hj hImQ.1
  refine ⟨?_, ?_⟩
  · rw [hQU', hPU', mul_assoc, hU]
  · rw [hQU', hQA', hPA', ← hA]
    have hL := (hl.2.2.2.2.2.2.2.1 j u a hjL hOut).1
    have hQ := (hq.2.2.2.2.2.2.2.1 i' y j hyQ hImQ.1).1
    field_simp [hL, hQ]
    ring

/-- Substituting a globally identical affine atlas graph with compatible
chartwise multipliers and shifts preserves its germ between the same
source and target refinements. -/
private theorem h4c2c_refinement_germ_of_same_graph_transport
    {Lam : ℂ} {α ι κ β : Type}
    {B : CalibratedAffineTuple α} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {E : CalibratedAffineTuple β} {g : CalibratedAffineHom α ι} {l : CalibratedAffineHom κ β}
    {p q : CalibratedAffineHom ι κ}
    (hB : IsCalibratedAffineObject Lam B) (hC : IsCalibratedAffineObject Lam C)
    (hD : IsCalibratedAffineObject Lam D) (hE : IsCalibratedAffineObject Lam E)
    (hg : h4c2c_affineAtlasCore_transport B C g) (hl : h4c2c_affineAtlasCore_transport D E l)
    (hp : h4c2c_affineAtlasCore_transport C D p) (hq : h4c2c_affineAtlasCore_transport C D q)
    (hBase : p.base = q.base)
    (hGraph : ∀ x y, AtlasMapsTo C.O C.phi D.O D.phi p.Vsrc p.f x y ↔
      AtlasMapsTo C.O C.phi D.O D.phi q.Vsrc q.f x y)
    (hLaw : ∀ i i' j x x', x ∈ p.Vsrc i → x' ∈ q.Vsrc i' →
      AtlasSame C.O C.phi (i, x) (i', x') →
      AtlasInChart D.O (p.f (i, x)) j → AtlasInChart D.O (q.f (i', x')) j →
      q.unit i' j x' * C.c i i' x = p.unit i j x ∧
      (q.unit i' j x')⁻¹ * C.a i i' x + q.shift i' j x' = p.shift i j x) :
    let P := h4CompAffHom D (h4CompAffHom C g p) l
    let Q := h4CompAffHom D (h4CompAffHom C g q) l
    IsAtlasNbhd B.U B.O B.phi P.Vsrc {x | ∃ a b z, x = B.Q 0 a b z} →
    (∀ a b z i, AtlasInChart B.O (B.Q 0 a b z) i →
      atlasCoord B.phi (B.Q 0 a b z) i ∈ P.Vsrc i) →
    CalibratedAffineComparisonGermEq B E P Q := by
  intro P Q hNb hKeep
  let GP := h4CompAffHom C g p
  let GQ := h4CompAffHom C g q
  have hGP := h4c2c_comp_affine_atlas_transport hB hC hD hg hp
  have hGQ := h4c2c_comp_affine_atlas_transport hB hC hD hg hq
  have hP := h4c2c_comp_affine_atlas_transport hB hD hE hGP.1 hl
  have hQ := h4c2c_comp_affine_atlas_transport hB hD hE hGQ.1 hl
  have hGGraph : ∀ x y, AtlasMapsTo B.O B.phi D.O D.phi GP.Vsrc GP.f x y ↔
      AtlasMapsTo B.O B.phi D.O D.phi GQ.Vsrc GQ.f x y := by
    intro x y
    exact (hGP.2.1 x y).trans ((exists_congr fun z => and_congr_right fun _ => hGraph z y).trans (hGQ.2.1 x y).symm)
  have hPQ : ∀ x y, AtlasMapsTo B.O B.phi E.O E.phi P.Vsrc P.f x y ↔
      AtlasMapsTo B.O B.phi E.O E.phi Q.Vsrc Q.f x y := by
    intro x y
    exact (hP.2.1 x y).trans ((exists_congr fun z => and_congr_left fun _ => hGGraph x z).trans (hQ.2.1 x y).symm)
  have hAff := h4c2c_same_graph_affine_postcompose_transport hB hD hE hGP.1 hGQ.1 hl hGGraph
    (h4c2c_same_graph_affine_precompose_transport hB hC hD hg hp hq hLaw)
  have hBB : P.base = Q.base := by funext x; simp [P, Q, h4CompAffHom, hBase]
  let W := fun i => P.Vsrc i ∩ Q.Vsrc i
  have hW : IsAtlasNbhd B.U B.O B.phi W {x | ∃ a b z, x = B.Q 0 a b z} := by
    refine ⟨fun i => ⟨((hP.1.1 i).1.inter (hQ.1.1 i).1), inter_subset_left.trans (hP.1.1 i).2⟩, ?_⟩
    rintro _ ⟨a, b, z, rfl⟩
    obtain ⟨x, hx, hxV⟩ := hNb.2 (B.Q 0 a b z) ⟨a, b, z, rfl⟩
    obtain ⟨j, hj, _⟩ := hP.1.2.2.1.2 x hxV
    have hIm : AtlasMapsTo B.O B.phi E.O E.phi P.Vsrc P.f (B.Q 0 a b z)
        (j, atlasCoord E.phi (P.f x) j) := ⟨x, hx, hxV, ⟨hj.self_of_nhds, rfl⟩⟩
    obtain ⟨y, hy, hyQ, _⟩ := (hPQ _ _).1 hIm
    have hyP : y.2 ∈ P.Vsrc y.1 := hy.2 ▸ hKeep a b z y.1 hy.1
    exact ⟨y, hy, hyP, hyQ⟩
  refine ⟨Filter.Eventually.of_forall (congrFun hBB), W, hW, ?_, fun x y _ => hPQ x y, ?_⟩
  · rintro x ⟨y, hy, hP', hQ'⟩
    exact ⟨⟨y, hy, hP'⟩, y, hy, hQ'⟩
  · exact fun i i' j x y hx hy _ => hAff i i' j x y hx hy

/-! The sky-surjectivity argument uses the fixed construction of H.4. -/

private theorem h4c2c_refined_sky_neighborhood_transport {ι : Type} {O : IndependentOperatorTuple ι}
    (V : ι → Set P9Pt) (x : MPt)
    (hV : ∀ i, IsOpen (V i) ∧ V i ⊆ O.UY i)
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (hCover : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
      atlasCoord O.phiY (O.Q x a b z) i ∈ V i) :
    IsAtlasNbhd O.UY O.OY O.phiY V {p | ∃ a b z, p = O.Q x a b z} := by
  refine ⟨hV, ?_⟩
  rintro _ ⟨a, b, z, rfl⟩
  have hSame : P1P1Same a b z a b z := ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hRep := hSky.1 a b z a b z hSame
  exact ⟨((O.Q x a b z).1, atlasCoord O.phiY (O.Q x a b z) (O.Q x a b z).1),
    ⟨hRep.1, rfl⟩, hCover _ _ _ _ hRep.1⟩

/-- The two fixed-base chart refinements transport the same physical arrow,
including both full marked skies and the original base derivative and Spin. -/
private theorem h4c2c_refined_physical_transport (hRecognition : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom α ι} {l : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h1' : IsCalibratedAffineObject Lam (opToCalibratedAffine O1'))
    (h2' : IsCalibratedAffineObject Lam (opToCalibratedAffine O2'))
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A)
    (hg : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) g)
    (hl : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') l)
    (hgBase : g.base = id) (hlBase : l.base = id)
    (hgDom : g.Vsrc = O1'.UY) (hlDom : l.Vtgt = O2'.UY)
    (hgF : g.f = (fun p => (ref1 p.1, p.2))) (hlInv : l.fInv = (fun p => (ref2 p.1, p.2)))
    (hGTarget : ∀ i, g.Vtgt i =
      {y ∈ O1.UY i | ∃ a : α, y ∈ O1.OY i (ref1 a) ∧ O1.phiY i (ref1 a) y ∈ O1'.UY a})
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1)
    (hRef2 : h4IsOpRefinementNear O2 O2' ref2 (h.base 0))
    (hCal : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hKeepS : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i)
    (hKeepT : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j)
    (hlKeep : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ l.Vsrc j)
    (hlMove : ∀ᶠ x in 𝓝 (h.base 0),
      h4c2c_affineSkyMapAt (opToCalibratedAffine O2) (opToCalibratedAffine O2') l x) :
    let H := h4CompAffHom (opToCalibratedAffine O2)
      (h4CompAffHom (opToCalibratedAffine O1) g h) l
    H.base = h.base ∧
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi H A ∧
    (∀ a b z i, AtlasInChart O1'.OY (O1'.Q 0 a b z) i →
      atlasCoord O1'.phiY (O1'.Q 0 a b z) i ∈ H.Vsrc i) ∧
    (∀ a b z j, AtlasInChart O2'.OY (O2'.Q (H.base 0) a b z) j →
      atlasCoord O2'.phiY (O2'.Q (H.base 0) a b z) j ∈ H.Vtgt j) := by
  intro H
  let G := h4CompAffHom (opToCalibratedAffine O1) g h
  have h1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O1) := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 : IsCalibratedAffineObject Lam (opToCalibratedAffine O2) := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := h1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := h2.1.1
  have hAt1' : IsHoloAtlas 5 O1'.UY O1'.OY O1'.phiY := h1'.1.1
  have hAt2' : IsHoloAtlas 5 O2'.UY O2'.OY O2'.phiY := h2'.1.1
  have hSurj : ∀ a b z, ∃ a' b' z',
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 a' b' z') (O2.Q (h.base 0) a b z) := by
    obtain ⟨hInv, hInvCal, _, _, _, hV, _, hF, _, _⟩ :=
      hRecognition.2.1.2.2 Lam ι κ _ _ h1 h2 h hCal
    obtain ⟨_, hInv0, _, _, _, _, _, _, _, _, _, _, hSkyInv⟩ := hInvCal
    obtain ⟨r, s, hMarkInv⟩ := hSkyInv.self_of_nhds
    rw [hInv0, hV, hF] at hMarkInv
    intro a b z
    rw [hCal.2.1]
    refine ⟨(r a z.1).1, (s b z.2).1, ((r a z.1).2, (s b z.2).2), ?_⟩
    exact hArr.2.2.2.2.2.2.2.2.2.1 _ _ (hMarkInv a b z).1
  have hCg := h4c2c_fixed_atlas_core_transport hg
  have hCl := h4c2c_fixed_atlas_core_transport hl
  have hCh := h4c2c_physical_atlas_core_transport hArr
  have hG := h4c2c_comp_affine_atlas_transport h1' h1 h2 hCg.1 hCh.1
  have hH := h4c2c_comp_affine_atlas_transport h1' h2 h2' hG.1 hCl.1
  have hHBase : H.base = h.base := by funext x; simp [H, h4CompAffHom, hgBase, hlBase]
  have hGBase : G.base = h.base := by funext x; simp [G, h4CompAffHom, hgBase]
  have hRefSky1 := hRef1.2.2.2.2.1.self_of_nhds
  have hRefSky2 := hRef2.self_of_nhds.1
  have hArr' := hArr
  obtain ⟨hAn, hBall, hBack, hDer, _, _, hMap, hMapInv, hForward, _, _, _, _, hSky⟩ := hArr'
  have hKeep1' : ∀ a b z i, AtlasInChart O1'.OY (O1'.Q 0 a b z) i →
      atlasCoord O1'.phiY (O1'.Q 0 a b z) i ∈ H.Vsrc i := by
    intro a b z i hi
    let x := atlasCoord O1'.phiY (O1'.Q 0 a b z) i
    let i0 := ref1 i
    have hxU : x ∈ O1'.UY i := (hAt1'.2.1 i _).2 (hAt1'.2.2.2.2.1 _ i hi)
    have hxG : x ∈ g.Vsrc i := hgDom.symm ▸ hxU
    have hRef := (hRefSky1 a b z).2 i hi |>.1
    have hRef' := h4c2_atlasSame_symm_transport hAt1 hRef
    have hxH : x ∈ h.Vsrc i0 := by
      have hc := hKeepS a b z i0 hRef'.1
      have hEq : atlasCoord O1.phiY (O1.Q 0 a b z) i0 = x := hRef'.2
      exact hEq ▸ hc
    have hOldUG : x ∈ O1.UY i0 := (hCh.1.1 i0).2 hxH
    have hInG : AtlasInChart O1.OY (g.f (i, x)) i0 := by
      rw [hgF]
      change x ∈ O1.OY i0 i0
      simpa only [(hAt1.2.2.1 i0).1] using hOldUG
    have hxCoord : atlasCoord O1.phiY (g.f (i, x)) i0 = x := by
      rw [hgF]; exact (hAt1.2.2.1 i0).2 _ hOldUG
    have hxH' : atlasCoord O1.phiY (g.f (i, x)) i0 ∈ h.Vsrc i0 := hxCoord.symm ▸ hxH
    obtain ⟨r, s, hr⟩ := hSky.self_of_nhds
    let Q := O2.Q (h.base 0) (r a z.1).1 (s b z.2).1 ((r a z.1).2, (s b z.2).2)
    obtain ⟨p0, hSp0, hp0V, hImg⟩ := (hr a b z).1
    have hQ : AtlasSame O2.OY O2.phiY (h.f (i0, x)) Q :=
      h4c2_atlasSame_trans_transport hAt2 (hMap.1 _ _ hxH hp0V (h4c2_atlasSame_trans_transport hAt1 hRef hSp0)) hImg
    have hSame : AtlasSame O2.OY O2.phiY (G.f (i, x))
        (h.f (i0, atlasCoord O1.phiY (g.f (i, x)) i0)) := (hG.2.2.2.1 i x i0 hxG hInG hxH').1
    rw [hxCoord] at hSame
    have hGQ := h4c2_atlasSame_trans_transport hAt2 hSame hQ
    have hQDom : AtlasInChart O2.OY Q Q.1 := by
      have hs := h4c2_atlasSame_symm_transport hAt2 hGQ
      change Q.2 ∈ O2.OY Q.1 Q.1
      rw [(hAt2.2.2.1 Q.1).1]
      exact (hAt2.2.1 Q.1 _).2 hs.1
    obtain ⟨hj, hCoord⟩ := h4c2_atlasInChart_of_same_transport hAt2 (h4c2_atlasSame_symm_transport hAt2 hGQ) hQDom
    have hLV := hlKeep _ _ _ Q.1 hQDom
    exact ⟨⟨hxG, i0, hInG, hxH'⟩, Q.1, hj, hCoord.symm ▸ hLV⟩
  have hKeep2' : ∀ a b z j, AtlasInChart O2'.OY (O2'.Q (h.base 0) a b z) j →
      atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j ∈ H.Vtgt j := by
    intro a b z j hj
    let y := atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j
    let j0 := ref2 j
    have hyU : y ∈ O2'.UY j := (hAt2'.2.1 j _).2 (hAt2'.2.2.2.2.1 _ j hj)
    have hyL : y ∈ l.Vtgt j := hlDom.symm ▸ hyU
    have hRef := (hRefSky2 a b z).2 j hj |>.1
    have hRef' := h4c2_atlasSame_symm_transport hAt2 hRef
    have hyH : y ∈ h.Vtgt j0 :=
      (show atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j0 = y from hRef'.2) ▸
        hKeepT a b z j0 hRef'.1
    obtain ⟨a0, b0, w, hOnto⟩ := hSurj a b z
    obtain ⟨p0, hp0, hp0V, hQ⟩ := hOnto
    obtain ⟨i, hi, hS⟩ := (hRefSky1 a0 b0 w).1
    let x := atlasCoord O1'.phiY (O1'.Q 0 a0 b0 w) i
    let i0 := ref1 i
    have hxU : x ∈ O1'.UY i := (hAt1'.2.1 i _).2 (hAt1'.2.2.2.2.1 _ i hi)
    have hxOld : x ∈ O1.UY i0 := (hRef1.1 i).2.1 hxU
    have hxG : x ∈ g.Vtgt i0 := by
      rw [hGTarget]
      exact ⟨hxOld, i, ((hAt1.2.2.1 i0).1.symm ▸ hxOld),
        ((hAt1.2.2.1 i0).2 x hxOld).symm ▸ hxU⟩
    have hOldFwd : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (i0, x) (j0, y) :=
      ⟨p0, h4c2_atlasSame_trans_transport hAt1 hS hp0, hp0V, h4c2_atlasSame_trans_transport hAt2 hQ hRef'⟩
    have hOldInv := hForward _ _ hOldFwd
    have hyOld : y ∈ O2.UY j0 := (hCh.1.2.1 j0).2 hyH
    have hJDiag : atlasCoord O2.phiY (j0, y) j0 = y := (hAt2.2.2.1 j0).2 y hyOld
    have hIDiag : atlasCoord O1.phiY (i0, x) i0 = x := (hAt1.2.2.1 i0).2 x hxOld
    have hJJ : AtlasInChart O2.OY (j0, y) j0 := by
      change y ∈ O2.OY j0 j0
      simpa only [(hAt2.2.2.1 j0).1] using hyOld
    have hII : AtlasInChart O1.OY (i0, x) i0 := by
      change x ∈ O1.OY i0 i0
      simpa only [(hAt1.2.2.1 i0).1] using hxOld
    have hInvC := h4c2_atlasMapsTo_coord_transport hAt2 hAt1 hMapInv hJJ (hJDiag.symm ▸ hyH) hII hOldInv
    change AtlasInChart O1.OY (h.fInv (j0, atlasCoord O2.phiY (j0, y) j0)) i0 ∧
      atlasCoord O1.phiY (h.fInv (j0, atlasCoord O2.phiY (j0, y) j0)) i0 =
        atlasCoord O1.phiY (i0, x) i0 at hInvC
    rw [hJDiag, hIDiag] at hInvC
    have hyG : y ∈ G.Vtgt j0 := ⟨hyH, i0, hInvC.1, hInvC.2.symm ▸ hxG⟩
    refine ⟨hyL, j0, ?_, ?_⟩
    · rw [hlInv]; exact hJJ
    · change atlasCoord O2.phiY (l.fInv (j, y)) j0 ∈ G.Vtgt j0
      rw [hlInv, hJDiag]
      exact hyG
  have hKeep2H : ∀ a b z j, AtlasInChart O2'.OY (O2'.Q (H.base 0) a b z) j →
      atlasCoord O2'.phiY (O2'.Q (H.base 0) a b z) j ∈ H.Vtgt j := by
    rw [hHBase]; exact hKeep2'
  have hSourceNb := h4c2c_refined_sky_neighborhood_transport (O := O1') H.Vsrc 0 hH.1.1 h1'.1.2.2.2.self_of_nhds hKeep1'
  have hTargetNb : IsAtlasNbhd O2'.UY O2'.OY O2'.phiY H.Vtgt {p | ∃ a b z, p = O2'.Q (H.base 0) a b z} := by
    rw [hHBase]
    have hSky2' : IsSkyAt O2'.OY O2'.phiY O2'.alphaY O2'.cY O2'.Q (h.base 0) := by
      rw [hCal.2.1]
      exact h2'.1.2.2.2.self_of_nhds
    exact h4c2c_refined_sky_neighborhood_transport (O := O2') H.Vtgt _ hH.1.2.1 hSky2' hKeep2' 
  have hGMove : ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt (opToCalibratedAffine O1')
      (opToCalibratedAffine O2) G x := by
    filter_upwards [hCg.2, hCh.2] with x hxg hxh
    exact hG.2.2.1 x hxg (by rw [hgBase]; exact hxh)
  have hLMove : ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt (opToCalibratedAffine O2)
      (opToCalibratedAffine O2') l (G.base x) := by
    rw [hGBase]
    exact hAn.continuousAt.eventually hlMove
  have hHMove : ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt (opToCalibratedAffine O1')
      (opToCalibratedAffine O2') H x := by
    filter_upwards [hGMove, hLMove] with x hxG hxL
    exact hH.2.2.1 x hxG hxL
  obtain ⟨_, _, hF, hI, hFI, hIF, hDiff, hContact, hShift⟩ := hH.1
  exact ⟨hHBase, ⟨hHBase.symm ▸ hAn, hHBase.symm ▸ hBall, hHBase.symm ▸ hBack, hHBase.symm ▸ hDer,
    hSourceNb, hTargetNb, hF, hI, hFI, hIF, hDiff, hContact, hShift, hHMove⟩, hKeep1', hKeep2H⟩

private theorem h4c2c_sheaf_quantizer_restrict_transport {Us Ut Vs Vt : Set F1PhasePt}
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

private theorem h4c2c_composite_src_stable_transport
    {Lam : ℂ} {ι κ α β : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {C' : CalibratedAffineTuple α}
    {ref : α → ι}
    {g : CalibratedAffineHom α ι} {h : CalibratedAffineHom ι κ} {l : CalibratedAffineHom κ β}
    (hC : IsCalibratedAffineObject Lam C) (hD : IsCalibratedAffineObject Lam D)
    (hC' : IsCalibratedAffineObject Lam C')
    (hg : h4c2c_affineAtlasCore_transport C' C g) (hh : h4c2c_affineAtlasCore_transport C D h)
    (hgParent : g.f = (fun p => (ref p.1, p.2)))
    (hgDomain : g.Vsrc = C'.U) (hDom : ∀ a, C'.U a ⊆ h.Vsrc (ref a)) :
    let H := h4CompAffHom D (h4CompAffHom C g h) l
    ∀ a b x y, x ∈ H.Vsrc a → AtlasSame C'.O C'.phi (a, x) (b, y) → y ∈ H.Vsrc b := by
  intro H a b x y hx hxy
  let G := h4CompAffHom C g h
  have hG := (h4c2c_comp_affine_atlas_transport hC' hC hD hg hh).1
  have hAt := hC.1.1
  have hAt' := hC'.1.1
  have hAtD := hD.1.1
  have hy : y ∈ C'.U b := (hAt'.2.1 b a).2 (h4c2_atlasSame_symm_transport hAt' hxy).1
  have hyV : y ∈ h.Vsrc (ref b) := hDom b hy
  have hyU : y ∈ C.U (ref b) := (hh.1 _).2 hyV
  have hIn : AtlasInChart C.O (g.f (b, y)) (ref b) := by
    rw [hgParent]
    change y ∈ C.O (ref b) (ref b)
    rwa [(hAt.2.2.1 (ref b)).1]
  have hyP : atlasCoord C.phi (g.f (b, y)) (ref b) = y := by
    rw [hgParent]
    exact (hAt.2.2.1 _).2 _ hyU
  have hyG : y ∈ G.Vsrc b := ⟨hgDomain.symm ▸ hy, ref b, hIn, hyP.symm ▸ hyV⟩
  obtain ⟨hxG, j, hj, hjV⟩ := hx
  have hSame := hG.2.2.1.1 _ _ hxG hyG hxy
  obtain ⟨hj', hCoord⟩ := h4c2_atlasInChart_of_same_transport hAtD hSame hj
  exact ⟨hyG, j, hj', hCoord.symm ▸ hjV⟩

/-- Reindex the whole chart comparison and the pointwise affine germ on
this particular pair of chosen finite restrictions. -/
private theorem S_h_4c2c_fixed_mark_independent_chart_transport_v1_v1
    (hRecognition : T_5_7_affine_recognition_v1) : T_h_4c2c_fixed_mark_independent_chart_transport_v1 := by
  intro Lam ι κ m n O1 O2 ref1 ref2 U1 U2 R1 R2 rho E phi psi h A k hO1 hO2 hCal hArr
    hKeep1 hKeep2 hStable2 hSub1 hK
  have h1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O1) := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 : IsCalibratedAffineObject Lam (opToCalibratedAffine O2) := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1' : IsCalibratedAffineObject Lam (opToCalibratedAffine R1.object) :=
    R1.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2' : IsCalibratedAffineObject Lam (opToCalibratedAffine R2.object) :=
    R2.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRefM : h4IsOpRefinementNear O2 R2.object ref2 (h.base 0) := by
    rw [hCal.2.1]
    filter_upwards [R2.finite.2.2.2.2.1, R2.finite.2.2.2.2.2.1,
      R2.finite.2.2.2.2.2.2.2.2.2.2.2.1] with x hSky hPhase hModule
    exact ⟨hSky, hPhase, hModule⟩
  have hMove : ∀ᶠ x in 𝓝 (h.base 0),
      h4c2c_affineSkyMapAt (opToCalibratedAffine O2) (opToCalibratedAffine R2.object) R2.toHom x := by
    rw [hCal.2.1]
    exact (h4c2c_fixed_atlas_core_transport R2.forward).2
  have hKeepM : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ R2.toHom.Vsrc j := by
    intro a b z j hj
    have hAt := h2.1.1
    obtain ⟨i, hi, hRef⟩ := (hRefM.self_of_nhds.1 a b z).1
    let y := atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j
    let u := atlasCoord R2.object.phiY (R2.object.Q (h.base 0) a b z) i
    have hRep : AtlasSame O2.OY O2.phiY (O2.Q (h.base 0) a b z) (j, y) := ⟨hj,rfl⟩
    have hBoth : AtlasSame O2.OY O2.phiY (j,y) (ref2 i,u) :=
      h4c2_atlasSame_trans_transport hAt (h4c2_atlasSame_symm_transport hAt hRep) (h4c2_atlasSame_symm_transport hAt hRef)
    have hIAt := h2'.1.1
    have hu : u ∈ U2 i := by
      rw [← R2.chart]
      exact (hIAt.2.1 i _).2 (hIAt.2.2.2.2.1 _ i hi)
    rw [R2.toSrc]
    exact ⟨(hAt.2.1 j _).2 hBoth.1, i, hBoth.1, hBoth.2.symm ▸ hu⟩
  let H := h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) R1.fromHom h) R2.toHom
  obtain ⟨hBase, hH, hKeepS, hKeepT⟩ := h4c2c_refined_physical_transport hRecognition hO1 hO2 h1' h2' hArr R1.backward R2.forward
    R1.fromBase R2.toBase (R1.fromSrc.trans R1.chart.symm) (R2.toTgt.trans R2.chart.symm)
    R1.fromMap R2.toInv (fun i => (congrFun R1.fromTgt i).trans (by rw [R1.toSrc, R1.chart]))
    R1.finite hRefM hCal hKeep1 hKeep2 hKeepM hMove
  have hPhase := h4c2c_refined_phase_agrees_transport h1 h2 h1' h2' (h4c2c_physical_atlas_core_transport hArr).1
    (h4c2c_fixed_atlas_core_transport R1.backward).1 (h4c2c_fixed_atlas_core_transport R2.forward).1 hStable2
    R1.chart R2.chart (fun i j => (R1.finite.2.1 i j).1) R1.phi R1.phase R2.phase
    hSub1 R1.fromSrc R1.fromMap R1.fromUnit R2.toTgt R2.toInv R2.toSrc R2.toUnit
  have hNewK (i : Fin m) (j : Fin n) : f1IsSheafLocalOpMap (R1.object.UOp i)
      (opCompDtgt R1.object R2.object H i j) (k i j) (opCompPhaseMap R1.object H i j) :=
    h4c2c_sheaf_quantizer_restrict_transport (hK i j) (R1.finite.1 i).2.2
      (fun _ hq => (hPhase i j _ hq).1) (fun _ hq => (hPhase i j _ hq).2.2)
  have hStable : ∀ a b x y, x ∈ H.Vsrc a →
      AtlasSame R1.object.OY R1.object.phiY (a, x) (b, y) → y ∈ H.Vsrc b :=
    h4c2c_composite_src_stable_transport h1 h2 h1' (h4c2c_fixed_atlas_core_transport R1.backward).1 (h4c2c_physical_atlas_core_transport hArr).1
      R1.fromMap (R1.fromSrc.trans R1.chart.symm) (fun a y hy => hSub1 a (R1.chart ▸ hy))
  refine ⟨hBase, ⟨hH, hKeepS, hKeepT, hStable, ?_, hNewK⟩, ?_⟩
  · exact fun i j q hq => ((hPhase i j q hq).2.1).2
  · intro q hQ hSame hGraph hLaw
    have hGerm := h4c2c_refinement_germ_of_same_graph_transport h1' h1 h2 h2'
      (h4c2c_fixed_atlas_core_transport R1.backward).1 (h4c2c_fixed_atlas_core_transport R2.forward).1
      (h4c2c_physical_atlas_core_transport hArr).1 (h4c2c_physical_atlas_core_transport hQ).1
      hSame hGraph hLaw hH.2.2.2.2.1 hKeepS
    exact ⟨hGerm, rfl⟩

private theorem h4c2c_native_chart_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY) (hNear : h4HasLocalSkyModuleDataV1 O x) :
    h4c2c_chartsCoverSky O x id O.UY := by
  obtain ⟨W, hW, _, _, hData⟩ := hNear
  have hMod := (hData x (mem_of_mem_nhds hW)).2.2
  intro a b z
  obtain ⟨i, ha, hb, hi⟩ := hMod.2.2.2.1 a b z
  exact ⟨i, ha, hb, hi, (hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ i hi)⟩

private theorem h4c2c_cell_target_restrict
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} {B K L : Set P9Pt}
    {k : F1ZSym → F1ZSym} (hm : L ⊆ K)
    (hMap : f1IsSheafLocalOpMap (O1.UOp i) (h4c2c_cellPhase O1 O2 h i j B K) k
      (opCompPhaseMap O1 h i j)) :
    f1IsSheafLocalOpMap (O1.UOp i) (h4c2c_cellPhase O1 O2 h i j B L) k
      (opCompPhaseMap O1 h i j) := by
  intro Vs Vt hVso hVsc hs hVto hVtc ht hPhase
  exact hMap Vs Vt hVso hVsc hs hVto hVtc
    (fun q hq => ⟨(ht hq).1, hm (ht hq).2.1, (ht hq).2.2⟩) hPhase

/-- Choose the two finite chart presentations once for both directions.
The forward selection nests in the existing parents, so the reverse
quantizers restrict to those very source cells. -/
theorem S_h_4c2c_fixed_mark_independent_operator_roundtrip_v1_v1
    (hRecognition : T_5_7_affine_recognition_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hSkyModule : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hRestriction : T_h_4c2c_chosen_chart_restriction_v1)
    (hUnits : T_h_4c2c_independent_actual_overlap_units_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hMetric : T_5_7_d78_metric_ricci_bridge_v1) :
    T_h_4c2c_fixed_mark_independent_operator_roundtrip_v1 := by
  have hSaturation := S_h_4c2c_fixed_mark_physical_chart_saturation_v1_v1 hRecognition
  have hCells := S_h_4c2c_independent_quantized_chart_cells_v1_v1 hC2a
  have hTransport := S_h_4c2c_fixed_mark_independent_chart_transport_v1_v1 hRecognition
  intro Lam ι κ O1 O2 rho E phi psi h g hO1 hO2 hrho hpsi hphi hE hdphi C D hAff gAff hInv gInv
  have hMark (F : Point → Point) (hF : F 0 = 0) :
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi (psi (F 0)) *
        E (psi (F 0))) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap =
        ContinuousLinearMap.id ℂ Point := by
    have hJac : ActualNonlinearMetricPullback.jacobian phi 0 = 1 := by
      change LinearMap.toMatrix' (fderiv ℂ phi 0).toLinearMap = 1
      rw [hdphi.fderiv]
      exact LinearMap.toMatrix'_id
    rw [hF, hpsi, hJac, hE, FullSpinGroup.vectorMatrix_one, mul_one, mul_one]
    apply ContinuousLinearMap.ext
    intro w
    exact Matrix.one_mulVec w
  have hFixed {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
      {k : CalibratedAffineHom ι κ} (h0 : k.base 0 = 0) :
      IsCalibratedAffineComparison C D k ↔
      IsCalibratedAffinePhysicalArrow C D rho E phi psi k 1 := by
    constructor
    · rintro ⟨hAn, _, hd, hS, hT, hMap, hBack, hF, hG, hDiff, hUnit, hCoc, hSky⟩
      refine ⟨hAn, ?_, ?_, ?_, hS, ?_, hMap, hBack, hF, hG, hDiff, hUnit, hCoc, hSky⟩
      · rw [h0, hpsi]
        exact Metric.mem_ball_self hrho
      · rw [h0, hpsi, hphi]
      · rw [hMark _ h0]
        exact hd
      · rwa [h0]
    · rintro ⟨hAn, _, _, hd, hS, hT, hMap, hBack, hF, hG, hDiff, hUnit, hCoc, hSky⟩
      rw [hMark _ h0] at hd
      rw [h0] at hT
      exact ⟨hAn, h0, hd, hS, hT, hMap, hBack, hF, hG, hDiff, hUnit, hCoc, hSky⟩
  have hArr := (hFixed hAff.2.1).mp hAff
  have gArr := (hFixed gAff.2.1).mp gAff
  have hLoc1 := (hSkyModule.1 O1 hO1).self_of_nhds
  have hLoc2 := (hSkyModule.1 O2 hO2).self_of_nhds
  let H := h4CompAffHom D (h4CompAffHom C (idCalibratedAffineHom C) h) (idCalibratedAffineHom D)
  let G := h4CompAffHom C (h4CompAffHom D (idCalibratedAffineHom D) g) (idCalibratedAffineHom C)
  obtain ⟨hH, hHB, _, hHS, hHT, hHGraph, _, hHStable, hHAff⟩ :=
    hSaturation Lam ι κ O1 O2 rho E phi psi h 1 hO1 hO2 hArr hAff.2.1
  obtain ⟨hG, hGB, _, hGS, hGT, hGGraph, _, hGStable, hGAff⟩ :=
    hSaturation Lam κ ι O2 O1 rho E phi psi g 1 hO2 hO1 gArr gAff.2.1
  have hH0 : H.base 0 = 0 := (congrFun hHB 0).trans hAff.2.1
  have hG0 : G.base 0 = 0 := (congrFun hGB 0).trans gAff.2.1
  have hHL : h4HasLocalSkyModuleDataV1 O2 (H.base 0) := hH0.symm ▸ hLoc2
  have hGL : h4HasLocalSkyModuleDataV1 O1 (G.base 0) := hG0.symm ▸ hLoc1
  have hHKeep : ∀ a b z j, AtlasInChart O2.OY (O2.Q (H.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (H.base 0) a b z) j ∈ H.Vtgt j := by
    rw [show H.base = h.base from hHB]
    exact hHT
  have hGKeep : ∀ a b z i, AtlasInChart O1.OY (O1.Q (G.base 0) a b z) i →
      atlasCoord O1.phiY (O1.Q (G.base 0) a b z) i ∈ G.Vtgt i := by
    rw [show G.base = g.base from hGB]
    exact hGT
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨n, p, ref2, coarse, c2, c0, r2, r0, l, _, hCell2, _, hCov2, hCov0, _, hL, _⟩ :=
    hCells Lam κ ι κ 0 O2 O1 rho E phi psi G 1 id O2.UY Fin.elim0 Fin.elim0 hO2 hO1 hG
      hLoc2 hLoc1 hGL hGS hGKeep hAt2.1 (h4c2c_native_chart_cover hAt2 hLoc2) (fun b => Fin.elim0 b)
  let U0 : Fin p → Set P9Pt := fun a => Metric.ball (c0 a) (r0 a)
  let U2 : Fin n → Set P9Pt := fun a => Metric.ball (c2 a) (r2 a)
  let K2 : Fin n → Set P9Pt := fun a => Metric.closedBall (c2 a) (r2 a)
  have hK2 (j : Fin n) : IsCompact (K2 j) ∧ K2 j ⊆ O2.UY (ref2 j) :=
    ⟨isCompact_closedBall _ _, (hCell2 j).2.1⟩
  obtain ⟨m, _, parent, _, c1, _, r1, _, _, k, hCell1, _, hCov1, _, _, _, hK⟩ :=
    hCells Lam ι κ (Fin p) n O1 O2 rho E phi psi H 1 coarse U0 ref2 K2 hO1 hO2 hH
      hLoc1 hLoc2 hHL hHS hHKeep (fun _ => Metric.isOpen_ball) hCov0 hK2
  let ref1 : Fin m → ι := coarse ∘ parent
  let U1 : Fin m → Set P9Pt := fun a => Metric.ball (c1 a) (r1 a)
  have hSub1 : ∀ a, U1 a ⊆ H.Vsrc (ref1 a) :=
    fun a => Metric.ball_subset_closedBall.trans (hCell1 a).2.2
  have hSub2 : ∀ b, U2 b ⊆ G.Vsrc (ref2 b) :=
    fun b => Metric.ball_subset_closedBall.trans (hCell2 b).2.2
  have hU1 : ∀ a, U1 a ⊆ O1.UY (ref1 a) := fun a => (hSub1 a).trans (hH.2.2.2.2.1.1 (ref1 a)).2
  obtain ⟨R1⟩ := hRestriction Lam ι m O1 ref1 U1 hO1 (fun _ => Metric.isOpen_ball) hU1 hCov1
  obtain ⟨R2⟩ := hRestriction Lam κ n O2 ref2 U2 hO2 (fun _ => Metric.isOpen_ball)
    (fun j => Metric.ball_subset_closedBall.trans (hK2 j).2) hCov2
  let l' : Fin n → Fin m → F1ZSym → F1ZSym := fun j i => l j (parent i)
  have hL' (j : Fin n) (i : Fin m) : f1IsSheafLocalOpMap (O2.UOp (ref2 j))
      (h4c2c_cellPhase O2 O1 G (ref2 j) (ref1 i) (U2 j) (U1 i)) (l' j i)
      (opCompPhaseMap O2 G (ref2 j) (ref1 i)) :=
    h4c2c_cell_target_restrict (Metric.ball_subset_closedBall.trans (hCell1 i).2.1) (hL j (parent i))
  have hK' (i : Fin m) (j : Fin n) : f1IsSheafLocalOpMap (O1.UOp (ref1 i))
      (h4c2c_cellPhase O1 O2 H (ref1 i) (ref2 j) (U1 i) (U2 j)) (k i j)
      (opCompPhaseMap O1 H (ref1 i) (ref2 j)) :=
    h4c2c_cell_target_restrict Metric.ball_subset_closedBall (hK i j)
  let H' := h4CompAffHom D (h4CompAffHom C R1.fromHom H) R2.toHom
  let G' := h4CompAffHom C (h4CompAffHom D R2.fromHom G) R1.toHom
  have hHCal := (hFixed hH0).mpr hH
  have hGCal := (hFixed hG0).mpr hG
  obtain ⟨hH'B, hQH, hH'Germ⟩ := hTransport Lam ι κ m n O1 O2 ref1 ref2 U1 U2 R1 R2 rho E phi psi H 1 k
    hO1 hO2 hHCal hH hHS hHKeep hHStable hSub1 hK'
  obtain ⟨hG'B, hQG, hG'Germ⟩ := hTransport Lam κ ι n m O2 O1 ref2 ref1 U2 U1 R2 R1 rho E phi psi G 1 l'
    hO2 hO1 hGCal hG hGS hGKeep hGStable hSub2 hL'
  obtain ⟨TTo, hUT⟩ := hUnits Lam (Fin m) (Fin n) R1.object R2.object rho E phi psi H' 1 k
    R1.independent R2.independent hQH
  obtain ⟨TFrom, hUF⟩ := hUnits Lam (Fin n) (Fin m) R2.object R1.object rho E phi psi G' 1 l'
    R2.independent R1.independent hQG
  have hToB : H'.base = h.base := hH'B.trans hHB
  have hFromB : G'.base = g.base := hG'B.trans hGB
  have hTo0 := (congrFun hToB 0).trans hAff.2.1
  have hFrom0 := (congrFun hFromB 0).trans gAff.2.1
  have hToCal := (hFixed hTo0).mpr hQH.1
  have hFromCal := (hFixed hFrom0).mpr hQG.1
  let C' := opToCalibratedAffine R1.object
  let D' := opToCalibratedAffine R2.object
  have hCal1 : IsCalibratedAffineObject Lam C' := R1.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCal2 : IsCalibratedAffineObject Lam D' := R2.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g1, hRec1, _⟩ :=
    (hMetric.2.2.1 (Fin m) C' hCal1.1 hCal1.2.2.2.1 hCal1.2.2.2.2.1
      hCal1.2.2.2.2.2.2.2.2.1).1
  obtain ⟨g2, hRec2, _⟩ :=
    (hMetric.2.2.1 (Fin n) D' hCal2.1 hCal2.2.2.2.1 hCal2.2.2.2.2.1
      hCal2.2.2.2.2.2.2.2.2.1).1
  have hComposite1 := hComp Lam (Fin m) (Fin n) (Fin m) C' D' C' H' G'
    hCal1 hCal2 hCal1 hToCal hFromCal
  have hComposite2 := hComp Lam (Fin n) (Fin m) (Fin n) D' C' D' G' H'
    hCal2 hCal1 hCal2 hFromCal hToCal
  have hFF1 := (hRecognition.2.2.1 Lam (Fin m) (Fin m) C' C' hCal1 hCal1 g1 g1 hRec1 hRec1).2.2
  have hFF2 := (hRecognition.2.2.1 Lam (Fin n) (Fin n) D' D' hCal2 hCal2 g2 g2 hRec2 hRec2).2.2
  have hToGerm := hH'Germ h hArr hHB hHGraph hHAff
  have hFromGerm := hG'Germ g gArr hGB hGGraph hGAff
  refine ⟨m, n, ref1, ref2, U1, U2, R1, R2, H', G', k, l', TTo, TFrom,
    R1.finite, R2.finite, hQH, hQG, hUT, hUF, hToB, hFromB, hToGerm, hFromGerm, ?_, ?_⟩
  · apply hFF1 _ _ hComposite1 (hRecognition.2.1.1 Lam (Fin m) C' hCal1)
    change (G'.base ∘ H'.base) =ᶠ[𝓝 (0 : MPt)] id
    rw [hToB, hFromB]
    exact hInv
  · apply hFF2 _ _ hComposite2 (hRecognition.2.1.1 Lam (Fin n) D' hCal2)
    change (H'.base ∘ G'.base) =ᶠ[𝓝 (0 : MPt)] id
    rw [hToB, hFromB]
    exact gInv

end ProjectiveTwistorEinsteinGerms.Cards

end
