module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_physical_chart_saturation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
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
    (hNear : h4HasLocalSkyModuleDataV1 O2 (h.base 0))
    (hClock : ∀ᶠ x in 𝓝 (h.base 0), h4MovingAffineClockAtV1 O2 x) :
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
  have hIdMoving : ∀ᶠ y in 𝓝 (h.base 0), h4c2c_affineSkyMapAt_saturation D D (idCalibratedAffineHom D) y := by
    obtain ⟨W,hW,_,_,hAtW⟩ := hNear
    filter_upwards [hW,hClock] with y hy hc
    have hSky := (hAtW y hy).1
    refine ⟨fun a z => (a,z),fun b z => (b,z),fun a b z => ?_⟩
    have hSelf : P1P1Same a b z a b z := ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨(h4c2c_sat_id_graph_saturation hAtD).2 (hSky.1 a b z a b z hSelf),
      fun i j hi _ _ hj => hc a b z i j hi hj⟩
  have hSMap : ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt_saturation C D sat x := by
    filter_upwards [hIdC.2,hCore.2,hAn.continuousAt.tendsto.eventually hIdMoving] with x hxId hxH hxTarget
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
theorem S_h_4c2c_moving_physical_chart_saturation_v1_v2
    (hRecognition : T_5_7_affine_recognition_v1) : T_h_4c2c_moving_physical_chart_saturation_v1 := by
  intro Lam ι κ O1 O2 rho E phi psi h A hO1 hO2 hArr hNear hClock
  exact h4c2c_saturate_physical_arrow_saturation hRecognition hO1 hO2 hArr hNear hClock

end ProjectiveTwistorEinsteinGerms.Cards

end
