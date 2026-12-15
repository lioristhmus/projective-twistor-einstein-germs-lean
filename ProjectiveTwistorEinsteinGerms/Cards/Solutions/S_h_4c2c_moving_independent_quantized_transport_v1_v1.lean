module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_independent_quantized_transport_v1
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
import Mathlib.Analysis.Complex.Basic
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
import Mathlib.Tactic.LinearCombination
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

private theorem h4c2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private theorem h4c2_atlasMapsTo_coord {ι κ : Type}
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

private def opCompDgood {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private lemma h4c1_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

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

/-- The chartwise contact-affine data of a comparison, independent of its
source mark and of the target point of the base map. -/
private def h4c2c_affineAtlasCore {ι κ : Type}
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
private theorem h4c2c_fixed_atlas_core {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    h4c2c_affineAtlasCore C1 C2 h ∧ ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt C1 C2 h x := by
  obtain ⟨_, _, _, hS, hT, hF, hI, hFI, hIF, hD, hC, hCo, hSky⟩ := hh
  exact ⟨⟨hS.1, hT.1, hF, hI, hFI, hIF, hD, hC, hCo⟩, hSky⟩

/-- Physical comparisons supply the chartwise core over the original moving base map. -/
private theorem h4c2c_physical_atlas_core {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hh : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    h4c2c_affineAtlasCore C1 C2 h ∧ ∀ᶠ x in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt C1 C2 h x := by
  obtain ⟨_, _, _, _, hS, hT, hF, hI, hFI, hIF, hD, hC, hCo, hSky⟩ := hh
  exact ⟨⟨hS.1, hT.1, hF, hI, hFI, hIF, hD, hC, hCo⟩, hSky⟩

/-- Composition on chartwise affine data and on the same moving sky, with the
exact atlas-map relation of the two supplied comparisons. -/
private theorem h4c2c_comp_affine_atlas {Lam : ℂ} {α β γ : Type}
    {A : CalibratedAffineTuple α} {B : CalibratedAffineTuple β} {D : CalibratedAffineTuple γ}
    (hA : IsCalibratedAffineObject Lam A) (hB : IsCalibratedAffineObject Lam B)
    (hD : IsCalibratedAffineObject Lam D)
    {f : CalibratedAffineHom α β} {g : CalibratedAffineHom β γ}
    (hf : h4c2c_affineAtlasCore A B f) (hg : h4c2c_affineAtlasCore B D g) :
    let fg := h4CompAffHom B f g
    h4c2c_affineAtlasCore A D fg ∧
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
      have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
      filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with y' h1 h2
      exact (hAtB.2.2.2.2.2.2.1 (f.f (i, y')).1 j0 j (f.f (i, y')).2 h1 h2).1
    have hDiff_j : DifferentiableAt ℂ (fun y' => atlasCoord B.phi (f.f (i, y')) j) y := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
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
      have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
      filter_upwards [hj0_in, hj0_diff.continuousAt.preimage_mem_nhds ((hAtB.2.1 j0 j).1.mem_nhds hov)] with w' h1 h2
      exact (hAtB.2.2.2.2.2.2.1 (g.fInv (k, w')).1 j0 j (g.fInv (k, w')).2 h1 h2).1
    have hDiff_j : DifferentiableAt ℂ (fun w' => atlasCoord B.phi (g.fInv (k, w')) j) w := by
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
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
      h4c1_atlas_same_trans hAtB (h4c1_atlas_same_symm hAtB ⟨hj0.1, rfl⟩) ⟨hjIn, rfl⟩
    have hSameD : AtlasSame D.O D.phi (fg.f (i, y)) (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) := by
      have hfeq : fg.f (i, y) = g.f (j0, atlasCoord B.phi (f.f (i, y)) j0) := by
        dsimp only [fg, h4CompAffHom]; rw [dite_eq_left hEx]
      rw [hfeq]; exact hMap_g.1 _ _ hj0.2 hjV hSameB
    refine ⟨hSameD, fun k hkIn => ?_⟩
    have hkIn_j : AtlasInChart D.O (g.f (j, atlasCoord B.phi (f.f (i, y)) j)) k := by
      have hSsym := h4c1_atlas_same_symm hAtD hSameD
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
    have hSameB := h4c1_atlas_same_trans hAtB
      (h4c1_atlas_same_symm hAtB (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame B.O B.phi (g.fInv (k, w)) (hEx.choose, atlasCoord B.phi (g.fInv (k, w)) hEx.choose)))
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
         hjV, h4c1_atlas_same_trans hAtD (h4c1_atlas_same_symm hAtD hSameD) hSr⟩⟩
    · rintro ⟨q, ⟨p0, hSp, hp0f, hSq1⟩, ⟨q0, hSq2, hq0g, hSr⟩⟩
      have hSfq : AtlasSame B.O B.phi (f.f p0) q0 := h4c1_atlas_same_trans hAtB hSq1 hSq2
      have hV : p0.2 ∈ fg.Vsrc p0.1 := ⟨hp0f, q0.1, hSfq.1, by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0g⟩
      have hSameD := (hfg_indep p0.1 p0.2 q0.1 hp0f hSfq.1 (by dsimp only [atlasCoord]; rw [hSfq.2]; exact hq0g)).1
      refine ⟨p0, hSp, hV, h4c1_atlas_same_trans hAtD hSameD ?_⟩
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
         hjV, h4c1_atlas_same_trans hAtA (h4c1_atlas_same_symm hAtA hSameA) hSp⟩⟩
    · rintro ⟨q, ⟨r0, hSr, hr0g, hSq1⟩, ⟨q0, hSq2, hq0f, hSp⟩⟩
      have hSgq : AtlasSame B.O B.phi (g.fInv r0) q0 := h4c1_atlas_same_trans hAtB hSq1 hSq2
      have hV : r0.2 ∈ fg.Vtgt r0.1 := ⟨hr0g, q0.1, hSgq.1, by dsimp only [atlasCoord]; rw [hSgq.2]; exact hq0f⟩
      have hSameA := hfgInv_indep r0.1 r0.2 q0.1 hr0g hSgq.1 (by dsimp only [atlasCoord]; rw [hSgq.2]; exact hq0f)
      refine ⟨r0, hSr, hV, h4c1_atlas_same_trans hAtA hSameA ?_⟩
      dsimp only [atlasCoord]; rw [hSgq.2]; exact hSp
  -- Sky coverage at 0 for Vsrc & Vtgt
  have hMap_fg : IsAtlasMapOn A.O A.phi D.O D.phi fg.Vsrc fg.f := by
    refine ⟨fun p1 p2 ⟨hp1f, j1, hj1In, hj1V⟩ ⟨hp2f, j2, hj2In, hj2V⟩ hS => ?_,
      fun p ⟨hpf, j, hjIn, hjV⟩ => ?_⟩
    · have hD1 := (hfg_indep p1.1 p1.2 j1 hp1f hj1In hj1V).1
      have hD2 := (hfg_indep p2.1 p2.2 j2 hp2f hj2In hj2V).1
      have hSf := hMap_f.1 p1 p2 hp1f hp2f hS
      have hSB := h4c1_atlas_same_trans hAtB
        (h4c1_atlas_same_symm hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (f.f p1) (j1, atlasCoord B.phi (f.f p1) j1)))
        (h4c1_atlas_same_trans hAtB hSf (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (f.f p2) (j2, atlasCoord B.phi (f.f p2) j2)))
      exact h4c1_atlas_same_trans hAtD hD1
        (h4c1_atlas_same_trans hAtD (hMap_g.1 _ _ hj1V hj2V hSB) (h4c1_atlas_same_symm hAtD hD2))
    · obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_f.2 p hpf
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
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
      have hSB := h4c1_atlas_same_trans hAtB
        (h4c1_atlas_same_symm hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (g.fInv r1) (j1, atlasCoord B.phi (g.fInv r1) j1)))
        (h4c1_atlas_same_trans hAtB hSg (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (g.fInv r2) (j2, atlasCoord B.phi (g.fInv r2) j2)))
      exact h4c1_atlas_same_trans hAtA hA1
        (h4c1_atlas_same_trans hAtA (hMap_fInv.1 _ _ hj1V hj2V hSB) (h4c1_atlas_same_symm hAtA hA2))
    · obtain ⟨j0, hj0_in, hj0_diff⟩ := hMap_gInv.2 r hrg
      have hj0_at := hj0_in.self_of_nhds
      have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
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
      have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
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
      have hovk := (h4c1_atlas_in_overlap hAtD hk0_at hkIn_j).1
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
  have hCore : h4c2c_affineAtlasCore A D fg := by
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
      have hov := (h4c1_atlas_in_overlap hAtB hj0_at hjIn).1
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
      have hovk := (h4c1_atlas_in_overlap hAtD hk0_at hind.1).1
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
        h4c1_atlas_same_trans hAtB
          (h4c1_atlas_same_symm hAtB (⟨hj1In, rfl⟩ : AtlasSame B.O B.phi (f.f (i, y)) (j1, atlasCoord B.phi (f.f (i, y)) j1)))
          (h4c1_atlas_same_trans hAtB hSf (⟨hj2In, rfl⟩ : AtlasSame B.O B.phi (f.f (i2, y2)) (j2, atlasCoord B.phi (f.f (i2, y2)) j2)))
      have hCoc_f := hfCocycle i i2 j1 j2 y y2 hyf1 hyf2 hS hj1In hj2In
      have hCoc_g := hgCocycle j1 j2 k k2 _ _ hj1V hj2V hSB hind1.1 hind2.1
      have hgu2_ne : g.unit j2 k2 (atlasCoord B.phi (f.f (i2, y2)) j2) ≠ 0 :=
        (hgContact j2 _ k2 hj2V hind2.1).1
      have hDc_ne : D.c k k2 (atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k) ≠ 0 := by
        intro h0
        have hSD := hMap_g.1 _ _ hj1V hj2V hSB
        have hkk2 : atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k ∈ D.O k k2 :=
          (h4c1_atlas_same_trans hAtD
            (h4c1_atlas_same_symm hAtD (⟨hind1.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) (k, atlasCoord D.phi (g.f (j1, atlasCoord B.phi (f.f (i, y)) j1)) k)))
            (h4c1_atlas_same_trans hAtD hSD (⟨hind2.1, rfl⟩ : AtlasSame D.O D.phi (g.f (j2, atlasCoord B.phi (f.f (i2, y2)) j2)) (k2, atlasCoord D.phi (g.f (j2, atlasCoord B.phi (f.f (i2, y2)) j2)) k2)))).1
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
    exact h4c1_atlas_same_trans hAtB (hMap_f.1 _ _ hyf hp0V
      (h4c1_atlas_same_trans hAtA (h4c1_atlas_same_symm hAtA ⟨hi, rfl⟩) hSp)) hSq
  have hjInQ : AtlasInChart B.O (B.Q (f.base x) (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) j := by
    have hSsym := h4c1_atlas_same_symm hAtB hSB_Q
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

private theorem h4c2c_restriction_atlasSame {ι α : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple α} {ref : α → ι}
    (hO : ∀ a b, D.O a b ⊆ C.O (ref a) (ref b))
    (hφ : ∀ a b, D.phi a b = C.phi (ref a) (ref b))
    {p q : α × P9Pt} (h : AtlasSame D.O D.phi p q) :
    AtlasSame C.O C.phi (ref p.1, p.2) (ref q.1, q.2) :=
  ⟨hO _ _ h.1, by simpa only [← hφ p.1 q.1] using h.2⟩

private theorem h4c2c_restriction_refl {ι : Type} {C : CalibratedAffineTuple ι}
    (hAt : IsHoloAtlas 5 C.U C.O C.phi) {p : ι × P9Pt} (hp : p.2 ∈ C.U p.1) :
    AtlasSame C.O C.phi p p :=
  ⟨by rwa [(hAt.2.2.1 p.1).1], (hAt.2.2.1 p.1).2 _ hp⟩

/-- The inverse of a restriction comparison represents the same parent atlas
point everywhere it is defined. -/
private theorem h4c2c_refinement_inverse_parent {ι α : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple α} {ref : α → ι}
    {g : CalibratedAffineHom α ι}
    (hAtC : IsHoloAtlas 5 C.U C.O C.phi) (hAtD : IsHoloAtlas 5 D.U D.O D.phi)
    (hg : h4c2c_affineAtlasCore D C g)
    (hO : ∀ a b, D.O a b ⊆ C.O (ref a) (ref b))
    (hφ : ∀ a b, D.phi a b = C.phi (ref a) (ref b))
    (hf : g.f = (fun p => (ref p.1, p.2)))
    {p : ι × P9Pt} (hp : p.2 ∈ g.Vtgt p.1) :
    AtlasSame C.O C.phi (ref (g.fInv p).1, (g.fInv p).2) p := by
  obtain ⟨_, hTgt, _, hInv, _, hBack, _, _, _⟩ := hg
  obtain ⟨a, ha, _⟩ := hInv.2 p hp
  have hU := (hAtD.2.1 _ a).2 ha.self_of_nhds
  have hReflP : AtlasSame C.O C.phi p p := h4c2c_restriction_refl hAtC ((hTgt p.1).2 hp)
  have hReflQ : AtlasSame D.O D.phi (g.fInv p) (g.fInv p) := h4c2c_restriction_refl hAtD hU
  have hGraph : AtlasMapsTo C.O C.phi D.O D.phi g.Vtgt g.fInv p (g.fInv p) :=
    ⟨p, hReflP, hp, hReflQ⟩
  obtain ⟨q0, hS, _, hImg⟩ := hBack _ _ hGraph
  rw [hf] at hImg
  exact h4c2_atlasSame_trans hAtC (h4c2c_restriction_atlasSame hO hφ hS) hImg

/-- Inverse coordinates and the full contact phase map of the exact composite
are restrictions of the original comparison. This holds on its entire target
phase domain for every chart pair. -/
private theorem h4c2c_refined_phase_agrees {Lam : ℂ} {ι κ α β : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ} {U1 : α → Set P9Pt} {U2 : β → Set P9Pt}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom α ι} {l : CalibratedAffineHom κ β}
    (h1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O1))
    (h2 : IsCalibratedAffineObject Lam (opToCalibratedAffine O2))
    (h1' : IsCalibratedAffineObject Lam (opToCalibratedAffine O1'))
    (h2' : IsCalibratedAffineObject Lam (opToCalibratedAffine O2'))
    (hh : h4c2c_affineAtlasCore (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hg : h4c2c_affineAtlasCore (opToCalibratedAffine O1') (opToCalibratedAffine O1) g)
    (hl : h4c2c_affineAtlasCore (opToCalibratedAffine O2) (opToCalibratedAffine O2') l)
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
      q ∈ opCompDgood O1' O2' H a b ∧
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
  have hCoreG := h4c2c_comp_affine_atlas h1' h1 h2 hg hh
  have hCoreH := h4c2c_comp_affine_atlas h1' h2 h2' hCoreG.1 hl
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
  have hRefSame := h4c2c_refinement_inverse_parent hAt1 hAt1' hg h1O h1φ hgF
    (p := (i0, x0)) hx0
  have hParentSame {p q : α × P9Pt} (hpq : AtlasSame O1'.OY O1'.phiY p q) :
      AtlasSame O1.OY O1.phiY (ref1 p.1, p.2) (ref1 q.1, q.2) :=
    h4c2c_restriction_atlasSame (C := opToCalibratedAffine O1) (D := opToCalibratedAffine O1')
      (ref := ref1) h1O h1φ hpq
  have hAtOldH : AtlasSame O1.OY O1.phiY (ref1 (H.fInv (b, y)).1, (H.fInv (b, y)).2) (i0, x0) :=
    h4c2_atlasSame_trans hAt1 (hParentSame
      (h4c2_atlasSame_trans hAt1' hInvH' hInvG)) hRefSame
  have hOldTgt : y ∈ h.Vtgt j := hTgtStable _ _ _ _ hy0 (h4c2_atlasSame_symm hAt2 hJ0)
  have hSatInv := hh.2.2.2.1.1 _ _ hOldTgt hy0 hJ0
  have hInvOld : AtlasSame O1.OY O1.phiY (h.fInv (j, y)) (i, x) :=
    h4c2_atlasSame_trans hAt1 hSatInv (h4c2_atlasSame_trans hAt1 (show
      AtlasSame O1.OY O1.phiY (h.fInv (j0, y0)) (i0, x0) from ⟨hi0, rfl⟩)
      (h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hAtOldH)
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
    exact (h4c2c_restriction_refl (C := opToCalibratedAffine O1) hAt1 (p := (i, x)) hxU).1
  have hGIx : atlasCoord O1.phiY (g.f (a, x)) i = x := by rw [hgF]; exact (hAt1.2.2.1 i).2 _ hxU
  have hVx : atlasCoord O1.phiY (g.f (a, x)) i ∈ h.Vsrc i := hGIx.symm ▸ hxV
  have hGV : x ∈ G.Vsrc a := ⟨hSg, i, hGI, hVx⟩
  have hR1 : AtlasSame O1.OY O1.phiY (i, x) (i, x) :=
    h4c2c_restriction_refl (C := opToCalibratedAffine O1) hAt1 hxU
  have hR2 : AtlasSame O2.OY O2.phiY (j, y) (j, y) :=
    h4c2c_restriction_refl (C := opToCalibratedAffine O2) hAt2 hyU
  have hOldInvMap : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y) (i, x) :=
    ⟨(j, y), hR2, hOldTgt, hInvOld⟩
  have hOldMap := hh.2.2.2.2.2.1 _ _ hOldInvMap
  have hA := h4c2_atlasMapsTo_coord hAt1 hAt2 hh.2.2.1 hR1.1
    (show atlasCoord O1.phiY (i, x) i ∈ h.Vsrc i from by rw [show atlasCoord O1.phiY (i, x) i = x from (hAt1.2.2.1 i).2 _ hxU]; exact hxV)
    hR2.1 hOldMap
  rw [show atlasCoord O1.phiY (i, x) i = x from (hAt1.2.2.1 i).2 _ hxU,
    show atlasCoord O2.phiY (j, y) j = y from (hAt2.2.2.1 j).2 _ hyU] at hA
  have hAff1 := hCoreG.2.2.2.1 a x i hSg hGI hVx
  have hSameG' : AtlasSame O2.OY O2.phiY (G.f (a, x)) (h.f (i, atlasCoord O1.phiY (g.f (a, x)) i)) :=
    hAff1.1
  have hSameG : AtlasSame O2.OY O2.phiY (G.f (a, x)) (h.f (i, x)) := by
    rwa [hGIx] at hSameG'
  obtain ⟨hGJ, hGCoord⟩ := h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hSameG) hA.1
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
      h4c2c_restriction_refl (C := opToCalibratedAffine O2') h2'.1.1 hY'
    have hRefX : AtlasSame O1'.OY O1'.phiY (a, x) (a, x) :=
      h4c2c_restriction_refl (C := opToCalibratedAffine O1') hAt1' hX'
    have hIm : AtlasMapsTo O2'.OY O2'.phiY O1'.OY O1'.phiY H.Vtgt H.fInv (b, y) (a, x) :=
      ⟨(b, y), hRefY, hq.2.1, ⟨hq.2.2.1, rfl⟩⟩
    have hForward := hCoreH.1.2.2.2.2.2.1 _ _ hIm
    have hXDiag : atlasCoord O1'.phiY (a, x) a = x := (hAt1'.2.2.1 a).2 x hX'
    have hF := h4c2_atlasMapsTo_coord hAt1' h2'.1.1 hCoreH.1.2.2.1 hRefX.1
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

private def h4c2c_same_affine_chart_laws {ι κ : Type}
    (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (h h' : CalibratedAffineHom ι κ) : Prop :=
  ∀ i i' j x x', x ∈ h.Vsrc i → x' ∈ h'.Vsrc i' →
    AtlasSame C.O C.phi (i, x) (i', x') →
    AtlasInChart D.O (h.f (i, x)) j → AtlasInChart D.O (h'.f (i', x')) j →
    h'.unit i' j x' * C.c i i' x = h.unit i j x ∧
    (h'.unit i' j x')⁻¹ * C.a i i' x + h'.shift i' j x' = h.shift i j x

private theorem h4c2c_same_graph_affine_precompose
    {Lam : ℂ} {α ι κ : Type}
    {B : CalibratedAffineTuple α} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {g : CalibratedAffineHom α ι} {p q : CalibratedAffineHom ι κ}
    (hB : IsCalibratedAffineObject Lam B) (hC : IsCalibratedAffineObject Lam C)
    (hD : IsCalibratedAffineObject Lam D)
    (hg : h4c2c_affineAtlasCore B C g)
    (hp : h4c2c_affineAtlasCore C D p) (hq : h4c2c_affineAtlasCore C D q)
    (hAff : h4c2c_same_affine_chart_laws C D p q) :
    h4c2c_same_affine_chart_laws B D (h4CompAffHom C g p) (h4CompAffHom C g q) := by
  let P := h4CompAffHom C g p
  let Q := h4CompAffHom C g q
  have hP := h4c2c_comp_affine_atlas hB hC hD hg hp
  have hQ := h4c2c_comp_affine_atlas hB hC hD hg hq
  intro a b j x y hx hy hxy hPj hQj
  obtain ⟨hxG, i, hi, hxP⟩ := hx
  obtain ⟨hyG, k, hk, hyQ⟩ := hy
  let u := atlasCoord C.phi (g.f (a, x)) i
  let v := atlasCoord C.phi (g.f (b, y)) k
  have hGS := hg.2.2.1.1 _ _ hxG hyG hxy
  have hUV : AtlasSame C.O C.phi (i, u) (k, v) := h4c2_atlasSame_trans hC.1.1
    (h4c2_atlasSame_symm hC.1.1 (show AtlasSame C.O C.phi (g.f (a, x)) (i, u) from ⟨hi, rfl⟩))
    (h4c2_atlasSame_trans hC.1.1 hGS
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

private theorem h4c2c_same_graph_affine_postcompose
    {Lam : ℂ} {ι κ β : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ} {E : CalibratedAffineTuple β}
    {p q : CalibratedAffineHom ι κ} {l : CalibratedAffineHom κ β}
    (hC : IsCalibratedAffineObject Lam C) (hD : IsCalibratedAffineObject Lam D)
    (hE : IsCalibratedAffineObject Lam E)
    (hp : h4c2c_affineAtlasCore C D p) (hq : h4c2c_affineAtlasCore C D q)
    (hl : h4c2c_affineAtlasCore D E l)
    (hGraph : ∀ x y, AtlasMapsTo C.O C.phi D.O D.phi p.Vsrc p.f x y ↔
      AtlasMapsTo C.O C.phi D.O D.phi q.Vsrc q.f x y)
    (hAff : h4c2c_same_affine_chart_laws C D p q) :
    h4c2c_same_affine_chart_laws C E (h4CompAffHom D p l) (h4CompAffHom D q l) := by
  let P := h4CompAffHom D p l
  let Q := h4CompAffHom D q l
  have hP := h4c2c_comp_affine_atlas hC hD hE hp hl
  have hQ := h4c2c_comp_affine_atlas hC hD hE hq hl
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
    h4c2_atlasSame_trans hD.1.1 (hq.2.2.1.1 _ _ hyQ hzQ
      (h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hxy) hz)) hzIm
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
private theorem h4c2c_refinement_germ_of_same_graph
    {Lam : ℂ} {α ι κ β : Type}
    {B : CalibratedAffineTuple α} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {E : CalibratedAffineTuple β} {g : CalibratedAffineHom α ι} {l : CalibratedAffineHom κ β}
    {p q : CalibratedAffineHom ι κ}
    (hB : IsCalibratedAffineObject Lam B) (hC : IsCalibratedAffineObject Lam C)
    (hD : IsCalibratedAffineObject Lam D) (hE : IsCalibratedAffineObject Lam E)
    (hg : h4c2c_affineAtlasCore B C g) (hl : h4c2c_affineAtlasCore D E l)
    (hp : h4c2c_affineAtlasCore C D p) (hq : h4c2c_affineAtlasCore C D q)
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
  have hGP := h4c2c_comp_affine_atlas hB hC hD hg hp
  have hGQ := h4c2c_comp_affine_atlas hB hC hD hg hq
  have hP := h4c2c_comp_affine_atlas hB hD hE hGP.1 hl
  have hQ := h4c2c_comp_affine_atlas hB hD hE hGQ.1 hl
  have hGGraph : ∀ x y, AtlasMapsTo B.O B.phi D.O D.phi GP.Vsrc GP.f x y ↔
      AtlasMapsTo B.O B.phi D.O D.phi GQ.Vsrc GQ.f x y := by
    intro x y
    exact (hGP.2.1 x y).trans ((exists_congr fun z => and_congr_right fun _ => hGraph z y).trans (hGQ.2.1 x y).symm)
  have hPQ : ∀ x y, AtlasMapsTo B.O B.phi E.O E.phi P.Vsrc P.f x y ↔
      AtlasMapsTo B.O B.phi E.O E.phi Q.Vsrc Q.f x y := by
    intro x y
    exact (hP.2.1 x y).trans ((exists_congr fun z => and_congr_left fun _ => hGGraph x z).trans (hQ.2.1 x y).symm)
  have hAff := h4c2c_same_graph_affine_postcompose hB hD hE hGP.1 hGQ.1 hl hGGraph
    (h4c2c_same_graph_affine_precompose hB hC hD hg hp hq hLaw)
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

private lemma h4c2c_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ a b : Bool, ∃ w : ℂ × ℂ, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z a b w := by
  by_cases h1 : ‖z.1‖ ≤ 1
  · by_cases h2 : ‖z.2‖ ≤ 1
    · exact ⟨ab1, ab2, z, h1, h2, by simp [P1P1Same, P1Same]⟩
    · have hz2 : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; linarith
      have hinv2 : ‖z.2⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h2)
      exact ⟨ab1, !ab2, (z.1, z.2⁻¹), h1, hinv2, by
        cases ab2 <;> simp [P1P1Same, P1Same, hz2]⟩
  · have hz1 : z.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
    have hinv1 : ‖z.1⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h1)
    by_cases h2 : ‖z.2‖ ≤ 1
    · exact ⟨!ab1, ab2, (z.1⁻¹, z.2), hinv1, h2, by
        cases ab1 <;> simp [P1P1Same, P1Same, hz1]⟩
    · have hz2 : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; linarith
      have hinv2 : ‖z.2⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h2)
      exact ⟨!ab1, !ab2, (z.1⁻¹, z.2⁻¹), hinv1, hinv2, by
        cases ab1 <;> cases ab2 <;> simp [P1P1Same, P1Same, hz1, hz2]⟩

private lemma h4c2c_p1Same_symm {a b : Bool} {z w : ℂ} (h : P1Same a z b w) : P1Same b w a z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne.symm, inv_ne_zero hz, (inv_inv z).symm⟩

private lemma h4c2c_p1Same_trans {a b c : Bool} {z1 z2 z3 : ℂ}
    (h1 : P1Same a z1 b z2) (h2 : P1Same b z2 c z3) : P1Same a z1 c z3 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨h1ne, hz1, rfl⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨h2ne, _, rfl⟩
    · exact Or.inr ⟨h1ne, hz1, rfl⟩
    · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
      exact Or.inl ⟨hac, (inv_inv z1).symm⟩

private theorem h4c2c_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z w : ℂ × ℂ}
    (h : P1P1Same a1 b1 z a2 b2 w) : P1P1Same a2 b2 w a1 b1 z :=
  ⟨h4c2c_p1Same_symm h.1, h4c2c_p1Same_symm h.2⟩

private theorem h4c2c_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h1 : P1P1Same a1 b1 z1 a2 b2 z2) (h2 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 :=
  ⟨h4c2c_p1Same_trans h1.1 h2.1, h4c2c_p1Same_trans h1.2 h2.2⟩

private theorem h4c2c_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private theorem h4c2c_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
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

private theorem h4c2c_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  h4c2c_p1p1Same_p1p1Coord h1 h2

private theorem h4c2c_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ p1p1Coord σ τ q = q' :=
  h4c2c_p1p1Coord_of_same h

private lemma h4c2c_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4c2c_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4c2c_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

private theorem h4c2c_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι}
    (hj : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private lemma h4c2c_atlasIn_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {j k : ι} (hj : AtlasInChart O p j) (hk : AtlasInChart O p k) :
    atlasCoord phi p j ∈ O j k ∧ phi j k (atlasCoord phi p j) = atlasCoord phi p k := by
  have h1 := h4c2c_atlasSame_symm hAt ((h4c2c_atlasSame_coord hj) : AtlasSame O phi p (j, atlasCoord phi p j))
  exact h4c2c_atlasSame_trans hAt h1 (h4c2c_atlasSame_coord hk)

private lemma h4c2c_atlasMapsTo_coord {ι κ : Type}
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
  obtain ⟨p0, hSp, hp0V, hSq⟩ := hm
  have hS1 := h4c2c_atlasSame_trans hAt1 (h4c2c_atlasSame_symm hAt1 (h4c2c_atlasSame_coord hi)) hSp
  have hS2 := h4c2c_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hS1) hSq
  exact h4c2c_atlasSame_trans hAt2 hS2 (h4c2c_atlasSame_coord hj)

private theorem h4c2c_exists_left_inv_c2_p9 (T : (ℂ × ℂ) →L[ℂ] P9Pt)
    (hInj : Function.Injective T) :
    ∃ L : P9Pt →L[ℂ] ℂ × ℂ, ∀ v, L (T v) = v := by
  obtain ⟨L, hL⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hInj)
  exact ⟨L.toContinuousLinearMap, fun v => DFunLike.congr_fun hL v⟩

private theorem h4c2c_cle_of_inj_c2 (T : (ℂ × ℂ) →L[ℂ] ℂ × ℂ)
    (hInj : Function.Injective T) :
    ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), e.toContinuousLinearMap = T := by
  have hSurj : Function.Surjective T :=
    LinearMap.surjective_of_injective (f := T.toLinearMap) hInj
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj), rfl⟩

private theorem h4c2c_inf_pair (a b : ℕ → Bool) :
    ∃ (a1 b1 : Bool), Set.Infinite {n : ℕ | a n = a1 ∧ b n = b1} := by
  classical
  by_contra hall
  push Not at hall
  have huniv : (Set.univ : Set ℕ) = ⋃ p : Bool × Bool, {n : ℕ | a n = p.1 ∧ b n = p.2} := by
    ext n
    simp
  have hFinite : (⋃ p : Bool × Bool, {n : ℕ | a n = p.1 ∧ b n = p.2}).Finite :=
    Set.finite_iUnion (fun p : Bool × Bool => hall p.1 p.2)
  rw [← huniv] at hFinite
  exact Set.infinite_univ hFinite

private theorem h4c2c_inf_subseq {S : Set ℕ} (hS : S.Infinite) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ k, s k ∈ S := by
  classical
  let next : ℕ → ℕ := fun n => (hS.exists_gt n).choose
  have hnext (n : ℕ) : next n ∈ S ∧ n < next n := (hS.exists_gt n).choose_spec
  let s : ℕ → ℕ := fun k => Nat.rec (next 0) (fun _ n => next n) k
  refine ⟨s, strictMono_nat_of_lt_succ (fun n => (hnext (s n)).2), ?_⟩
  intro n
  cases n with
  | zero => exact (hnext 0).1
  | succ n => exact (hnext (s n)).1

private lemma h4c2c_sky_seq_patch_near {ι : Type}
    {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {Q : Bool → Bool → ℂ × ℂ → ι × P9Pt}
    (hAt : IsHoloAtlas 5 U O phi)
    (hCompat : IsSkyChartCompatible O phi Q)
    (hEmb : IsSkyEmbedding O phi Q)
    (hHol : ∀ a b, IsAtlasHolOn O phi Set.univ (fun z : ℂ × ℂ => Q a b z))
    {a0 b0 : Bool} {z0 : ℂ × ℂ} {j0 : ι} (hj0 : AtlasInChart O (Q a0 b0 z0) j0) :
    ∀ ε > 0, ∃ δ > 0, ∀ (a b : Bool) (z : ℂ × ℂ),
      AtlasInChart O (Q a b z) j0 →
      ‖atlasCoord phi (Q a b z) j0 - atlasCoord phi (Q a0 b0 z0) j0‖ < δ →
      ∃ w : ℂ × ℂ, ‖w - z0‖ < ε ∧ P1P1Same a b z a0 b0 w := by
  intro ε hε
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ a b : Bool, ∃ z : ℂ × ℂ,
      ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
      AtlasInChart O (Q a b z) j0 ∧
      ‖atlasCoord phi (Q a b z) j0 - atlasCoord phi (Q a0 b0 z0) j0‖ < (1 : ℝ) / (n + 1) ∧
      ∀ w : ℂ × ℂ, ‖w - z0‖ < ε → ¬ P1P1Same a b z a0 b0 w := by
    intro n
    obtain ⟨a, b, z, hIn, hdist, hnot⟩ := hno ((1 : ℝ) / (n + 1)) (by positivity)
    obtain ⟨a', b', z', hz1, hz2, hp1⟩ := h4c2c_p1p1_unit_rep a b z
    have hSame := hCompat a b z a' b' z' hp1
    have hIn' : AtlasInChart O (Q a' b' z') j0 :=
      (h4c2c_atlasSame_trans hAt (h4c2c_atlasSame_symm hAt hSame) (h4c2c_atlasSame_coord hIn)).1
    have hEqc : atlasCoord phi (Q a' b' z') j0 = atlasCoord phi (Q a b z) j0 :=
      (h4c2c_atlasSame_trans hAt (h4c2c_atlasSame_symm hAt hSame) (h4c2c_atlasSame_coord hIn)).2
    refine ⟨a', b', z', hz1, hz2, hIn', by rw [hEqc]; exact hdist, fun w hw hp =>
      hnot w hw (h4c2c_p1p1Same_trans hp1 hp)⟩
  choose a b z hz1 hz2 hIn hdist hnot using hseq
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hzK : ∀ n, z n ∈ K := fun n => ⟨by simpa using hz1 n, by simpa using hz2 n⟩
  obtain ⟨a1, b1, hInf⟩ := h4c2c_inf_pair a b
  obtain ⟨s, hs_mono, hs_mem⟩ := h4c2c_inf_subseq hInf
  obtain ⟨z1, _, ss, hφ_mono, hφ_tend⟩ := hKc.tendsto_subseq (fun k => hzK (s k))
  let idx : ℕ → ℕ := fun k => s (ss k)
  have hidx_mono : StrictMono idx := hs_mono.comp hφ_mono
  obtain ⟨j1, hj1_in, hj1_diff⟩ := hHol a1 b1 z1 trivial
  have hj1_at : AtlasInChart O (Q a1 b1 z1) j1 := hj1_in.self_of_nhds
  have hQ_eq : ∀ k, Q (a (idx k)) (b (idx k)) (z (idx k)) = Q a1 b1 (z (idx k)) := fun k => by
    rw [(hs_mem (ss k)).1, (hs_mem (ss k)).2]
  have hev_j1 : ∀ᶠ k in Filter.atTop, AtlasInChart O (Q a1 b1 (z (idx k))) j1 :=
    hφ_tend.eventually hj1_in
  have h_tend_j1 : Filter.Tendsto (fun k => atlasCoord phi (Q a1 b1 (z (idx k))) j1)
      Filter.atTop (𝓝 (atlasCoord phi (Q a1 b1 z1) j1)) :=
    hj1_diff.continuousAt.tendsto.comp hφ_tend
  have h_tend_j0 : Filter.Tendsto (fun k => atlasCoord phi (Q a1 b1 (z (idx k))) j0)
      Filter.atTop (𝓝 (atlasCoord phi (Q a0 b0 z0) j0)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk => ?_⟩
    have hk_le : N ≤ idx k := hk.trans (hidx_mono.id_le k)
    have h1 := hdist (idx k)
    rw [hQ_eq k] at h1
    have h2 : (1 : ℝ) / ((idx k : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_le 1)
    simpa only [dist_eq_norm] using lt_trans (lt_of_lt_of_le h1 h2) hN
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev_j1
  have hHaus : AtlasSame O phi (j1, atlasCoord phi (Q a1 b1 z1) j1)
      (j0, atlasCoord phi (Q a0 b0 z0) j0) := hAt.2.2.2.2.2.2.2 j1 j0
    (atlasCoord phi (Q a1 b1 z1) j1) ((hAt.2.1 j1 _).2 (hAt.2.2.2.2.1 _ _ hj1_at))
    (atlasCoord phi (Q a0 b0 z0) j0) ((hAt.2.1 j0 _).2 (hAt.2.2.2.2.1 _ _ hj0))
    ⟨fun k => atlasCoord phi (Q a1 b1 (z (idx (k + N0)))) j1,
     fun k => (h4c2c_atlasIn_overlap hAt (hN0 (k + N0) (Nat.le_add_left N0 k))
       (by rw [← hQ_eq]; exact hIn (idx (k + N0)))).1,
     h_tend_j1.comp (tendsto_add_atTop_nat N0),
     by
       have hEq : (fun k => phi j1 j0 (atlasCoord phi (Q a1 b1 (z (idx (k + N0)))) j1)) =
           fun k => atlasCoord phi (Q a1 b1 (z (idx (k + N0)))) j0 := funext fun k =>
         (h4c2c_atlasIn_overlap hAt (hN0 (k + N0) (Nat.le_add_left N0 k))
           (by rw [← hQ_eq]; exact hIn (idx (k + N0)))).2
       rw [hEq]; exact h_tend_j0.comp (tendsto_add_atTop_nat N0)⟩
  have hSame_lim : AtlasSame O phi (Q a1 b1 z1) (Q a0 b0 z0) :=
    h4c2c_atlasSame_trans hAt (h4c2c_atlasSame_coord hj1_at)
      (h4c2c_atlasSame_trans hAt hHaus (h4c2c_atlasSame_symm hAt (h4c2c_atlasSame_coord hj0)))
  have hp1_lim := hEmb.1 a1 b1 z1 a0 b0 z0 hSame_lim
  have ⟨hne1, hne2, hz0_eq⟩ := h4c2c_p1p1Same_eq_coord (σ := (a1, b1)) (τ := (a0, b0)) hp1_lim
  have hcont_p1 : ContinuousAt (p1p1Coord (a1, b1) (a0, b0)) z1 := by
    refine ContinuousAt.prodMk ?_ ?_
    · by_cases h1 : a1 = a0
      · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuousAt_fst
      · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuousAt_fst.inv₀ (hne1 h1)
    · by_cases h2 : b1 = b0
      · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuousAt_snd
      · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuousAt_snd.inv₀ (hne2 h2)
  have hev_ne1 : ∀ᶠ k in Filter.atTop, a1 ≠ a0 → (z (idx k)).1 ≠ 0 := by
    by_cases h1 : a1 = a0
    · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
    · filter_upwards [(continuous_fst.continuousAt.tendsto.comp hφ_tend).eventually
        (isOpen_ne.mem_nhds (hne1 h1))] with k hk _ using hk
  have hev_ne2 : ∀ᶠ k in Filter.atTop, b1 ≠ b0 → (z (idx k)).2 ≠ 0 := by
    by_cases h2 : b1 = b0
    · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
    · filter_upwards [(continuous_snd.continuousAt.tendsto.comp hφ_tend).eventually
        (isOpen_ne.mem_nhds (hne2 h2))] with k hk _ using hk
  have hev_ball : ∀ᶠ k in Filter.atTop, ‖p1p1Coord (a1, b1) (a0, b0) (z (idx k)) - z0‖ < ε := by
    have h1 := (hcont_p1.tendsto.comp hφ_tend).eventually
      (Metric.isOpen_ball.mem_nhds (show p1p1Coord (a1, b1) (a0, b0) z1 ∈ Metric.ball z0 ε from
        hz0_eq.symm ▸ Metric.mem_ball_self hε))
    filter_upwards [h1] with k hk
    simpa [dist_eq_norm] using hk
  obtain ⟨k, hk1, hk2, hkb⟩ := (hev_ne1.and (hev_ne2.and hev_ball)).exists
  have hp1_k : P1P1Same (a (idx k)) (b (idx k)) (z (idx k)) a0 b0
      (p1p1Coord (a1, b1) (a0, b0) (z (idx k))) := by
    rw [(hs_mem (ss k)).1, (hs_mem (ss k)).2]
    exact h4c2c_p1p1Same_coord (a1, b1) (a0, b0) (z (idx k)) hk1 hk2
  exact hnot (idx k) _ hkb hp1_k

private lemma h4c2c_comp_sky_surj (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {x2 : MPt} {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 C1.U C1.O C1.phi) (hAt2 : IsHoloAtlas 5 C2.U C2.O C2.phi)
    (hSky1 : IsSkyAt C1.O C1.phi C1.alpha C1.c C1.Q 0)
    (hSky2 : IsSkyAt C2.O C2.phi C2.alpha C2.c C2.Q x2)
    (hHol1 : ∀ a b, IsAtlasHolOn C1.O C1.phi Set.univ (fun z : ℂ × ℂ => C1.Q 0 a b z))
    (hHol2 : ∀ a b, IsAtlasHolOn C2.O C2.phi Set.univ (fun z : ℂ × ℂ => C2.Q x2 a b z))
    (hVsrc : IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z})
    (hVtgt : IsAtlasNbhd C2.U C2.O C2.phi h.Vtgt {q | ∃ ab1 ab2 z, q = C2.Q x2 ab1 ab2 z})
    (hf : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f)
    (hfInv : IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q ↔
      AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p)
    (hMapSky : ∀ ab1 ab2 z, ∃ a' b' z',
      AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q 0 ab1 ab2 z) (C2.Q x2 a' b' z')) :
    ∀ a' b' w, ∃ ab1 ab2 z,
      AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q 0 ab1 ab2 z) (C2.Q x2 a' b' w) := by
  let S : Bool → Bool → Set (ℂ × ℂ) := fun a' b' =>
    {w | ∃ ab1 ab2 z, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q 0 ab1 ab2 z) (C2.Q x2 a' b' w)}
  have hS_closed : ∀ a' b', IsClosed (S a' b') := by
    intro a' b'
    rw [← isSeqClosed_iff_isClosed]
    intro wn w hwn hwtend
    have hpre : ∀ n, ∃ a b : Bool, ∃ z : ℂ × ℂ, ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q 0 a b z) (C2.Q x2 a' b' (wn n)) := by
      intro n
      obtain ⟨a0, b0, z0, hm0⟩ := hwn n
      obtain ⟨a1, b1, z1, h1, h2, hp1⟩ := h4c2c_p1p1_unit_rep a0 b0 z0
      obtain ⟨p0, hSp, hp0V, hSq⟩ := hm0
      exact ⟨a1, b1, z1, h1, h2, ⟨p0, h4c2c_atlasSame_trans hAt1
        (hSky1.1 a1 b1 z1 a0 b0 z0 (h4c2c_p1p1Same_symm hp1)) hSp, hp0V, hSq⟩⟩
    choose a b z hz1 hz2 hm using hpre
    let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
    have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
    obtain ⟨a1, b1, hInf⟩ := h4c2c_inf_pair a b
    obtain ⟨s, hs_mono, hs_mem⟩ := h4c2c_inf_subseq hInf
    obtain ⟨z1, _, ss, hφ_mono, hφ_tend⟩ := hKc.tendsto_subseq (fun k => ⟨by simpa using hz1 (s k), by simpa using hz2 (s k)⟩)
    let idx : ℕ → ℕ := fun k => s (ss k)
    have hidx_tend : Filter.Tendsto (fun k => wn (idx k)) Filter.atTop (𝓝 w) :=
      hwtend.comp (hs_mono.comp hφ_mono).tendsto_atTop
    obtain ⟨⟨i0, y0⟩, hSp0, hy0V⟩ := hVsrc.2 _ ⟨a1, b1, z1, rfl⟩
    obtain ⟨i1, hi1_in, hi1_diff⟩ := hHol1 a1 b1 z1 trivial
    have hi0_at : AtlasInChart C1.O (C1.Q 0 a1 b1 z1) i0 := hSp0.1
    have hov_i : atlasCoord C1.phi (C1.Q 0 a1 b1 z1) i1 ∈ C1.O i1 i0 :=
      (h4c2c_atlasIn_overlap hAt1 hi1_in.self_of_nhds hi0_at).1
    have hi0_ev : ∀ᶠ k in Filter.atTop, AtlasInChart C1.O (C1.Q 0 a1 b1 (z (idx k))) i0 ∧
        atlasCoord C1.phi (C1.Q 0 a1 b1 (z (idx k))) i0 ∈ h.Vsrc i0 := by
      have hdiff_i0 : DifferentiableAt ℂ (fun z' => atlasCoord C1.phi (C1.Q 0 a1 b1 z') i0) z1 := by
        have hEq : (fun z' => atlasCoord C1.phi (C1.Q 0 a1 b1 z') i0) =ᶠ[𝓝 z1]
            (fun z' => C1.phi i1 i0 (atlasCoord C1.phi (C1.Q 0 a1 b1 z') i1)) := by
          filter_upwards [hi1_in, hi1_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)] with z' h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).2.symm
        exact (((hAt1.2.2.2.1 i1 i0).differentiableAt ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)).comp z1 hi1_diff).congr_of_eventuallyEq hEq
      have hin_i0 : ∀ᶠ z' in 𝓝 z1, AtlasInChart C1.O (C1.Q 0 a1 b1 z') i0 := by
        filter_upwards [hi1_in, hi1_diff.continuousAt.preimage_mem_nhds
          ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)] with z' h1 h2
        exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).1
      have hy0_eq : atlasCoord C1.phi (C1.Q 0 a1 b1 z1) i0 = y0 := hSp0.2
      exact hφ_tend.eventually (hin_i0.and (hdiff_i0.continuousAt.preimage_mem_nhds
        ((hVsrc.1 i0).1.mem_nhds (by rw [hy0_eq]; exact hy0V))))
    have htend_y : Filter.Tendsto (fun k => atlasCoord C1.phi (C1.Q 0 a1 b1 (z (idx k))) i0)
        Filter.atTop (𝓝 y0) := by
      have hdiff_i0 : DifferentiableAt ℂ (fun z' => atlasCoord C1.phi (C1.Q 0 a1 b1 z') i0) z1 := by
        have hEq : (fun z' => atlasCoord C1.phi (C1.Q 0 a1 b1 z') i0) =ᶠ[𝓝 z1]
            (fun z' => C1.phi i1 i0 (atlasCoord C1.phi (C1.Q 0 a1 b1 z') i1)) := by
          filter_upwards [hi1_in, hi1_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)] with z' h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).2.symm
        exact (((hAt1.2.2.2.1 i1 i0).differentiableAt ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)).comp z1 hi1_diff).congr_of_eventuallyEq hEq
      have hy0_eq : atlasCoord C1.phi (C1.Q 0 a1 b1 z1) i0 = y0 := hSp0.2
      rw [← hy0_eq]
      exact hdiff_i0.continuousAt.tendsto.comp
        (show Tendsto (fun k => z (idx k)) atTop (𝓝 z1) from hφ_tend)
    obtain ⟨j1, hj1_in, hj1_diff⟩ := hf.2 (i0, y0) hy0V
    obtain ⟨j2, hj2_in, hj2_diff⟩ := hHol2 a' b' w trivial
    have hev_all : ∀ᶠ k in Filter.atTop,
        AtlasInChart C1.O (C1.Q 0 a1 b1 (z (idx k))) i0 ∧
        atlasCoord C1.phi (C1.Q 0 a1 b1 (z (idx k))) i0 ∈ h.Vsrc i0 ∧
        AtlasInChart C2.O (h.f (i0, atlasCoord C1.phi (C1.Q 0 a1 b1 (z (idx k))) i0)) j1 ∧
        AtlasInChart C2.O (C2.Q x2 a' b' (wn (idx k))) j2 :=
      by
        filter_upwards [hi0_ev, htend_y.eventually hj1_in, hidx_tend.eventually hj2_in] with k hk₀ hk₁ hk₂
        exact ⟨hk₀.1, hk₀.2, hk₁, hk₂⟩
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev_all
    have hHaus : AtlasSame C2.O C2.phi (j1, atlasCoord C2.phi (h.f (i0, y0)) j1)
        (j2, atlasCoord C2.phi (C2.Q x2 a' b' w) j2) := hAt2.2.2.2.2.2.2.2 j1 j2
      (atlasCoord C2.phi (h.f (i0, y0)) j1) ((hAt2.2.1 j1 _).2 (hAt2.2.2.2.2.1 _ _ hj1_in.self_of_nhds))
      (atlasCoord C2.phi (C2.Q x2 a' b' w) j2) ((hAt2.2.1 j2 _).2 (hAt2.2.2.2.2.1 _ _ hj2_in.self_of_nhds))
      ⟨fun k => atlasCoord C2.phi (h.f (i0, atlasCoord C1.phi (C1.Q 0 a1 b1 (z (idx (k + N0)))) i0)) j1,
       fun k => by
         have ⟨hk1, hk2, hk3, hk4⟩ := hN0 (k + N0) (Nat.le_add_left N0 k)
         have hmk := hm (idx (k + N0))
         rw [(hs_mem (ss (k + N0))).1, (hs_mem (ss (k + N0))).2] at hmk
         have hc := h4c2c_atlasMapsTo_coord hAt1 hAt2 hf hk1 hk2 hk4 hmk
         exact (h4c2c_atlasIn_overlap hAt2 hk3 hc.1).1,
       (hj1_diff.continuousAt.tendsto.comp htend_y).comp (tendsto_add_atTop_nat N0),
       by
         have hEq : (fun k => C2.phi j1 j2 (atlasCoord C2.phi
             (h.f (i0, atlasCoord C1.phi (C1.Q 0 a1 b1 (z (idx (k + N0)))) i0)) j1)) =
             fun k => atlasCoord C2.phi (C2.Q x2 a' b' (wn (idx (k + N0)))) j2 := funext fun k => by
           have ⟨hk1, hk2, hk3, hk4⟩ := hN0 (k + N0) (Nat.le_add_left N0 k)
           have hmk := hm (idx (k + N0))
           rw [(hs_mem (ss (k + N0))).1, (hs_mem (ss (k + N0))).2] at hmk
           have hc := h4c2c_atlasMapsTo_coord hAt1 hAt2 hf hk1 hk2 hk4 hmk
           exact ((h4c2c_atlasIn_overlap hAt2 hk3 hc.1).2).trans hc.2
         rw [hEq]; exact (hj2_diff.continuousAt.tendsto.comp hidx_tend).comp (tendsto_add_atTop_nat N0)⟩
    have hSame_f : AtlasSame C2.O C2.phi (h.f (i0, y0)) (C2.Q x2 a' b' w) :=
      h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_coord hj1_in.self_of_nhds)
        (h4c2c_atlasSame_trans hAt2 hHaus (h4c2c_atlasSame_symm hAt2 (h4c2c_atlasSame_coord hj2_in.self_of_nhds)))
    exact ⟨a1, b1, z1, ⟨(i0, y0), hSp0, hy0V, hSame_f⟩⟩
  have hS_open : ∀ a' b', IsOpen (S a' b') := by
    intro a' b'
    rw [Metric.isOpen_iff]
    intro w0 ⟨a0, b0, z0, hm0⟩
    obtain ⟨⟨i0, y0⟩, hSp0, hy0V, hSq0⟩ := hm0
    obtain ⟨j0, hj0_in, hj0_diff⟩ := hHol2 a' b' w0 trivial
    have hj0_at := hj0_in.self_of_nhds
    have hfj0_at : AtlasInChart C2.O (h.f (i0, y0)) j0 :=
      (h4c2c_atlasSame_trans hAt2 hSq0 (h4c2c_atlasSame_coord hj0_at)).1
    have hfj0_coord : atlasCoord C2.phi (h.f (i0, y0)) j0 = atlasCoord C2.phi (C2.Q x2 a' b' w0) j0 :=
      (h4c2c_atlasSame_trans hAt2 hSq0 (h4c2c_atlasSame_coord hj0_at)).2
    -- Local differentiability of Q1 in chart i0 and h.f in chart j0
    obtain ⟨i1, hi1_in, hi1_diff⟩ := hHol1 a0 b0 z0 trivial
    have hov_i := (h4c2c_atlasIn_overlap hAt1 hi1_in.self_of_nhds hSp0.1).1
    have hQ1_in_ev : ∀ᶠ z in 𝓝 z0, AtlasInChart C1.O (C1.Q 0 a0 b0 z) i0 := by
      filter_upwards [hi1_in, hi1_diff.continuousAt.preimage_mem_nhds
        ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)] with z h1 h2
      exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).1
    let Q1c : ℂ × ℂ → P9Pt := fun z => atlasCoord C1.phi (C1.Q 0 a0 b0 z) i0
    have hQ1c_diff : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ Q1c z := by
      have hO_z := (hi1_diff.continuousAt.preimage_mem_nhds ((hAt1.2.1 i1 i0).1.mem_nhds hov_i))
      have hopen_hol : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ (fun z' => atlasCoord C1.phi (C1.Q 0 a0 b0 z') i1) z := by
        have hopen1 : IsOpen {z : ℂ × ℂ | AtlasInChart C1.O (C1.Q 0 a0 b0 z) i1} := by
          rw [Metric.isOpen_iff]; intro z hz
          obtain ⟨i2, hi2_in, hi2_diff⟩ := hHol1 a0 b0 z trivial
          have hov2 := (h4c2c_atlasIn_overlap hAt1 hi2_in.self_of_nhds hz).1
          obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
            (hi2_in.and (hi2_diff.continuousAt.preimage_mem_nhds ((hAt1.2.1 i2 i1).1.mem_nhds hov2)))
          exact ⟨r, hr, fun z' hz' => let ⟨h1, h2⟩ := hsub (Metric.mem_ball.mp hz');
            (hAt1.2.2.2.2.2.2.1 _ i2 i1 _ h1 h2).1⟩
        filter_upwards [hopen1.mem_nhds hi1_in.self_of_nhds] with z hz
        obtain ⟨i2, hi2_in, hi2_diff⟩ := hHol1 a0 b0 z trivial
        have hov2 := (h4c2c_atlasIn_overlap hAt1 hi2_in.self_of_nhds hz).1
        have hEq : (fun z' => atlasCoord C1.phi (C1.Q 0 a0 b0 z') i1) =ᶠ[𝓝 z]
            (fun z' => C1.phi i2 i1 (atlasCoord C1.phi (C1.Q 0 a0 b0 z') i2)) := by
          filter_upwards [hi2_in, hi2_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i2 i1).1.mem_nhds hov2)] with z' h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i2 i1 _ h1 h2).2.symm
        exact (((hAt1.2.2.2.1 i2 i1).differentiableAt ((hAt1.2.1 i2 i1).1.mem_nhds hov2)).comp z hi2_diff).congr_of_eventuallyEq hEq
      filter_upwards [hi1_in, hO_z, hopen_hol] with z hz1 hz2 hdz
      have hEq : Q1c =ᶠ[𝓝 z] (fun z' => C1.phi i1 i0 (atlasCoord C1.phi (C1.Q 0 a0 b0 z') i1)) := by
        have hnh1 : ∀ᶠ z' in 𝓝 z, AtlasInChart C1.O (C1.Q 0 a0 b0 z') i1 := by
          obtain ⟨i2, hi2_in, hi2_diff⟩ := hHol1 a0 b0 z trivial
          have hov2 := (h4c2c_atlasIn_overlap hAt1 hi2_in.self_of_nhds hz1).1
          filter_upwards [hi2_in, hi2_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i2 i1).1.mem_nhds hov2)] with z' h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i2 i1 _ h1 h2).1
        filter_upwards [hnh1, hdz.continuousAt.preimage_mem_nhds ((hAt1.2.1 i1 i0).1.mem_nhds hz2)] with z' h1 h2
        exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).2.symm
      exact (((hAt1.2.2.2.1 i1 i0).differentiableAt ((hAt1.2.1 i1 i0).1.mem_nhds hz2)).comp z hdz).congr_of_eventuallyEq hEq
    -- Local differentiability of E : w ↦ atlasCoord C2.phi (C2.Q x2 a' b' w) j0 near w0
    let E : ℂ × ℂ → P9Pt := fun w => atlasCoord C2.phi (C2.Q x2 a' b' w) j0
    have hE_diff_nhds : ∀ᶠ w in 𝓝 w0, DifferentiableAt ℂ E w := by
      have hopenE : IsOpen {w : ℂ × ℂ | AtlasInChart C2.O (C2.Q x2 a' b' w) j0} := by
        rw [Metric.isOpen_iff]; intro w hw
        obtain ⟨j1, hj1_in, hj1_diff⟩ := hHol2 a' b' w trivial
        have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hw).1
        obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
          (hj1_in.and (hj1_diff.continuousAt.preimage_mem_nhds ((hAt2.2.1 j1 j0).1.mem_nhds hov1)))
        exact ⟨r, hr, fun w' hw' => let ⟨h1, h2⟩ := hsub (Metric.mem_ball.mp hw');
          (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h1 h2).1⟩
      filter_upwards [hopenE.mem_nhds hj0_at] with w hw
      obtain ⟨j1, hj1_in, hj1_diff⟩ := hHol2 a' b' w trivial
      have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hw).1
      have hEq : E =ᶠ[𝓝 w] (fun w' => C2.phi j1 j0 (atlasCoord C2.phi (C2.Q x2 a' b' w') j1)) := by
        filter_upwards [hj1_in, hj1_diff.continuousAt.preimage_mem_nhds
          ((hAt2.2.1 j1 j0).1.mem_nhds hov1)] with w' h1 h2
        exact (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h1 h2).2.symm
      exact (((hAt2.2.2.2.1 j1 j0).differentiableAt ((hAt2.2.1 j1 j0).1.mem_nhds hov1)).comp w hj1_diff).congr_of_eventuallyEq hEq
    -- Local differentiability of F : y ↦ atlasCoord C2.phi (h.f (i0, y)) j0 near y0 and injectivity of fderiv F y0
    let F : P9Pt → P9Pt := fun y => atlasCoord C2.phi (h.f (i0, y)) j0
    have hF_in_ev : ∀ᶠ y in 𝓝 y0, y ∈ h.Vsrc i0 ∧ AtlasInChart C2.O (h.f (i0, y)) j0 := by
      obtain ⟨j1, hj1_in, hj1_diff⟩ := hf.2 (i0, y0) hy0V
      have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hfj0_at).1
      filter_upwards [(hVsrc.1 i0).1.mem_nhds hy0V, hj1_in,
        hj1_diff.continuousAt.preimage_mem_nhds ((hAt2.2.1 j1 j0).1.mem_nhds hov1)] with y h1 h2 h3
      exact ⟨h1, (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h2 h3).1⟩
    have hF_diff_nhds : ∀ᶠ y in 𝓝 y0, DifferentiableAt ℂ F y := by
      have hopenF : IsOpen {y | y ∈ h.Vsrc i0 ∧ AtlasInChart C2.O (h.f (i0, y)) j0} := by
        rw [Metric.isOpen_iff]; intro y ⟨hyV, hyj⟩
        obtain ⟨j1, hj1_in, hj1_diff⟩ := hf.2 (i0, y) hyV
        have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hyj).1
        have hVsrc_ev : ∀ᶠ y' in 𝓝 y, y' ∈ h.Vsrc i0 := (hVsrc.1 i0).1.mem_nhds hyV
        obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
          (hVsrc_ev.and (hj1_in.and
            (hj1_diff.continuousAt.preimage_mem_nhds ((hAt2.2.1 j1 j0).1.mem_nhds hov1))))
        exact ⟨r, hr, fun y' hy' => let ⟨h1, h2, h3⟩ := hsub (Metric.mem_ball.mp hy');
          ⟨h1, (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h2 h3).1⟩⟩
      filter_upwards [hopenF.mem_nhds ⟨hy0V, hfj0_at⟩] with y ⟨hyV, hyj⟩
      obtain ⟨j1, hj1_in, hj1_diff⟩ := hf.2 (i0, y) hyV
      have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hyj).1
      have hEq : F =ᶠ[𝓝 y] (fun y' => C2.phi j1 j0 (atlasCoord C2.phi (h.f (i0, y')) j1)) := by
        filter_upwards [hj1_in, hj1_diff.continuousAt.preimage_mem_nhds
          ((hAt2.2.1 j1 j0).1.mem_nhds hov1)] with y' h1 h2
        exact (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h1 h2).2.symm
      exact (((hAt2.2.2.2.1 j1 j0).differentiableAt ((hAt2.2.1 j1 j0).1.mem_nhds hov1)).comp y hj1_diff).congr_of_eventuallyEq hEq
    -- Left-inverse of fderiv F y0 via h.fInv
    have hF_inj : Function.Injective (fderiv ℂ F y0) := by
      obtain ⟨⟨k0, u0⟩, hSk0, hu0V⟩ := hVtgt.2 _ ⟨a', b', w0, rfl⟩
      have hm_inv := (hbij (i0, y0) (k0, u0)).mp
        ⟨(i0, y0), h4c2c_atlasSame_refl hAt1 ((hVsrc.1 i0).2 hy0V), hy0V,
         h4c2c_atlasSame_trans hAt2 hSq0 hSk0⟩
      have hk0_at : AtlasInChart C2.O (h.f (i0, y0)) k0 :=
        (h4c2c_atlasSame_trans hAt2 hSq0 hSk0).1
      have hu0_eq : atlasCoord C2.phi (k0, u0) k0 = u0 :=
        (hAt2.2.2.1 k0).2 u0 ((hVtgt.1 k0).2 hu0V)
      have hInv_at : AtlasInChart C1.O (h.fInv (k0, u0)) i0 := by
        have h := h4c2c_atlasMapsTo_coord hAt2 hAt1 hfInv
          (h4c2c_atlasSame_refl hAt2 ((hVtgt.1 k0).2 hu0V)).1
          (show atlasCoord C2.phi (k0, u0) k0 ∈ h.Vtgt k0 from hu0_eq.symm ▸ hu0V)
          (h4c2c_atlasSame_refl hAt1 ((hVsrc.1 i0).2 hy0V)).1 hm_inv
        simpa only [hu0_eq] using h.1
      obtain ⟨i2, hi2_in, hi2_diff⟩ := hfInv.2 (k0, u0) hu0V
      have hov2 := (h4c2c_atlasIn_overlap hAt1 hi2_in.self_of_nhds hInv_at).1
      have hFInv_diff : DifferentiableAt ℂ (fun u => atlasCoord C1.phi (h.fInv (k0, u)) i0) u0 := by
        have hEq : (fun u => atlasCoord C1.phi (h.fInv (k0, u)) i0) =ᶠ[𝓝 u0]
            (fun u => C1.phi i2 i0 (atlasCoord C1.phi (h.fInv (k0, u)) i2)) := by
          filter_upwards [hi2_in, hi2_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i2 i0).1.mem_nhds hov2)] with u h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i2 i0 _ h1 h2).2.symm
        exact (((hAt1.2.2.2.1 i2 i0).differentiableAt ((hAt1.2.1 i2 i0).1.mem_nhds hov2)).comp u0 hi2_diff).congr_of_eventuallyEq hEq
      have hov_jk := (h4c2c_atlasIn_overlap hAt2 hfj0_at hk0_at).1
      have hphi_eq : C2.phi j0 k0 (F y0) = u0 := by
        have h1 := (h4c2c_atlasIn_overlap hAt2 hfj0_at hk0_at).2
        have h2 : atlasCoord C2.phi (h.f (i0, y0)) k0 = u0 := (h4c2c_atlasSame_trans hAt2 hSq0 hSk0).2
        exact h1.trans h2
      let Hinv : P9Pt → P9Pt := fun u => atlasCoord C1.phi (h.fInv (k0, C2.phi j0 k0 u)) i0
      have hHinv_diff : DifferentiableAt ℂ Hinv (F y0) := by
        have hd1 : DifferentiableAt ℂ (C2.phi j0 k0) (F y0) :=
          (hAt2.2.2.2.1 j0 k0).differentiableAt ((hAt2.2.1 j0 k0).1.mem_nhds hov_jk)
        have hd2 : DifferentiableAt ℂ (fun u => atlasCoord C1.phi (h.fInv (k0, u)) i0) (C2.phi j0 k0 (F y0)) := by
          rw [hphi_eq]; exact hFInv_diff
        exact hd2.comp (F y0) hd1
      have hcomp_id : (fun y => Hinv (F y)) =ᶠ[𝓝 y0] id := by
        have hcontF := hF_diff_nhds.self_of_nhds.continuousAt
        have hcontPhi : ContinuousAt (C2.phi j0 k0) (F y0) :=
          ((hAt2.2.2.2.1 j0 k0).differentiableAt ((hAt2.2.1 j0 k0).1.mem_nhds hov_jk)).continuousAt
        have hCoeffV : C2.phi j0 k0 (F y0) ∈ h.Vtgt k0 := hphi_eq.symm ▸ hu0V
        filter_upwards [hF_in_ev,
          hcontF.preimage_mem_nhds ((hAt2.2.1 j0 k0).1.mem_nhds hov_jk),
          (hcontPhi.comp hcontF).preimage_mem_nhds ((hVtgt.1 k0).1.mem_nhds hCoeffV)] with y ⟨hyV, hyj⟩ hyjk hykV
        have hSjk : AtlasSame C2.O C2.phi (h.f (i0, y)) (k0, C2.phi j0 k0 (F y)) :=
          h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_coord hyj) (h4c2c_atlasSame_coord hyjk)
        have hmi := (hbij (i0, y) (k0, C2.phi j0 k0 (F y))).mp
          ⟨(i0, y), h4c2c_atlasSame_refl hAt1 ((hVsrc.1 i0).2 hyV), hyV, hSjk⟩
        have h1 : atlasCoord C1.phi (i0, y) i0 = y := (hAt1.2.2.1 i0).2 y ((hVsrc.1 i0).2 hyV)
        have h2 : atlasCoord C2.phi (k0, C2.phi j0 k0 (F y)) k0 = C2.phi j0 k0 (F y) :=
          (hAt2.2.2.1 k0).2 _ ((hVtgt.1 k0).2 hykV)
        have hcr := h4c2c_atlasMapsTo_coord hAt2 hAt1 hfInv
          (h4c2c_atlasSame_refl hAt2 ((hVtgt.1 k0).2 hykV)).1
          (h2.symm ▸ hykV) (h4c2c_atlasSame_refl hAt1 ((hVsrc.1 i0).2 hyV)).1 hmi
        simpa [Hinv, h1, h2] using hcr.2
      have hderiv := (hHinv_diff.hasFDerivAt.comp y0 hF_diff_nhds.self_of_nhds.hasFDerivAt).congr_of_eventuallyEq hcomp_id.symm
      have hEqd := hderiv.unique (hasFDerivAt_id y0)
      intro v1 v2 hv
      have h1 := congrArg (fun L => L v1) hEqd
      have h2 := congrArg (fun L => L v2) hEqd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
    -- Build analytic local left inverse ψInv of L ∘ E near w0
    obtain ⟨L, hL⟩ := h4c2c_exists_left_inv_c2_p9 (fderiv ℂ E w0) (hSky2.2.1.2 a' b' w0 j0 hj0_at)
    let ψ : ℂ × ℂ → ℂ × ℂ := fun w => L (E w)
    have hψ_an : AnalyticAt ℂ ψ w0 := by
      obtain ⟨rE, hrE, hsubE⟩ := Metric.eventually_nhds_iff.mp hE_diff_nhds
      have hE_an : AnalyticOnNhd ℂ E (Metric.ball w0 rE) :=
        hC2a.1.2.1 (ℂ × ℂ) 5 (Metric.ball w0 rE) E Metric.isOpen_ball
          (fun w hw => (hsubE (Metric.mem_ball.mp hw)).differentiableWithinAt)
      exact (L.analyticAt (E w0)).comp (hE_an w0 (Metric.mem_ball_self hrE))
    have hψ_fderiv : HasStrictFDerivAt ψ (ContinuousLinearMap.id ℂ (ℂ × ℂ)) w0 := by
      have hfd : HasFDerivAt ψ (ContinuousLinearMap.id ℂ (ℂ × ℂ)) w0 := by
        have h1 := L.hasFDerivAt.comp w0 hE_diff_nhds.self_of_nhds.hasFDerivAt
        have hEqL : L.comp (fderiv ℂ E w0) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
          exact ContinuousLinearMap.ext fun v => hL v
        rwa [hEqL] at h1
      have hsf := hψ_an.hasStrictFDerivAt
      exact hsf.congr_fderiv (hsf.hasFDerivAt.unique hfd)
    have hψ_eq : HasStrictFDerivAt ψ
        ((ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) w0 := hψ_fderiv
    let eψ := hψ_eq.toOpenPartialHomeomorph ψ
    have heψ_mem : w0 ∈ eψ.source := hψ_eq.mem_toOpenPartialHomeomorph_source
    obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp eψ.open_source w0 heψ_mem
    obtain ⟨δ, hδ, hnear⟩ := h4c2c_sky_seq_patch_near hAt2 hSky2.1 hSky2.2.1 hHol2 hj0_at ε hε
    -- G(z) = F(Q1c(z)) lands on C2.Q x2 near E(w0), so w_fn(z) = eψ.symm (L (G z)) obeys E(w_fn z) = G z
    let G : ℂ × ℂ → P9Pt := fun z => F (Q1c z)
    have hQ1c_z0 : Q1c z0 = y0 := hSp0.2
    have hG_z0 : G z0 = E w0 := by
      change F (Q1c z0) = E w0
      rw [hQ1c_z0]
      exact hfj0_coord
    have hG_an : AnalyticAt ℂ G z0 := by
      have hQ1_an : AnalyticAt ℂ Q1c z0 := by
        obtain ⟨r1, hr1, hsub1⟩ := Metric.eventually_nhds_iff.mp hQ1c_diff
        exact (hC2a.1.2.1 (ℂ × ℂ) 5 (Metric.ball z0 r1) Q1c Metric.isOpen_ball
          (fun z hz => (hsub1 (Metric.mem_ball.mp hz)).differentiableWithinAt)) z0 (Metric.mem_ball_self hr1)
      have hF_an : AnalyticAt ℂ F y0 := by
        obtain ⟨rF, hrF, hsubF⟩ := Metric.eventually_nhds_iff.mp hF_diff_nhds
        exact (hC2a.1.2.1 P9Pt 5 (Metric.ball y0 rF) F Metric.isOpen_ball
          (fun y hy => (hsubF (Metric.mem_ball.mp hy)).differentiableWithinAt)) y0 (Metric.mem_ball_self hrF)
      have hy0_eq : Q1c z0 = y0 := hSp0.2
      exact (by rw [hy0_eq]; exact hF_an : AnalyticAt ℂ F (Q1c z0)).comp hQ1_an
    let w_fn : ℂ × ℂ → ℂ × ℂ := fun z => eψ.symm (L (G z))
    have hw_z0 : w_fn z0 = w0 := by
      dsimp only [w_fn]; rw [hG_z0]; exact eψ.left_inv heψ_mem
    have hLG_ev : ∀ᶠ z in 𝓝 z0, AtlasInChart C1.O (C1.Q 0 a0 b0 z) i0 ∧
        Q1c z ∈ h.Vsrc i0 ∧ AtlasInChart C2.O (h.f (i0, Q1c z)) j0 ∧
        ‖G z - E w0‖ < δ := by
      have hQ1_cont := hQ1c_diff.self_of_nhds.continuousAt
      have hF_ev : ∀ᶠ y in 𝓝 (Q1c z0), y ∈ h.Vsrc i0 ∧ AtlasInChart C2.O (h.f (i0, y)) j0 :=
        hQ1c_z0.symm ▸ hF_in_ev
      have hF_ev_z := hQ1_cont.eventually hF_ev
      have hG_dist := hG_an.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds
          (show G z0 ∈ Metric.ball (E w0) δ from hG_z0.symm ▸ Metric.mem_ball_self hδ))
      filter_upwards [hQ1_in_ev, hF_ev_z, hG_dist] with z h1 h2 h3
      exact ⟨h1, h2.1, h2.2, by simpa [dist_eq_norm] using h3⟩
    have hE_wfn_ev : ∀ᶠ z in 𝓝 z0, E (w_fn z) = G z ∧
        AtlasInChart C2.O (C2.Q x2 a' b' (w_fn z)) j0 ∧
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q 0 a0 b0 z) (C2.Q x2 a' b' (w_fn z)) := by
      filter_upwards [hLG_ev] with z ⟨hzIn, hzV, hfzj, hdist⟩
      obtain ⟨a1, b1, w1, hm1⟩ := hMapSky a0 b0 z
      have hS_f1 : AtlasSame C2.O C2.phi (h.f (i0, Q1c z)) (C2.Q x2 a1 b1 w1) := by
        obtain ⟨p0, hSp, hp0V, hSq⟩ := hm1
        have hS1 := h4c2c_atlasSame_trans hAt1 (h4c2c_atlasSame_symm hAt1 (h4c2c_atlasSame_coord hzIn)) hSp
        exact h4c2c_atlasSame_trans hAt2 (hf.1 _ _ hzV hp0V hS1) hSq
      have hw1_j0 : AtlasInChart C2.O (C2.Q x2 a1 b1 w1) j0 :=
        (h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hS_f1) (h4c2c_atlasSame_coord hfzj)).1
      have hw1_eq : atlasCoord C2.phi (C2.Q x2 a1 b1 w1) j0 = G z :=
        (h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hS_f1) (h4c2c_atlasSame_coord hfzj)).2
      obtain ⟨w2, hw2_ball, hp1_w2⟩ := hnear a1 b1 w1 hw1_j0 (by rw [hw1_eq]; exact hdist)
      have hS_w12 := hSky2.1 a1 b1 w1 a' b' w2 hp1_w2
      have hw2_j0 : AtlasInChart C2.O (C2.Q x2 a' b' w2) j0 :=
        (h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hS_w12) (h4c2c_atlasSame_coord hw1_j0)).1
      have hEw2 : E w2 = G z :=
        ((h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hS_w12) (h4c2c_atlasSame_coord hw1_j0)).2).trans hw1_eq
      have hw2_eq : w_fn z = w2 := by
        dsimp only [w_fn]; rw [← hEw2]
        exact eψ.left_inv (hball_ε (by simpa [dist_eq_norm] using hw2_ball))
      rw [hw2_eq]
      exact ⟨hEw2, hw2_j0, ⟨(i0, Q1c z), (h4c2c_atlasSame_coord hzIn), hzV, h4c2c_atlasSame_trans hAt2 hS_f1 hS_w12⟩⟩
    -- w_fn has strict invertible fderiv at z0, hence maps a neighborhood of z0 onto a neighborhood of w0
    have heψ_inv_sf : HasStrictFDerivAt eψ.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (ψ w0) :=
      hψ_eq.to_localInverse
    have hLG_sf : HasStrictFDerivAt (fun z => L (G z)) (L.comp (fderiv ℂ G z0)) z0 := by
      have h1 := ((L.analyticAt (G z0)).comp hG_an).hasStrictFDerivAt
      have h2 := L.hasFDerivAt.comp z0 hG_an.differentiableAt.hasFDerivAt
      exact h1.congr_fderiv (h1.hasFDerivAt.unique h2)
    have hwfn_sf : HasStrictFDerivAt w_fn (L.comp (fderiv ℂ G z0)) z0 := by
      have hout : HasStrictFDerivAt eψ.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (L (G z0)) :=
        (show ψ w0 = L (G z0) from congrArg L hG_z0.symm) ▸ heψ_inv_sf
      exact (hout.comp z0 hLG_sf).congr_fderiv (ContinuousLinearMap.id_comp _)
    have hwfn_inj : Function.Injective (L.comp (fderiv ℂ G z0)) := by
      have hout : HasFDerivAt E (fderiv ℂ E w0) (w_fn z0) :=
        hw_z0.symm ▸ hE_diff_nhds.self_of_nhds.hasFDerivAt
      have hG_eq : G =ᶠ[𝓝 z0] E ∘ w_fn :=
        hE_wfn_ev.mono fun _ hz => hz.1.symm
      have hcomp := (hout.comp z0 hwfn_sf.hasFDerivAt).congr_of_eventuallyEq hG_eq
      have hEq1 : (fderiv ℂ E w0).comp (L.comp (fderiv ℂ G z0)) = fderiv ℂ G z0 :=
        hcomp.unique hG_an.differentiableAt.hasFDerivAt
      have hG_fd : fderiv ℂ G z0 = (fderiv ℂ F y0).comp (fderiv ℂ Q1c z0) := by
        have h1 := (by rw [hQ1c_z0]; exact hF_diff_nhds.self_of_nhds.hasFDerivAt :
          HasFDerivAt F (fderiv ℂ F y0) (Q1c z0)).comp z0 hQ1c_diff.self_of_nhds.hasFDerivAt
        exact h1.fderiv
      have hG_inj : Function.Injective (fderiv ℂ G z0) := by
        rw [hG_fd]; exact hF_inj.comp (hSky1.2.1.2 a0 b0 z0 i0 hSp0.1)
      intro v1 v2 hv
      apply hG_inj
      rw [← hEq1]; simp only [ContinuousLinearMap.comp_apply, hv]
    obtain ⟨ew, hew⟩ := h4c2c_cle_of_inj_c2 (L.comp (fderiv ℂ G z0)) hwfn_inj
    have hwfn_sf' : HasStrictFDerivAt w_fn (ew : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) z0 := by rwa [hew]
    let Hw := hwfn_sf'.toOpenPartialHomeomorph w_fn
    have hHw_mem : z0 ∈ Hw.source := hwfn_sf'.mem_toOpenPartialHomeomorph_source
    have hHw_tgt : w0 ∈ Hw.target := by
      rw [← hw_z0]; exact Hw.map_source hHw_mem
    have hHw_pre : Hw.symm w0 = z0 := by
      rw [← hw_z0]
      exact Hw.left_inv hHw_mem
    have hHw_ev := (Hw.continuousAt_symm hHw_tgt).eventually (hHw_pre.symm ▸ hE_wfn_ev)
    have hTgt_ev : ∀ᶠ w in 𝓝 w0, w ∈ Hw.target := Hw.open_target.mem_nhds hHw_tgt
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp (hTgt_ev.and hHw_ev)
    refine ⟨r, hr, fun w hw => ?_⟩
    have ⟨hwt, hEw⟩ := hsub (Metric.mem_ball.mp hw)
    have hww : w_fn (Hw.symm w) = w := Hw.right_inv hwt
    rw [hww] at hEw
    exact ⟨a0, b0, Hw.symm w, hEw.2.2⟩
  -- Clopen in connected ℂ × ℂ, nonempty in one patch, spreads to all 4 patches via (1, 1)
  have hS_dich : ∀ a' b', S a' b' = ∅ ∨ S a' b' = Set.univ := fun a' b' =>
    isClopen_iff.mp ⟨hS_closed a' b', hS_open a' b'⟩
  obtain ⟨a0', b0', z0', hm0'⟩ := hMapSky false false (0, 0)
  have hS0 : S a0' b0' = Set.univ :=
    (hS_dich a0' b0').resolve_left (Set.nonempty_iff_ne_empty.mp ⟨z0', false, false, (0, 0), hm0'⟩)
  have h11_0 : ((1 : ℂ), (1 : ℂ)) ∈ S a0' b0' := by rw [hS0]; trivial
  obtain ⟨ab1_0, ab2_0, z1_0, hm11⟩ := h11_0
  intro a' b' w
  have h11_ab : ((1 : ℂ), (1 : ℂ)) ∈ S a' b' := by
    refine ⟨ab1_0, ab2_0, z1_0, ?_⟩
    obtain ⟨p0, hSp, hp0V, hSq⟩ := hm11
    have hp1 : P1P1Same a0' b0' (1, 1) a' b' (1, 1) := by
      cases a0' <;> cases a' <;> cases b0' <;> cases b' <;> simp [P1P1Same, P1Same]
    exact ⟨p0, hSp, hp0V, h4c2c_atlasSame_trans hAt2 hSq (hSky2.1 a0' b0' (1, 1) a' b' (1, 1) hp1)⟩
  have hSab : S a' b' = Set.univ :=
    (hS_dich a' b').resolve_left (Set.nonempty_iff_ne_empty.mp ⟨(1, 1), h11_ab⟩)
  have hw_mem : w ∈ S a' b' := by rw [hSab]; trivial
  exact hw_mem

private theorem h4c2c_localSky
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) :
    IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x ∧
      ∀ a b, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x a b z) := by
  obtain ⟨W, hW, _, hHol, hData⟩ := hLoc
  have hx : x ∈ W := mem_of_mem_nhds hW
  refine ⟨(hData x hx).1, ?_⟩
  intro a b z _
  obtain ⟨j, hjIn, hjDiff⟩ := hHol a b (x, z) ⟨hx, trivial⟩
  have hComp : ContinuousAt (fun w : ℂ × ℂ => (x, w)) z :=
    continuousAt_const.prodMk continuousAt_id
  exact ⟨j, hComp.eventually hjIn,
    hjDiff.comp z ((differentiableAt_const x).prodMk differentiableAt_id)⟩

/-- A moving calibrated affine physical arrow hits the entire target sky at `h.base 0`.
The source is the original marked sky and the comparison is the original chart map. -/
private theorem h4c2c_physical_arrow_sky_surjective
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc1 : h4HasLocalSkyModuleDataV1 O1 0) (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0))
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 h A) :
    ∀ a' b' w, ∃ a b z,
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 a b z) (O2.Q (h.base 0) a' b' w) := by
  rcases hO1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC1, _, _⟩
  rcases hO2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC2, _, _⟩
  obtain ⟨hSky1, hHol1⟩ := h4c2c_localSky hLoc1
  obtain ⟨hSky2, hHol2⟩ := h4c2c_localSky hLoc2
  rcases hArr with ⟨_, _, _, _, hVsrc, hVtgt, hf, hfInv, hForward, hReverse, _, _, _, hSky⟩
  obtain ⟨r1, r2, hr⟩ := hSky.self_of_nhds
  refine h4c2c_comp_sky_surj hC2a (C1 := opToCalibratedAffine O1) (C2 := opToCalibratedAffine O2)
    hC1.1.1 hC2.1.1 hSky1 hSky2 hHol1 hHol2 hVsrc hVtgt hf hfInv
    (fun p q => ⟨hForward p q, hReverse p q⟩) fun a b z => ?_
  exact ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), (hr a b z).1⟩

private theorem h4c2c_refined_sky_neighborhood {ι : Type} {O : IndependentOperatorTuple ι}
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
private theorem h4c2c_refined_physical (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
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
    (hNear1 : h4HasLocalSkyModuleDataV1 O1 0) (hNear2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0))
    (hNear2' : h4HasLocalSkyModuleDataV1 O2' (h.base 0))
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
  have hSurj := h4c2c_physical_arrow_sky_surjective hC2a hO1 hO2 hNear1 hNear2 hArr
  have hCg := h4c2c_fixed_atlas_core hg
  have hCl := h4c2c_fixed_atlas_core hl
  have hCh := h4c2c_physical_atlas_core hArr
  have hG := h4c2c_comp_affine_atlas h1' h1 h2 hCg.1 hCh.1
  have hH := h4c2c_comp_affine_atlas h1' h2 h2' hG.1 hCl.1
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
    have hRef' := h4c2_atlasSame_symm hAt1 hRef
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
      h4c2_atlasSame_trans hAt2 (hMap.1 _ _ hxH hp0V (h4c2_atlasSame_trans hAt1 hRef hSp0)) hImg
    have hSame : AtlasSame O2.OY O2.phiY (G.f (i, x))
        (h.f (i0, atlasCoord O1.phiY (g.f (i, x)) i0)) := (hG.2.2.2.1 i x i0 hxG hInG hxH').1
    rw [hxCoord] at hSame
    have hGQ := h4c2_atlasSame_trans hAt2 hSame hQ
    have hQDom : AtlasInChart O2.OY Q Q.1 := by
      have hs := h4c2_atlasSame_symm hAt2 hGQ
      change Q.2 ∈ O2.OY Q.1 Q.1
      rw [(hAt2.2.2.1 Q.1).1]
      exact (hAt2.2.1 Q.1 _).2 hs.1
    obtain ⟨hj, hCoord⟩ := h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hGQ) hQDom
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
    have hRef' := h4c2_atlasSame_symm hAt2 hRef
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
      ⟨p0, h4c2_atlasSame_trans hAt1 hS hp0, hp0V, h4c2_atlasSame_trans hAt2 hQ hRef'⟩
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
    have hInvC := h4c2_atlasMapsTo_coord hAt2 hAt1 hMapInv hJJ (hJDiag.symm ▸ hyH) hII hOldInv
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
  have hSourceNb := h4c2c_refined_sky_neighborhood (O := O1') H.Vsrc 0 hH.1.1 h1'.1.2.2.2.self_of_nhds hKeep1'
  have hTargetNb : IsAtlasNbhd O2'.UY O2'.OY O2'.phiY H.Vtgt {p | ∃ a b z, p = O2'.Q (H.base 0) a b z} := by
    rw [hHBase]
    obtain ⟨W, hW, _, _, hAll⟩ := hNear2'
    exact h4c2c_refined_sky_neighborhood (O := O2') H.Vtgt _ hH.1.2.1 (hAll _ (mem_of_mem_nhds hW)).1 hKeep2'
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

private theorem h4c2c_sheaf_quantizer_restrict {Us Ut Vs Vt : Set F1PhasePt}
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

private theorem h4c2c_composite_src_stable
    {Lam : ℂ} {ι κ α β : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {C' : CalibratedAffineTuple α}
    {ref : α → ι}
    {g : CalibratedAffineHom α ι} {h : CalibratedAffineHom ι κ} {l : CalibratedAffineHom κ β}
    (hC : IsCalibratedAffineObject Lam C) (hD : IsCalibratedAffineObject Lam D)
    (hC' : IsCalibratedAffineObject Lam C')
    (hg : h4c2c_affineAtlasCore C' C g) (hh : h4c2c_affineAtlasCore C D h)
    (hgParent : g.f = (fun p => (ref p.1, p.2)))
    (hgDomain : g.Vsrc = C'.U) (hDom : ∀ a, C'.U a ⊆ h.Vsrc (ref a)) :
    let H := h4CompAffHom D (h4CompAffHom C g h) l
    ∀ a b x y, x ∈ H.Vsrc a → AtlasSame C'.O C'.phi (a, x) (b, y) → y ∈ H.Vsrc b := by
  intro H a b x y hx hxy
  let G := h4CompAffHom C g h
  have hG := (h4c2c_comp_affine_atlas hC' hC hD hg hh).1
  have hAt := hC.1.1
  have hAt' := hC'.1.1
  have hAtD := hD.1.1
  have hy : y ∈ C'.U b := (hAt'.2.1 b a).2 (h4c2_atlasSame_symm hAt' hxy).1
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
  obtain ⟨hj', hCoord⟩ := h4c2_atlasInChart_of_same hAtD hSame hj
  exact ⟨hyG, j, hj', hCoord.symm ▸ hjV⟩

/-- Reindex the whole chart comparison and the pointwise affine germ on
this particular pair of chosen finite restrictions. -/
theorem S_h_4c2c_moving_independent_quantized_transport_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) : T_h_4c2c_moving_independent_quantized_transport_v1 := by
  intro Lam ι κ m n O1 O2 ref1 ref2 U1 U2 R1 R2 rho E phi psi h A k hO1 hO2 hLoc1 hLoc2 hMoving hClock hArr
    hKeep1 hKeep2 hStable2 hSub1 hCov2 hK
  have h1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O1) := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 : IsCalibratedAffineObject Lam (opToCalibratedAffine O2) := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1' : IsCalibratedAffineObject Lam (opToCalibratedAffine R1.object) :=
    R1.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2' : IsCalibratedAffineObject Lam (opToCalibratedAffine R2.object) :=
    R2.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hLocM,hRefM,hClockM,hKeepM,hMove⟩ := hMoving.2 (h.base 0) hLoc2 hClock hCov2
  let H := h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) R1.fromHom h) R2.toHom
  obtain ⟨hBase, hH, hKeepS, hKeepT⟩ := h4c2c_refined_physical hC2a hO1 hO2 h1' h2' hArr R1.backward R2.forward
    R1.fromBase R2.toBase (R1.fromSrc.trans R1.chart.symm) (R2.toTgt.trans R2.chart.symm)
    R1.fromMap R2.toInv (fun i => (congrFun R1.fromTgt i).trans (by rw [R1.toSrc, R1.chart]))
    R1.finite hRefM hLoc1 hLoc2 hLocM hKeep1 hKeep2 hKeepM hMove
  have hPhase := h4c2c_refined_phase_agrees h1 h2 h1' h2' (h4c2c_physical_atlas_core hArr).1
    (h4c2c_fixed_atlas_core R1.backward).1 (h4c2c_fixed_atlas_core R2.forward).1 hStable2
    R1.chart R2.chart (fun i j => (R1.finite.2.1 i j).1) R1.phi R1.phase R2.phase
    hSub1 R1.fromSrc R1.fromMap R1.fromUnit R2.toTgt R2.toInv R2.toSrc R2.toUnit
  have hNewK (i : Fin m) (j : Fin n) : f1IsSheafLocalOpMap (R1.object.UOp i)
      (opCompDtgt R1.object R2.object H i j) (k i j) (opCompPhaseMap R1.object H i j) :=
    h4c2c_sheaf_quantizer_restrict (hK i j) (R1.finite.1 i).2.2
      (fun _ hq => (hPhase i j _ hq).1) (fun _ hq => (hPhase i j _ hq).2.2)
  have hStable : ∀ a b x y, x ∈ H.Vsrc a →
      AtlasSame R1.object.OY R1.object.phiY (a, x) (b, y) → y ∈ H.Vsrc b :=
    h4c2c_composite_src_stable h1 h2 h1' (h4c2c_fixed_atlas_core R1.backward).1 (h4c2c_physical_atlas_core hArr).1
      R1.fromMap (R1.fromSrc.trans R1.chart.symm) (fun a y hy => hSub1 a (R1.chart ▸ hy))
  refine ⟨hBase,⟨hH,hKeepS,hKeepT,hStable,?_,hNewK⟩,hLocM,hRefM,hClockM,?_⟩
  · exact fun i j q hq => ((hPhase i j q hq).2.1).2
  · intro q hQ hSame hGraph hLaw
    have hGerm := h4c2c_refinement_germ_of_same_graph h1' h1 h2 h2'
      (h4c2c_fixed_atlas_core R1.backward).1 (h4c2c_fixed_atlas_core R2.forward).1
      (h4c2c_physical_atlas_core hArr).1 (h4c2c_physical_atlas_core hQ).1
      hSame hGraph hLaw hH.2.2.2.2.1 hKeepS
    exact ⟨hGerm, rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
