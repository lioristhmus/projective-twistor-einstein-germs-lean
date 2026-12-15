module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_parameter_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_three_ruling_metric_formula_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_physical_scale_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_common_parameter_germ_gluing_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

private abbrev OJPoint (k : ℕ) := GenerationParam k × MPt
private abbrev OJTri := Fin 3 → ℂ
private abbrev OJMat := Matrix Index Index ℂ

private theorem ojApply {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {L : X → (E →L[ℂ] F)} {u : X → E}
    (hl : AnalyticAt ℂ L x) (hu : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (fun t => L t (u t)) x :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear (L x,u x)).comp
    (f := fun t => (L t, u t)) (hl.prod hu)

private def ojF {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (i : ι) (y : OJPoint k × ℂ) : OJTri :=
  atlasCoord (W y.1.1).φ ((W y.1.1).ℓ y.1.2 a y.2) i

private def ojV {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (z : ℂ) (i : ι) (y : OJPoint k) : OJTri :=
  deriv (fun t => ojF W a i (y,t)) z

private def ojL {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (z : ℂ) (i : ι) (y : OJPoint k) (b : Index) : OJTri :=
  fderiv ℂ (fun x => ojF W a i ((y.1,x),z)) y.2 (Pi.single b 1)

private def ojC {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (z : ℂ) (i : ι) (y : OJPoint k) :=
  (W y.1).τ i (ojF W a i (y,z)) (ojV W a z i y)

private def ojA {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (z : ℂ) (i : ι) (y : OJPoint k) : OJMat :=
  Matrix.of fun b c =>
    ((W y.1).aK i (ojF W a i (y,z)) * (ojC W a z i y ^ 2)⁻¹) *
      (Matrix.of ![(if a then (1 : ℂ) else -1) • ojV W a z i y,
        ojL W a z i y b, ojL W a z i y c]).det

private lemma ojProbe {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι) (h : IsOrdinaryLineFamilyV4 Ω W)
    {p : GenerationParam k} (hp : p ∈ Ω) (a : Bool) (z : ℂ) :
    ∃ i, (∀ᶠ y in 𝓝 (p,(0 : MPt)), AtlasInChart (W y.1).O ((W y.1).ℓ y.2 a z) i ∧
           DifferentiableAt ℂ (fun x => ojF W a i ((y.1,x),z)) y.2) ∧
      (ojC W a z i (p,0) ≠ 0 →
        ∀ b c, AnalyticAt ℂ (fun y => ojA W a z i y b c) (p,0)) := by
  let y₀ : OJPoint k := (p,0)
  obtain ⟨i,hc,hf,hK,hτ⟩ := h.2.2 p hp a z
  have han : AnalyticAt ℂ (ojF W a i) (y₀,z) := hf
  have hpair : AnalyticAt ℂ (fun y : OJPoint k => (y,z)) y₀ :=
    analyticAt_id.prod analyticAt_const
  have he : ∀ᶠ y in 𝓝 y₀, AnalyticAt ℂ (ojF W a i) (y,z) :=
    hpair.continuousAt.eventually han.eventually_analyticAt
  have hL (y : OJPoint k) (hy : AnalyticAt ℂ (ojF W a i) (y,z)) :
      HasFDerivAt (fun x => ojF W a i ((y.1,x),z))
        ((fderiv ℂ (ojF W a i) (y,z)).comp
          ((ContinuousLinearMap.inl ℂ (OJPoint k) ℂ).comp
            (ContinuousLinearMap.inr ℂ (GenerationParam k) MPt))) y.2 :=
    hy.differentiableAt.hasFDerivAt.comp y.2 (f := fun x : MPt => ((y.1,x),z))
      ((hasFDerivAt_prodMk_left (𝕜 := ℂ) (y.1,y.2) z).comp y.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) y.1 y.2))
  refine ⟨i, ?_, ?_⟩
  · filter_upwards [hpair.continuousAt.eventually hc, he] with y hy hfy
    exact ⟨hy,(hL y hfy).differentiableAt⟩
  intro hn b c
  have hfd : AnalyticAt ℂ (fun y => fderiv ℂ (ojF W a i) (y,z)) y₀ := han.fderiv.comp (f := fun y : OJPoint k => (y,z)) hpair
  have hvel : AnalyticAt ℂ (ojV W a z i) y₀ := by
    refine (ojApply hfd (analyticAt_const (v := ((0 : OJPoint k),(1 : ℂ))))).congr ?_
    filter_upwards [he] with y hy
    exact ((hy.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)).hasDerivAt.deriv).symm
  have hX (l : Index) : AnalyticAt ℂ (fun y => ojL W a z i y l) y₀ := by
    refine (ojApply hfd (analyticAt_const (v := (((0 : GenerationParam k),
      (Pi.single l 1 : MPt)),(0 : ℂ))))).congr ?_
    filter_upwards [he] with y hy
    exact (congrArg (fun T : MPt →L[ℂ] OJTri => T (Pi.single l 1)) (hL y hy).fderiv).symm
  have hT : AnalyticAt ℂ (fun y => (W y.1).τ i (ojF W a i (y,z))) y₀ := hτ.comp (f := fun y : OJPoint k => (y,z)) hpair
  have hA : AnalyticAt ℂ (fun y => (W y.1).aK i (ojF W a i (y,z))) y₀ := hK.comp (f := fun y : OJPoint k => (y,z)) hpair
  have hC : AnalyticAt ℂ (ojC W a z i) y₀ := ojApply hT hvel
  refine (hA.mul ((hC.pow 2).inv (pow_ne_zero _ hn))).mul ?_
  refine AnalyticMatrixInverse.analyticAt_det
    (fun y => Matrix.of ![(if a then (1 : ℂ) else -1) • ojV W a z i y,
      ojL W a z i y b, ojL W a z i y c]) ?_
  intro r j
  let hd := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j)
  fin_cases r
  · exact (analyticAt_const (v := if a then (1 : ℂ) else -1)).mul ((hd.analyticAt _).comp hvel)
  · exact (hd.analyticAt _).comp (hX b)
  · exact (hd.analyticAt _).comp (hX c)


private lemma ojAnalyticProduct {k : ℕ} {p : OJPoint k}
    {A B : OJPoint k → OJMat}
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) p)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) p) :
    ∀ i j, AnalyticAt ℂ (fun y => (A y * B y) i j) p := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun l _ => (hA i l).mul (hB l j))

theorem S_7_1_ordinary_parameter_metric_v1_v1
    (hform : T_7_1_three_ruling_metric_formula_v1)
    (hu : T_7_1_physical_scale_unique)
    (hpatch : T_4_1_common_parameter_germ_gluing_v1) :
    T_7_1_ordinary_parameter_metric_v1 := by
  classical
  intro k ι Ω W h K hK hsub
  choose g hg hm using fun p (hp : p ∈ Ω) => hform (W p) (h.2.1 p hp)
  let gg (p : GenerationParam k) := if hp : p ∈ Ω then g p hp else (0 : MetricField)
  let f (p : GenerationParam k) (x : MPt) (ij : Index × Index) := gg p x ij.1 ij.2
  have loc (p : GenerationParam k) (hp : p ∈ Ω) :
      ∃ F : OJPoint k → Index × Index → ℂ,
      (∀ᶠ s in 𝓝 (p,(0 : MPt)), ∀ i, AnalyticAt ℂ (fun z => F z i) s) ∧
      (∀ᶠ q in 𝓝 p, q ∈ Ω ∧ (fun x => F (q,x)) =ᶠ[𝓝 (0 : MPt)] f q) := by
    obtain ⟨i,hi,hai⟩ := ojProbe W h hp false 0
    obtain ⟨j,hj,haj⟩ := ojProbe W h hp true 0
    obtain ⟨l,hl,hal⟩ := ojProbe W h hp false 1
    let A := ojA W false 0 i
    let B := ojA W true 0 j
    let C := ojA W false 1 l
    have h0 := (hm p hp).self_of_nhds i j l hi.self_of_nhds.1 hj.self_of_nhds.1
      hl.self_of_nhds.1 hi.self_of_nhds.2 hj.self_of_nhds.2 hl.self_of_nhds.2
    have hA := hai h0.1
    have hB := haj h0.2.1
    have hC := hal h0.2.2.1
    have hinv := AnalyticMatrixInverse.analyticAt_inverse_component
      (fun y => A y + B y) (fun b c => (hA b c).add (hB b c)) h0.2.2.2.1
    let R (y : OJPoint k) := (A y - B y) * (A y + B y)⁻¹ * (C y - A y - B y)
    have hR : ∀ b c, AnalyticAt ℂ (fun y => R y b c) (p,0) :=
      ojAnalyticProduct (A := fun y => (A y - B y) * (A y + B y)⁻¹)
        (B := fun y => C y - A y - B y)
        (ojAnalyticProduct (A := fun y => A y - B y) (B := fun y => (A y + B y)⁻¹)
          (fun b c => (hA b c).sub (hB b c)) hinv)
        (fun b c => ((hC b c).sub (hA b c)).sub (hB b c))
    refine ⟨fun y ij => R y ij.1 ij.2, eventually_all.mpr (fun ij =>
      (hR ij.1 ij.2).eventually_analyticAt), ?_⟩
    have hc := hi.and (hj.and hl)
    rw [nhds_prod_eq] at hc
    obtain ⟨_,he,_,hx,hc⟩ := eventually_prod_iff.mp hc
    filter_upwards [he,h.1.mem_nhds hp] with q hq hq'
    refine ⟨hq', ?_⟩
    filter_upwards [hx,hm q hq'] with x hx' hmx
    obtain ⟨hI,hJ,hL⟩ := hc hq hx'
    have hval : g q hq' x = R (q,x) :=
      (hmx i j l hI.1 hJ.1 hL.1 hI.2 hJ.2 hL.2).2.2.2.2
    funext ij
    dsimp only [f,gg]
    rw [dite_eq_left hq',hval]
  obtain ⟨U,r,G,hU,hKU,hUΩ,hr,hG,he⟩ := hpatch f loc K hK hsub
  let H (p : GenerationParam k) (x : MPt) : OJMat := Matrix.of fun i j => G (p,x) (i,j)
  have ha (i j : Index) : AnalyticOnNhd ℂ
      (fun y : OJPoint k => H y.1 y.2 i j) (U ×ˢ ball (0 : MPt) r) := hG (i,j)
  refine ⟨U,r,H,hU,hKU,hUΩ,hr,ha,?_,fun i j n =>
    (ha i j).iteratedFDeriv_of_isOpen (hU.prod isOpen_ball) n⟩
  intro p hp
  have hp' := hUΩ hp
  have hEq : g p hp' =ᶠ[𝓝 (0 : MPt)] H p := by
    filter_upwards [he p hp] with x hx
    ext i j
    have hij := congrFun hx (i,j)
    dsimp only [f,gg] at hij
    rw [dite_eq_left hp'] at hij
    exact hij.symm
  have hscale : IsOrdinaryPhysicalScale (W p).O (W p).φ (W p).ℓ (W p).lam
      (W p).aK (W p).τ (H p) := by
    constructor
    · intro i j
      refine ((hg p hp').1 i j).congr ?_
      filter_upwards [hEq] with x hx
      rw [hx]
    · filter_upwards [hEq,(hg p hp').2] with x hx hxx
      rw [← hx]
      exact hxx
  exact ⟨hscale,fun _ h' => (hu.1 (h.2.1 p hp') h' hscale).1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
