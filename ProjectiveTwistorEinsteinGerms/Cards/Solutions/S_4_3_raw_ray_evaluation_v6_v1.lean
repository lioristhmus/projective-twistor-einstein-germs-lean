module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_evaluation_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_matrix_extension_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_common_spin_buffer_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_frame_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 2200000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {ι : Type}

private abbrev rAtlas (S : RayTuple ι) :=
  IsHoloAtlas 5 (r4U S) (r4O S) (r4Phi S)
private abbrev rCompat (S : RayTuple ι) (x : MPt) :=
  IsSkyChartCompatible (r4O S) (r4Phi S) (r4Q S x)
private abbrev rBun (S : RayTuple ι) :=
  IsHoloBundle (r4U S) (r4O S) (r4Phi S) 6 (r4G S)

private theorem rOverlap {S : RayTuple ι} (h : rAtlas S)
    {q : ι × R4Y} {i j} (hi : AtlasInChart (r4O S) q i) (hj : AtlasInChart (r4O S) q j) :
    atlasCoord (r4Phi S) q i ∈ r4O S i j ∧
    r4Phi S i j (atlasCoord (r4Phi S) q i) = atlasCoord (r4Phi S) q j := by
  obtain ⟨_,_,_,_,map,inv,tri,_⟩ := h
  have m := map _ _ hi
  have e := inv _ _ _ hi
  have l := tri i q.1 j _ m (by rw [e]; exact hj)
  rw [e] at l
  exact ⟨l.1,l.2.symm⟩

private theorem rRepr {S : RayTuple ι} (h : rAtlas S) {x} (hc : rCompat S x)
    {a b z c d w} (h' : P1P1Same a b z c d w) (i : ι) (h₁ : r4Sees S x a b z i) :
    r4Sees S x c d w i ∧ r4Coord S x a b z i = r4Coord S x c d w i := by
  obtain ⟨h₀,he⟩ := hc _ _ _ _ _ _ h'
  obtain ⟨hi,hi'⟩ := rOverlap h h₀ h₁
  unfold r4Sees AtlasInChart r4Coord atlasCoord
  unfold atlasCoord at hi hi'
  rw [he] at hi hi'
  exact ⟨hi,hi'.symm⟩

private theorem pOne {a b : Bool} {z w : ℂ} (h : P1Same a z b w)
    {D : Bool → ℂ → Prop} {f : Bool → ℂ → R4V} (hz : D a z) (hw : D b w)
    (eq : ∀ u : ℂ, u ≠ 0 → D false u → D true u⁻¹ → f false u = f true u⁻¹) :
    f a z = f b w := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hne,nz,rfl⟩
  · rfl
  cases a <;> cases b
  · exact absurd rfl hne
  · exact eq z nz hz hw
  · have g := eq z⁻¹ (inv_ne_zero nz) hw
    rw [inv_inv] at g
    exact (g hz).symm
  · exact absurd rfl hne

private theorem rSec {S : RayTuple ι} (h : rAtlas S) {x : MPt} (hc : rCompat S x)
    {e : Bool → Bool → R4Z → ι → R4V}
    (s : IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 e)
    {a b z c d w} (h' : P1P1Same a b z c d w) (i : ι) (hi : r4Sees S x a b z i) :
    e a b z i = e c d w i := by
  have hf : P1P1Same a b z c b (w.1,z.2) := ⟨h'.1,Or.inl ⟨rfl,rfl⟩⟩
  have hm := (rRepr h hc hf i hi).1
  have hr := (rRepr h hc h' i hi).1
  trans e c b (w.1,z.2) i
  · refine pOne h'.1 (D := fun a' u => r4Sees S x a' b (u,z.2) i)
      (f := fun a' u => e a' b (u,z.2) i) hi hm ?_
    intro u hu h₁ h₂
    simpa using s.2.2.1 b (u,z.2) i hu h₁ h₂
  · refine pOne h'.2 (D := fun b' u => r4Sees S x c b' (w.1,u) i)
      (f := fun b' u => e c b' (w.1,u) i) hm hr ?_
    intro u hu h₁ h₂
    simpa using s.2.2.2 c (w.1,u) i hu h₁ h₂

private theorem rCoc {S : RayTuple ι} (h : rAtlas S) (g : rBun S)
    (q : ι × R4Y) (i : ι) (hi : AtlasInChart (r4O S) q i) :
    r4G S i i (atlasCoord (r4Phi S) q i) = 1 ∧
    ∀ j l, AtlasInChart (r4O S) q j → AtlasInChart (r4O S) q l →
      r4G S j l (atlasCoord (r4Phi S) q j) * r4G S i j (atlasCoord (r4Phi S) q i) =
        r4G S i l (atlasCoord (r4Phi S) q i) := by
  refine ⟨g.2.1 i _ ((h.2.1 i i).2 (rOverlap h hi hi).1),?_⟩
  intro j l hj hl
  obtain ⟨hm,he⟩ := rOverlap h hi hj
  have hh := g.2.2 i j l _ hm (by rw [he]; exact (rOverlap h hj hl).1)
  rw [he] at hh
  exact hh

private abbrev rQRep (S : RayTuple ι) (x : MPt) (q : SkySpinPoint) :=
  r4Q S x q.out.1.1 q.out.1.2 q.out.2

private abbrev rPatch (S : RayTuple ι) (x : MPt) (i : ι) :=
  {q : SkySpinPoint | AtlasInChart (r4O S) (rQRep S x q) i}

private abbrev rMat (S : RayTuple ι) (x : MPt) (i j : ι) (q : SkySpinPoint) :=
  r4G S i j (atlasCoord (r4Phi S) (rQRep S x q) i)

private theorem rPatchEq (charts : T_4_2_sky_open_presentation)
    {S : RayTuple ι} (atS : rAtlas S) {x} (hc : rCompat S x)
    (a b : Bool) (z : R4Z) (i : ι) :
    (skySpinChart a b z ∈ rPatch S x i ↔ r4Sees S x a b z i) ∧
    (r4Sees S x a b z i → ∀ j, rMat S x i j (skySpinChart a b z) =
      r4G S i j (r4Coord S x a b z i)) := by
  let q := skySpinChart a b z
  have eq : skySpinChart q.out.1.1 q.out.1.2 q.out.2 = skySpinChart a b z :=
    Quotient.out_eq q
  have f := rRepr atS hc ((charts.1 _ _ _ _ _ _).mp eq) i
  have g := rRepr atS hc ((charts.1 _ _ _ _ _ _).mp eq.symm) i
  exact ⟨⟨fun h => (f h).1,fun h => (g h).1⟩,fun h j => congrArg (r4G S i j) (g h).2.symm⟩

private def rCenter (e : Fin 6 → Bool → Bool → R4Z → ι → R4V) (i : ι) (q : SkySpinPoint) :
    R4Mat := Matrix.of fun l m => e m q.out.1.1 q.out.1.2 q.out.2 i l

private theorem rCenterOK (os : T_holo_osgood) (charts : T_4_2_sky_open_presentation)
    {S : RayTuple ι} (h : rAtlas S) (hc : rCompat S 0)
    (e : Fin 6 → Bool → Bool → R4Z → ι → R4V)
    (sec : ∀ m, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S 0) 0 0 (e m))
    (li : ∀ a b z i, r4Sees S 0 a b z i → LinearIndependent ℂ (fun m => e m a b z i))
    (op : ∀ i a b, IsOpen {z | r4Sees S 0 a b z i}) :
    (∀ i q, q ∈ rPatch S 0 i → IsUnit (rCenter e i q).det ∧
      ∀ j, q ∈ rPatch S 0 j → rMat S 0 i j q * rCenter e i q = rCenter e j q) ∧
    (∀ i a b z, skySpinChart a b z ∈ rPatch S 0 i → ∀ m n,
      AnalyticAt ℂ (fun y => rCenter e i (skySpinChart a b y) m n) z) := by
  constructor
  · intro i q hi
    refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp (li _ _ _ i hi)),?_⟩
    intro j hj
    ext l m
    exact (congrFun ((sec m).2.1 _ _ _ _ _ hi hj) l).symm
  · intro i a b z hi m n
    have hz := (rPatchEq charts h hc a b z i).1.mp hi
    have hd := os R4Z {y | r4Sees S 0 a b y i} (fun y => e n a b y i m) (op i a b)
      (fun y hy => (differentiableAt_pi.mp
        (((sec n).1 _ _ _).differentiableAt ((op i a b).mem_nhds hy)) m).differentiableWithinAt)
      z hz
    apply hd.congr
    filter_upwards [(op i a b).mem_nhds hz] with y hy
    let q := skySpinChart a b y
    have eq : skySpinChart q.out.1.1 q.out.1.2 q.out.2 = skySpinChart a b y := Quotient.out_eq q
    exact congrFun (rSec h hc (sec n) ((charts.1 _ _ _ _ _ _).mp eq.symm) _ hy) m

private abbrev Raw (Λ : ℂ) (S : RayTuple ι) :=
  IsRayData Λ (r4U S) (r4O S) (r4Phi S) (r4Alpha S) (r4C S) (r4Q S)
    (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S)

private abbrev Visible (S : RayTuple ι) (x : MPt) :=
  ∀ a b z i, r4Sees S x a b z i →
    (∀ᶠ w : MPt × R4Z in 𝓝 (x,z), r4Sees S w.1 a b w.2 i) ∧
    DifferentiableAt ℂ (fun w : MPt × R4Z => r4Coord S w.1 a b w.2 i) (x,z)

private theorem rOwn {S : RayTuple ι} {x} (hc : rCompat S x) (a b : Bool) (z : R4Z) :
    r4Sees S x a b z (r4Q S x a b z).1 :=
  (hc a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1

private theorem rVisible {S : RayTuple ι} {x} (hc : Visible S x)
    {a b z i} (h : r4Sees S x a b z i) :
    (∀ᶠ w in 𝓝 z, r4Sees S x a b w i) ∧
      DifferentiableAt ℂ (fun w => r4Coord S x a b w i) z := by
  have d : DifferentiableAt ℂ (fun w => (x,w)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact ⟨d.continuousAt.eventually (hc _ _ _ _ h).1,(hc _ _ _ _ h).2.comp z d⟩

private abbrev Good (S : RayTuple ι) (E : MPt → ι → SkySpinPoint → R4Mat) (x : MPt) :=
  ∀ a b z i, r4Sees S x a b z i →
    IsUnit (E x i (skySpinChart a b z)).det ∧
    ∀ j, r4Sees S x a b z j →
      r4G S i j (r4Coord S x a b z i) * E x i (skySpinChart a b z)
        = E x j (skySpinChart a b z)

private theorem rExtension (os : T_holo_osgood) (charts : T_4_2_sky_open_presentation)
    (frame : T_4_3_sky_matrix_extension_v4)
    {S : RayTuple ι} {Λ : ℂ} (hs : Raw Λ S)
    (vis : ∀ᶠ x in 𝓝 (0 : MPt), Visible S x) :
    ∃ E : MPt → ι → SkySpinPoint → R4Mat, (∀ᶠ x in 𝓝 (0 : MPt), Good S E x) ∧
      ∀ a b z i, r4Sees S 0 a b z i → ∀ m n,
        AnalyticAt ℂ (fun w : MPt × R4Z => E w.1 i (skySpinChart a b w.2) m n) (0,z) := by
  have ha : rAtlas S := hs.1.1
  have hg : rBun S := hs.2.1
  have co : ∀ᶠ x in 𝓝 (0 : MPt), rCompat S x := hs.1.2.2.2.mono fun _ h => h.1
  have hc := co.self_of_nhds
  have v := vis.self_of_nhds
  obtain ⟨e,he,hli⟩ := hs.2.2.2.2.2.2.2.1
  have cv (q : SkySpinPoint) : ∃ i, q ∈ rPatch S 0 i :=
    ⟨(rQRep S 0 q).1,rOwn hc _ _ _⟩
  have op i a b z (h : skySpinChart a b z ∈ rPatch S 0 i) :
      ∀ᶠ w : MPt × R4Z in 𝓝 (0,z), skySpinChart a b w.2 ∈ rPatch S w.1 i := by
    have f : ContinuousAt (@Prod.fst MPt R4Z) (0,z) := continuousAt_fst
    filter_upwards [f.eventually co,(v a b z i ((rPatchEq charts ha hc a b z i).1.mp h)).1]
      with w hw hm
    exact (rPatchEq charts ha hw a b w.2 i).1.mpr hm
  have ag i j a b z (hi : skySpinChart a b z ∈ rPatch S 0 i)
      (hj : skySpinChart a b z ∈ rPatch S 0 j) (m n : Fin 6) :
      AnalyticAt ℂ (fun w : MPt × R4Z => rMat S w.1 i j (skySpinChart a b w.2) m n) (0,z) := by
    have f : ContinuousAt (@Prod.fst MPt R4Z) (0,z) := continuousAt_fst
    let g (w : MPt × R4Z) := r4G S i j (r4Coord S w.1 a b w.2 i) m n
    have near := (v a b z i ((rPatchEq charts ha hc a b z i).1.mp hi)).1
    have diff : ∀ᶠ w in 𝓝 ((0 : MPt),z), DifferentiableAt ℂ g w := by
      filter_upwards [f.eventually vis,near,
        (v a b z j ((rPatchEq charts ha hc a b z j).1.mp hj)).1] with w hw h1 h2
      exact ((hg.1 i j m n).differentiableAt
        ((ha.2.1 i j).1.mem_nhds (rOverlap ha h1 h2).1)).comp w (hw _ _ _ _ h1).2
    obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp diff
    apply (os _ U g ho (fun y hy =>
      (hU hy : DifferentiableAt ℂ g y).differentiableWithinAt) _ hx).congr
    filter_upwards [f.eventually co,near] with w hw hm
    exact congrArg (fun M : R4Mat => M m n) ((rPatchEq charts ha hw a b w.2 i).2 hm j).symm
  obtain ⟨hb,ab⟩ := rCenterOK os charts ha hc e he hli (by
    intro i a b
    exact isOpen_iff_mem_nhds.mpr fun _ hz => (rVisible v hz).1)
  obtain ⟨E,he',hE,_⟩ := frame (rPatch S) (rMat S) (rCenter e) cv op
    (Eventually.of_forall fun x q => rCoc ha hg (rQRep S x q)) ag hb ab
  refine ⟨E,?_,fun a b z i h => hE i a b z ((rPatchEq charts ha hc a b z i).1.mpr h)⟩
  filter_upwards [he',co] with x hx h
  intro a b z i hi
  obtain ⟨h₁,h₂⟩ := rPatchEq charts ha h a b z i
  have hh := hx _ _ (h₁.mpr hi)
  refine ⟨hh.1,fun j hj => ?_⟩
  rw [← h₂ hi j]
  exact hh.2 _ ((rPatchEq charts ha h a b z j).1.mpr hj)

private theorem coord {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    ∃ e : ℂ → ℂ, e z = w ∧ DifferentiableAt ℂ e z ∧
      ∀ᶠ u in 𝓝 z, P1Same a u b (e u) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,nz,rfl⟩
  · exact ⟨id,rfl,differentiableAt_id,Eventually.of_forall fun _ => Or.inl ⟨rfl,rfl⟩⟩
  · refine ⟨fun u => u⁻¹,rfl,differentiableAt_id.inv nz,?_⟩
    filter_upwards [eventually_ne_nhds nz] with u hu using Or.inr ⟨ab,hu,rfl⟩

private abbrev Angular (S : RayTuple ι) (E : MPt → ι → SkySpinPoint → R4Mat)
    (x : MPt) (a b : Bool) (z : R4Z) :=
  ∃ i, r4Sees S x a b z i ∧ ∀ m n,
    DifferentiableAt ℂ (fun w : MPt × R4Z => E w.1 i (skySpinChart a b w.2) m n) (x,z)

/-- Transport a local observation to any representative of the spin point,
leaving the base variable free throughout. -/
private theorem rOther (charts : T_4_2_sky_open_presentation)
    {S : RayTuple ι} (ha : rAtlas S) {x} (hc : rCompat S x)
    {E : MPt → ι → SkySpinPoint → R4Mat} {a b z c d w}
    (ang : Angular S E x a b z) (eq : skySpinChart c d w = skySpinChart a b z) :
    Angular S E x c d w := by
  obtain ⟨i,hi,he⟩ := ang
  have hp := (charts.1 _ _ _ _ _ _).mp eq
  obtain ⟨e,ee,de,pe⟩ := coord hp.1
  obtain ⟨f,ef,df,pf⟩ := coord hp.2
  let ψ (y : MPt × R4Z) := (y.1,e y.2.1,f y.2.2)
  have dg : DifferentiableAt ℂ ψ (x,w) :=
    differentiableAt_fst.prodMk
      ((de.comp (x,w) (differentiableAt_fst.comp (x,w) differentiableAt_snd)).prodMk
       (df.comp (x,w) (differentiableAt_snd.comp (x,w) differentiableAt_snd)))
  have hψ : ψ (x,w) = (x,z) := Prod.ext rfl (Prod.ext ee ef)
  have same : ∀ᶠ y : MPt × R4Z in 𝓝 (x,w), P1P1Same c d y.2 a b (ψ y).2 := by
    have pr : ContinuousAt (@Prod.snd MPt R4Z) (x,w) := continuousAt_snd
    filter_upwards [pr.eventually (continuousAt_fst.tendsto.eventually pe),
      pr.eventually (continuousAt_snd.tendsto.eventually pf)] with y h1 h2 using ⟨h1,h2⟩
  refine ⟨i,(rRepr ha hc ((charts.1 _ _ _ _ _ _).mp eq.symm) _ hi).1,?_⟩
  intro m n
  rw [← hψ] at he
  apply ((he m n).comp (x,w) dg).congr_of_eventuallyEq
  filter_upwards [same] with y hy
  exact congrArg (fun q => E y.1 i q m n) ((charts.1 _ _ _ _ _ _).mpr hy)

/-- One common base neighborhood for joint differentiability in a chart
at each spin point. This uses compactness before changing ray charts. -/
private theorem rUniform (charts : T_4_2_sky_open_presentation)
    (buffer : T_4_2_common_spin_buffer_v4)
    {S : RayTuple ι} (ha : rAtlas S) (v : Visible S 0)
    (co : ∀ᶠ x in 𝓝 (0 : MPt), rCompat S x)
    (E : MPt → ι → SkySpinPoint → R4Mat)
    (he : ∀ a b z i, r4Sees S 0 a b z i → ∀ m n,
      AnalyticAt ℂ (fun w : MPt × R4Z => E w.1 i (skySpinChart a b w.2) m n) (0,z)) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, Angular S E x a b z := by
  let V : Unit → Opens SkySpinPoint := fun _ => ⊤
  let D (_ _ : Unit) (x : MPt) (q : SkySpinPoint) :=
    ∀ c d w, skySpinChart c d w = q → Angular S E x c d w
  let G : Unit → Unit → MPt → SkySpinPoint → ℂ := fun _ _ _ _ => 0
  have ok (i j : Unit) (a b : Bool) (z : R4Z) :
      ∀ᶠ w : MPt × R4Z in 𝓝 (0,z), D i j w.1 (skySpinChart a b w.2) := by
    let l := (r4Q S 0 a b z).1
    have hz : r4Sees S 0 a b z l := rOwn co.self_of_nhds _ _ _
    have pr : ContinuousAt (@Prod.fst MPt R4Z) (0,z) := continuousAt_fst
    have hd : ∀ᶠ y : MPt × R4Z in 𝓝 (0,z), ∀ m n,
        AnalyticAt ℂ (fun t : MPt × R4Z => E t.1 l (skySpinChart a b t.2) m n) y :=
      eventually_all.mpr fun m => eventually_all.mpr fun n => (he a b z l hz m n).eventually_analyticAt
    filter_upwards [hd,(v _ _ _ _ hz).1,pr.eventually co] with w hw hm hc
    intro c d y e
    exact rOther charts ha hc (a := a) (b := b) (z := w.2)
      ⟨l,hm,fun m n => (hw m n).differentiableAt⟩ e
  obtain ⟨I,_,_,U,r,_,hr,_,_,cover,good⟩ := buffer V (fun _ => ⟨(),trivial⟩) G D
    (fun i j a b z _ _ => ⟨⟨_,hasStrictFDerivAt_const _ _⟩,ok i j a b z⟩)
  filter_upwards [ball_mem_nhds (0 : MPt) hr] with x hx
  intro a b z
  obtain ⟨i,hi⟩ := cover (skySpinChart a b z)
  exact (good x hx i i _ hi hi).1 a b z rfl

private theorem rDeriv {S : RayTuple ι} {x : MPt} {E : MPt → ι → SkySpinPoint → R4Mat}
    (ha : rAtlas S) (g : rBun S) (v : Visible S x) (tr : ∀ᶠ t in 𝓝 x, Good S E t)
    (a b : Bool) (z : R4Z) (hh : Angular S E x a b z)
    (j : ι) (hj : r4Sees S x a b z j) (m n : Fin 6) :
    DifferentiableAt ℂ (fun y : MPt × R4Z => E y.1 j (skySpinChart a b y.2) m n) (x,z) := by
  obtain ⟨i,hi,de⟩ := hh
  let q (y : MPt × R4Z) := r4Coord S y.1 a b y.2 i
  have ov : q (x,z) ∈ r4O S i j := (rOverlap ha hi hj).1
  have dv (l : Fin 6) :
      DifferentiableAt ℂ (fun y => r4G S i j (q y) m l) (x,z) :=
    ((g.1 i j m l).differentiableAt ((ha.2.1 i j).1.mem_nhds ov)).comp (x,z) (v _ _ _ _ hi).2
  have d : DifferentiableAt ℂ (fun y : MPt × R4Z =>
      ∑ l, r4G S i j (q y) m l * E y.1 i (skySpinChart a b y.2) l n) (x,z) :=
    DifferentiableAt.fun_sum (fun l _ => (dv l).mul (de l n))
  apply d.congr_of_eventuallyEq
  have pr : ContinuousAt (@Prod.fst MPt R4Z) (x,z) := continuousAt_fst
  filter_upwards [(v _ _ _ _ hi).1,(v _ _ _ _ hj).1,pr.eventually tr] with y h1 h2 ht
  rw [← (ht _ _ _ _ h1).2 _ h2]
  rfl

private abbrev Section (ι : Type) := Fin 6 → Bool → Bool → R4Z → ι → R4V

private theorem rIn {S : RayTuple ι} (ha : rAtlas S) {x a b z i} (hi : r4Sees S x a b z i) :
    r4Coord S x a b z i ∈ r4U S i :=
  (ha.2.1 i i).2 (rOverlap ha hi hi).1

private theorem rReadI (co : T_4_3_sky_frame_const)
    {S : RayTuple ι} {Λ : ℂ} (hs : Raw Λ S) {x} (hc : rCompat S x) (v : Visible S x)
    (E : Section ι) (sec : ∀ k, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E k))
    (li : ∀ a b z i, r4Sees S x a b z i → LinearIndependent ℂ (fun k => E k a b z i)) :
    ∃ u : R4V, ∀ a b z i, r4Sees S x a b z i →
      r4I S i (r4Coord S x a b z i) = ∑ k, u k • E k a b z i := by
  have ha : rAtlas S := hs.1.1
  have hi := hs.2.2.2.1
  let F (a b : Bool) (z : R4Z) (i : ι) := r4I S i (r4Coord S x a b z i)
  have hF : IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 F := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a b i z h
      exact (((hi.1 i).differentiableAt ((ha.1 i).mem_nhds (rIn ha h))).comp z
        (rVisible v h).2).differentiableWithinAt
    · intro a b z i j h h'
      obtain ⟨hy,eq⟩ := rOverlap ha h h'
      have he := hi.2 i j _ hy (rIn ha h) (by rw [eq]; exact rIn ha h')
      rw [eq] at he
      exact he
    · intro b z i hz h _
      have eq := (rRepr ha hc (c := true) (d := b) (w := (z.1⁻¹,z.2))
        ⟨Or.inr ⟨Bool.false_ne_true,hz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩ i h).2
      simp only [F,eq,zpow_zero,one_smul]
    · intro a z i hz h _
      have eq := (rRepr ha hc (a := a) (b := false) (z := z) (c := a) (d := true) (w := (z.1,z.2⁻¹))
        ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨Bool.false_ne_true,hz,rfl⟩⟩ i h).2
      simp only [F,eq,zpow_zero,one_smul]
  obtain ⟨M,hM⟩ := co ι (r4U S) (r4O S) (r4Phi S) (r4G S) (r4Q S x) E (fun _ => F) ha hc
    (fun a b z => ⟨_,(rVisible v (rOwn hc a b z)).1⟩) sec (fun _ => hF) li
  exact ⟨fun k => M k 0,fun a b z i h => hM a b z i h 0⟩

private theorem rReadPair (glue : T_4_3_sky_glue) (const : T_p1p1_section_O00)
    {S : RayTuple ι} {Λ : ℂ} (hs : Raw Λ S) {x} (hc : rCompat S x) (v : Visible S x)
    (E : Section ι) (sec : ∀ k, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E k))
    (k l : Fin 6) :
    ∃ h : ℂ, ∀ a b z i, r4Sees S x a b z i →
      h = bundleForm (r4H S i (r4Coord S x a b z i)) (E k a b z i) (E l a b z i) := by
  have ha : rAtlas S := hs.1.1
  have hh := hs.2.2.1
  let F (a b : Bool) (z : R4Z) (i : ι) :=
    bundleForm (r4H S i (r4Coord S x a b z i)) (E k a b z i) (E l a b z i)
  have d (a b : Bool) (z : R4Z) :
      ∃ i, (∀ᶠ w in 𝓝 z, r4Sees S x a b w i) ∧
        DifferentiableAt ℂ (fun w => F a b w i) z := by
    let i := (r4Q S x a b z).1
    have hi : r4Sees S x a b z i := rOwn hc a b z
    obtain ⟨op,dq⟩ := rVisible v hi
    refine ⟨i,op,?_⟩
    have de (n m : Fin 6) : DifferentiableAt ℂ (fun w => E n a b w i m) z :=
      differentiableAt_pi.mp (((sec n).1 a b i).differentiableAt op) m
    have dh (m n : Fin 6) : DifferentiableAt ℂ (fun w => r4H S i (r4Coord S x a b w i) m n) z := by
      have outer : DifferentiableAt ℂ (fun y => r4H S i y m n) (r4Coord S x a b z i) :=
        (hh.1 i m n).differentiableAt ((ha.1 i).mem_nhds (rIn ha hi))
      exact outer.comp z dq
    simp only [F,bundleForm,Matrix.mulVec,dotProduct]
    refine DifferentiableAt.fun_sum fun m _ => (de k m).fun_mul ?_
    exact DifferentiableAt.fun_sum fun n _ => (dh m n).fun_mul (de l n)
  have ind (a b : Bool) (z : R4Z) (i j : ι) (hi : r4Sees S x a b z i)
      (hj : r4Sees S x a b z j) : F a b z i = F a b z j := by
    obtain ⟨hy,eq⟩ := rOverlap ha hi hj
    have he := hh.2.2 i j _ hy
    rw [eq] at he
    unfold F r4Coord bundleForm
    rw [(sec k).2.1 _ _ _ i j hi hj,(sec l).2.1 _ _ _ i j hi hj,← he,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  obtain ⟨s,ds,eq⟩ := glue ι 5 (r4O S) (r4Q S x) ℂ F d ind
  have repr {a b z c d w} (h : P1P1Same a b z c d w) : s a b z = s c d w := by
    have hi := rOwn hc a b z
    obtain ⟨hj,e⟩ := rRepr ha hc h _ hi
    rw [eq _ _ _ _ hi, eq _ _ _ _ hj]
    unfold F
    rw [e,rSec ha hc (sec k) h _ hi,rSec ha hc (sec l) h _ hi]
  obtain ⟨c,hc'⟩ := const s ds
    (fun _ _ h => repr ⟨Or.inr ⟨Bool.false_ne_true,h,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩)
    (fun _ _ h => repr ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨Bool.false_ne_true,h,rfl⟩⟩)
  exact ⟨c,fun a b z i hi => (hc' a b z).symm.trans (eq a b z i hi)⟩

theorem S_4_3_raw_ray_evaluation_v6_v1 (os : T_holo_osgood)
    (charts : T_4_2_sky_open_presentation) (frame : T_4_3_sky_matrix_extension_v4)
    (buffer : T_4_2_common_spin_buffer_v4) (chart : T_4_3_sky_coord_chart)
    (co : T_4_3_sky_frame_const) (glue : T_4_3_sky_glue) (const : T_p1p1_section_O00) :
    T_4_3_raw_ray_evaluation_v6 := by
  intro ι Λ S hs
  have hc : ∀ᶠ x in 𝓝 (0 : MPt), rCompat S x := hs.1.2.2.2.mono fun _ h => h.1
  have vis : ∀ᶠ x in 𝓝 (0 : MPt), Visible S x := by
    filter_upwards [chart ι _ _ _ _ _ _ hs.1] with x h
    intro a b z i hi
    exact ⟨(h _ _ _ _ hi).1,(h _ _ _ _ hi).2.differentiableAt (by decide)⟩
  obtain ⟨E,eq,reg⟩ := rExtension os charts frame hs vis
  let e (x : MPt) (n : Fin 6) (a b : Bool) (z : R4Z) (i : ι) :=
    (E x i (skySpinChart a b z)).col n
  let u (x : MPt) := Classical.epsilon fun p : R4V => ∀ a b z i, r4Sees S x a b z i →
    r4I S i (r4Coord S x a b z i) = ∑ k, p k • e x k a b z i
  let Hm (x : MPt) : R4Mat := Matrix.of fun k l => Classical.epsilon fun h : ℂ =>
    ∀ a b z i, r4Sees S x a b z i →
      h = bundleForm (r4H S i (r4Coord S x a b z i)) (e x k a b z i) (e x l a b z i)
  refine ⟨e,u,Hm,?_⟩
  filter_upwards [hc,vis,eq.eventually_nhds,rUniform charts buffer hs.1.1 vis.self_of_nhds hc E reg]
    with x h v tr ang
  have he := tr.self_of_nhds
  have d (a b : Bool) (z : R4Z) (i : ι) (hi : r4Sees S x a b z i) (n : Fin 6) :
      DifferentiableAt ℂ (fun y : MPt × R4Z => e y.1 n a b y.2 i) (x,z) :=
    differentiableAt_pi.mpr fun m => rDeriv hs.1.1 hs.2.1 v tr a b z (ang a b z) i hi m n
  have sec (n : Fin 6) : IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (e x n) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a b i z hi
      have dz : DifferentiableAt ℂ (fun w => (x,w)) z :=
        (differentiableAt_const _).prodMk differentiableAt_id
      exact ((d a b z i hi n).comp z dz).differentiableWithinAt
    · intro a b z i j hi hj
      exact congrArg (fun M : R4Mat => M.col n) ((he _ _ _ _ hi).2 j hj).symm
    · intro b z i hz _ _
      have H := (charts.1 false b z true b (z.1⁻¹,z.2)).mpr
        ⟨Or.inr ⟨Bool.false_ne_true,hz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
      simp only [e,zpow_zero,one_smul,H]
    · intro a z i hz _ _
      have H := (charts.1 a false z a true (z.1,z.2⁻¹)).mpr
        ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨Bool.false_ne_true,hz,rfl⟩⟩
      simp only [e,zpow_zero,one_smul,H]
  have li (a b : Bool) (z : R4Z) (i : ι) (hi : r4Sees S x a b z i) :
      LinearIndependent ℂ (fun k => e x k a b z i) :=
    Matrix.linearIndependent_col_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (he a b z i hi).1)
  exact ⟨sec,fun a b z i hi => ⟨li a b z i hi,d a b z i hi,
    Classical.epsilon_spec (rReadI co hs h v (e x) sec li) a b z i hi,
    fun k l => Classical.epsilon_spec (rReadPair glue const hs h v (e x) sec k l) a b z i hi⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
