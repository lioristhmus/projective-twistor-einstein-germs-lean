module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_ray_evaluation_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_matrix_extension_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_common_spin_buffer_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation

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

variable {ι : Type} {k : ℕ}

private abbrev rAtlas (S : RayTuple ι) :=
  IsHoloAtlas 5 (r4U S) (r4O S) (r4Phi S)
private abbrev rCompat (S : RayTuple ι) (x : MPt) :=
  IsSkyChartCompatible (r4O S) (r4Phi S) (r4Q S x)
private abbrev rBun (S : RayTuple ι) :=
  IsHoloBundle (r4U S) (r4O S) (r4Phi S) 6 (r4G S)

private theorem rIntro {S : RayTuple ι} {l : ℂ} (ho : IsRayObjectT l S) :
    rAtlas S ∧ rBun S ∧ (∃ E : Fin 6 → Bool → Bool → R4Z → ι → R4V,
      (∀ m, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S 0) 0 0 (E m)) ∧
      ∀ a b z i, r4Sees S 0 a b z i → LinearIndependent ℂ (fun m => E m a b z i)) := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  change IsRayObject l U O φ α c Q G H I Y T at ho
  exact ⟨ho.1.1.1,ho.1.2.1,ho.1.2.2.2.2.2.2.2.1⟩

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

private theorem rSec {S : RayTuple ι} (h : rAtlas S) (hc : rCompat S 0)
    {e : Bool → Bool → R4Z → ι → R4V}
    (s : IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S 0) 0 0 e)
    {a b z c d w} (h' : P1P1Same a b z c d w) (i : ι) (hi : r4Sees S 0 a b z i) :
    e a b z i = e c d w i := by
  have hf : P1P1Same a b z c b (w.1,z.2) := ⟨h'.1,Or.inl ⟨rfl,rfl⟩⟩
  have hm := (rRepr h hc hf i hi).1
  have hr := (rRepr h hc h' i hi).1
  trans e c b (w.1,z.2) i
  · refine pOne h'.1 (D := fun a' u => r4Sees S 0 a' b (u,z.2) i)
      (f := fun a' u => e a' b (u,z.2) i) hi hm ?_
    intro u hu h₁ h₂
    simpa using s.2.2.1 b (u,z.2) i hu h₁ h₂
  · refine pOne h'.2 (D := fun b' u => r4Sees S 0 c b' (w.1,u) i)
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

private theorem rExtension (os : T_holo_osgood) (charts : T_4_2_sky_open_presentation)
    (frame : T_4_3_sky_matrix_extension_v4)
    {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    {S : GenerationParam k → RayTuple ι} (hs : IsIndependentRayFamilyV4 Ω L S)
    (p : GenerationParam k) (hp : p ∈ Ω) :
    ∃ E : R4Base k → ι → SkySpinPoint → R4Mat,
      (∀ᶠ y : R4Base k in 𝓝 (p,0), ∀ a b z i, r4Sees (S y.1) y.2 a b z i →
        IsUnit (E y i (skySpinChart a b z)).det ∧
        ∀ j, r4Sees (S y.1) y.2 a b z j →
          r4G (S y.1) i j (r4Coord (S y.1) y.2 a b z i) * E y i (skySpinChart a b z)
            = E y j (skySpinChart a b z)) ∧
      ∀ a b z i, r4Sees (S p) 0 a b z i → ∀ m n,
        AnalyticAt ℂ (fun w : R4Base k × R4Z => E w.1 i (skySpinChart a b w.2) m n) ((p,0),z) := by
  let o : R4Base k := (p,0)
  let V (t : R4Base k) := rPatch (S (o+t).1) (o+t).2
  let G (t : R4Base k) := rMat (S (o+t).1) (o+t).2
  obtain ⟨ha,_,e,he,hli⟩ := rIntro (hs.2.2.1 p hp)
  obtain ⟨co,reg⟩ := hs.2.2.2 p hp
  have hc : rCompat (S p) 0 := co.self_of_nhds
  have v0 (i : ι) : V 0 i = rPatch (S p) 0 i := by simp only [V,add_zero,o]
  have g0 (i j : ι) : G 0 i j = rMat (S p) 0 i j := by simp only [G,add_zero,o]
  have cv (q : SkySpinPoint) : ∃ i, q ∈ V 0 i := by
    let r := rQRep (S p) 0 q
    refine ⟨r.1,?_⟩
    rw [v0]
    exact (hc q.out.1.1 q.out.1.2 q.out.2 q.out.1.1 q.out.1.2 q.out.2
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  have all : ∀ᶠ y : R4Base k in 𝓝 o, rAtlas (S y.1) ∧ rBun (S y.1) ∧ rCompat (S y.1) y.2 := by
    have f : ContinuousAt (@Prod.fst (GenerationParam k) MPt) o := continuousAt_fst
    filter_upwards [co,f.eventually (hs.1.mem_nhds hp)] with y hy h
    exact ⟨(rIntro (hs.2.2.1 _ h)).1,(rIntro (hs.2.2.1 _ h)).2.1,hy⟩
  let σ (w : R4Base k × R4Z) := (o+w.1,w.2)
  have ana (z : R4Z) : AnalyticAt ℂ σ (0,z) :=
    (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have shifted (z : R4Z) : Tendsto σ (𝓝 (0,z)) (𝓝 (o,z)) := by
    have e : σ (0,z) = (o,z) := by simp [σ]
    exact e ▸ (ana z).continuousAt.tendsto
  have near : Tendsto (fun t => o+t) (𝓝 0) (𝓝 o) := by
    simpa using (show ContinuousAt (fun t : R4Base k => o+t) 0 from continuousAt_const.add continuousAt_id).tendsto
  have zero i a b z (h : skySpinChart a b z ∈ V 0 i) : r4Sees (S p) 0 a b z i :=
    (rPatchEq charts ha hc a b z i).1.mp ((v0 i) ▸ h)
  have vis i a b z (h : skySpinChart a b z ∈ V 0 i) :
      ∀ᶠ w : R4Base k × R4Z in 𝓝 (0,z), skySpinChart a b w.2 ∈ V w.1 i := by
    have f : ContinuousAt (@Prod.fst (R4Base k) R4Z) (0,z) := continuousAt_fst
    filter_upwards [f.eventually (near.eventually all),
      (shifted z).eventually (reg _ _ _ _ (zero _ _ _ _ h)).1] with w hw hm
    exact (rPatchEq charts hw.1 hw.2.2 a b w.2 i).1.mpr hm
  have coc : ∀ᶠ t in 𝓝 (0 : R4Base k), ∀ x i, x ∈ V t i →
      G t i i x = 1 ∧ ∀ j l, x ∈ V t j → x ∈ V t l →
        G t j l x * G t i j x = G t i l x := by
    filter_upwards [near.eventually all] with t ht
    exact fun x => rCoc ht.1 ht.2.1 (rQRep (S (o+t).1) (o+t).2 x)
  have ag i j a b z (hi : skySpinChart a b z ∈ V 0 i) (hj : skySpinChart a b z ∈ V 0 j)
      (m n : Fin 6) :
      AnalyticAt ℂ (fun w : R4Base k × R4Z => G w.1 i j (skySpinChart a b w.2) m n) (0,z) := by
    have hd := (reg _ _ _ _ (zero _ _ _ _ hi)).2.2.1 j (zero _ _ _ _ hj) m n
    have hf : AnalyticAt ℂ (fun w => r4Edge S a b i j w m n) (σ (0,z)) := by
      simp only [σ,add_zero]
      exact hd
    apply (hf.comp (ana z)).congr
    have f : ContinuousAt (@Prod.fst (R4Base k) R4Z) (0,z) := continuousAt_fst
    filter_upwards [f.eventually (near.eventually all),
      (shifted z).eventually (reg _ _ _ _ (zero _ _ _ _ hi)).1] with w hw hm
    exact congrArg (fun M : R4Mat => M m n) ((rPatchEq charts hw.1 hw.2.2 a b w.2 i).2 hm j).symm
  obtain ⟨hb,ab⟩ := rCenterOK os charts ha hc e he hli (by
    intro i a b
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have f : ContinuousAt (fun w => (o,w)) z := continuousAt_const.prodMk continuousAt_id
    exact f.eventually (reg a b z i hz).1)
  obtain ⟨E,he',hE,_⟩ := frame V G (rCenter e) cv vis coc ag
    (by simp only [v0,g0]; exact hb) (by simp only [v0]; exact ab)
  refine ⟨fun y => E (y-o),?_,?_⟩
  · have t : Tendsto (fun y => y-o) (𝓝 o) (𝓝 0) := by
      simpa using (show ContinuousAt (fun y => y-o) o from continuousAt_id.sub continuousAt_const).tendsto
    filter_upwards [t.eventually he',all] with y hy hd
    simp only [V,G,add_sub_cancel] at hy
    intro a b z i hi
    obtain ⟨h₁,h₂⟩ := rPatchEq charts hd.1 hd.2.2 a b z i
    have hh := hy _ _ (h₁.mpr hi)
    refine ⟨hh.1,fun j hj => ?_⟩
    rw [← h₂ hi j]
    exact hh.2 _ ((rPatchEq charts hd.1 hd.2.2 a b z j).1.mpr hj)
  · intro a b z i h m n
    have vi : skySpinChart a b z ∈ V 0 i := by
      rw [v0]; exact (rPatchEq charts ha hc a b z i).1.mpr h
    let τ (w : R4Base k × R4Z) := (w.1-o,w.2)
    have hτ : AnalyticAt ℂ τ (o,z) := (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
    have hm : AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        E w.1 i (skySpinChart a b w.2) m n) (τ (o,z)) := by
      simp only [τ,sub_self]; exact hE _ _ _ _ vi m n
    exact hm.comp hτ

private abbrev Ang (S : RayTuple ι) (x : MPt) (E : ι → SkySpinPoint → R4Mat)
    (a b : Bool) (z : R4Z) : Prop :=
  ∃ i, (∀ᶠ w in 𝓝 z, r4Sees S x a b w i) ∧
    DifferentiableAt ℂ (fun w => r4Coord S x a b w i) z ∧
    ∀ m n, DifferentiableAt ℂ (fun w => E i (skySpinChart a b w) m n) z

private theorem coord {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    ∃ e : ℂ → ℂ, e z = w ∧ DifferentiableAt ℂ e z ∧
      ∀ᶠ u in 𝓝 z, P1Same a u b (e u) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,nz,rfl⟩
  · exact ⟨id,rfl,differentiableAt_id,Eventually.of_forall fun _ => Or.inl ⟨rfl,rfl⟩⟩
  · refine ⟨fun u => u⁻¹,rfl,differentiableAt_id.inv nz,?_⟩
    filter_upwards [eventually_ne_nhds nz] with u hu using Or.inr ⟨ab,hu,rfl⟩


private theorem other (charts : T_4_2_sky_open_presentation)
    {S : RayTuple ι} (h : rAtlas S) {x} (hc : rCompat S x)
    {E : ι → SkySpinPoint → R4Mat} {a b z c d w}
    (ang : Ang S x E a b z) (eq : skySpinChart c d w = skySpinChart a b z) :
    Ang S x E c d w := by
  obtain ⟨i,hi,hd,he⟩ := ang
  have hp := (charts.1 _ _ _ _ _ _).mp eq
  obtain ⟨e,ee,de,pe⟩ := coord hp.1
  obtain ⟨f,ef,df,pf⟩ := coord hp.2
  let ψ (y : R4Z) := (e y.1,f y.2)
  have dg : DifferentiableAt ℂ ψ w :=
    (de.comp w differentiableAt_fst).prodMk (df.comp w differentiableAt_snd)
  have hψ : ψ w = z := Prod.ext ee ef
  rw [← hψ] at hi hd he
  have same : ∀ᶠ u in 𝓝 w, P1P1Same c d u a b (ψ u) := by
    filter_upwards [continuousAt_fst.tendsto.eventually pe, continuousAt_snd.tendsto.eventually pf]
      with u h1 h2 using ⟨h1,h2⟩
  have alt : ∀ᶠ u in 𝓝 w, r4Sees S x c d u i ∧
      r4Coord S x a b (ψ u) i = r4Coord S x c d u i := by
    filter_upwards [same,dg.continuousAt.eventually hi] with u hu hm
    exact rRepr h hc ⟨skySpinP1Same_symm hu.1,skySpinP1Same_symm hu.2⟩ i hm
  refine ⟨i,alt.mono fun _ h => h.1,(hd.comp w dg).congr_of_eventuallyEq
    (alt.mono fun _ h => h.2.symm),?_⟩
  intro m n
  apply ((he m n).comp w dg).congr_of_eventuallyEq
  filter_upwards [same] with u hu
  exact congrArg (fun q => E i q m n) ((charts.1 _ _ _ _ _ _).mpr hu)

private theorem angular (charts : T_4_2_sky_open_presentation)
    (buffer : T_4_2_common_spin_buffer_v4)
    {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    {S : GenerationParam k → RayTuple ι} (hs : IsIndependentRayFamilyV4 Ω L S)
    (p : GenerationParam k) (hp : p ∈ Ω)
    (E : R4Base k → ι → SkySpinPoint → R4Mat)
    (he : ∀ a b z i, r4Sees (S p) 0 a b z i → ∀ m n,
        AnalyticAt ℂ (fun w : R4Base k × R4Z => E w.1 i (skySpinChart a b w.2) m n) ((p,0),z)) :
    ∀ᶠ y : R4Base k in 𝓝 (p,0), ∀ a b z, Ang (S y.1) y.2 (E y) a b z := by
  let o : R4Base k := (p,0)
  let V : Unit → Opens SkySpinPoint := fun _ => ⊤
  let D (_ _ : Unit) (t : R4Base k) (q : SkySpinPoint) :=
    ∀ c d w, skySpinChart c d w = q → Ang (S (o+t).1) (o+t).2 (E (o+t)) c d w
  let G : Unit → Unit → R4Base k → SkySpinPoint → ℂ := fun _ _ _ _ => 0
  obtain ⟨co,rg⟩ := hs.2.2.2 p hp
  have co0 := co.self_of_nhds
  have pr : ContinuousAt (@Prod.fst (GenerationParam k) MPt) o := continuousAt_fst
  have near := (pr.eventually (hs.1.mem_nhds hp)).and co
  have ok (i j : Unit) (a b : Bool) (z : R4Z) :
      ∀ᶠ w : R4Base k × R4Z in 𝓝 (0,z), D i j w.1 (skySpinChart a b w.2) := by
    let l := (r4Q (S p) 0 a b z).1
    have hz : r4Sees (S p) 0 a b z l :=
      (co0 a b z a b z ⟨Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩).1
    have h := rg a b z l hz
    have hd : ∀ᶠ y : R4Base k × R4Z in 𝓝 (o,z), ∀ m n,
        AnalyticAt ℂ (fun t : R4Base k × R4Z => E t.1 l (skySpinChart a b t.2) m n) y :=
      eventually_all.mpr fun m => eventually_all.mpr fun n => (he a b z l hz m n).eventually_analyticAt
    let σ (w : R4Base k × R4Z) := (o+w.1,w.2)
    have f : ContinuousAt σ (0,z) :=
      (continuousAt_const.add continuousAt_fst).prodMk continuousAt_snd
    have t : Tendsto σ (𝓝 (0,z)) (𝓝 (o,z)) := by simpa only [σ,add_zero] using f.tendsto
    have c : ContinuousAt (@Prod.fst (R4Base k) R4Z) (o,z) := continuousAt_fst
    filter_upwards [t.eventually hd,t.eventually h.1.eventually_nhds,
      t.eventually h.2.1.eventually_analyticAt,t.eventually (c.eventually near)] with w hw hm hc hy
    intro c' d' y e
    apply other charts (rIntro (hs.2.2.1 _ hy.1)).1 hy.2 (a := a) (b := b) (z := w.2) _ e
    have aux : DifferentiableAt ℂ (fun u => (o+w.1,u)) w.2 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact ⟨l,aux.continuousAt.eventually hm,hc.differentiableAt.comp w.2 aux,
      fun m n => (hw m n).differentiableAt.comp w.2 aux⟩
  obtain ⟨I,_,_,U,r,_,hr,_,_,cover,good⟩ := buffer V (fun _ => ⟨(),trivial⟩) G D
    (fun i j a b z _ _ => ⟨⟨_,hasStrictFDerivAt_const _ _⟩,ok i j a b z⟩)
  filter_upwards [ball_mem_nhds o hr] with y hy
  intro a b z
  obtain ⟨i,hi⟩ := cover (skySpinChart a b z)
  have h : y-o ∈ ball 0 r := by simpa only [mem_ball,dist_zero_right,← dist_eq_norm] using hy
  have e := (good (y-o) h i i _ hi hi).1 a b z rfl
  simpa only [add_sub_cancel] using e

private theorem rDeriv {S : RayTuple ι} {x : MPt} {E : ι → SkySpinPoint → R4Mat}
    (ha : rAtlas S) (g : rBun S)
    (tr : ∀ a b z i, r4Sees S x a b z i → ∀ j, r4Sees S x a b z j →
      r4G S i j (r4Coord S x a b z i) * E i (skySpinChart a b z) = E j (skySpinChart a b z))
    (a b : Bool) (z : R4Z) (hh : Ang S x E a b z)
    (j : ι) (hj : r4Sees S x a b z j) (m n : Fin 6) :
    DifferentiableAt ℂ (fun y => E j (skySpinChart a b y) m n) z := by
  obtain ⟨i,hi,dq,de⟩ := hh
  let q (y : R4Z) := r4Coord S x a b y i
  have ov : q z ∈ r4O S i j := (rOverlap ha hi.self_of_nhds hj).1
  have op := (ha.2.1 i j).1
  have dv (l : Fin 6) :
      DifferentiableAt ℂ (fun y => r4G S i j (q y) m l) z :=
    ((g.1 i j m l).differentiableAt (op.mem_nhds ov)).comp z dq
  have d : DifferentiableAt ℂ (fun y =>
      ∑ l, r4G S i j (q y) m l * E i (skySpinChart a b y) l n) z :=
    DifferentiableAt.fun_sum (fun l _ => (dv l).mul (de l n))
  apply d.congr_of_eventuallyEq
  filter_upwards [hi,dq.continuousAt.eventually (op.mem_nhds ov)] with y hy hm
  have hj' : r4Sees S x a b y j := (ha.2.2.2.2.2.2.1 _ _ _ _ hy hm).1
  rw [← tr _ _ _ _ hy _ hj']
  rfl

theorem S_4_3_joint_ray_evaluation_v4_v1 (os : T_holo_osgood)
    (charts : T_4_2_sky_open_presentation)
    (frame : T_4_3_sky_matrix_extension_v4)
    (buffer : T_4_2_common_spin_buffer_v4) : T_4_3_joint_ray_evaluation_v4 := by
  intro ι k Ω L S hs p hp
  obtain ⟨E,eq,reg⟩ := rExtension os charts frame hs p hp
  let e (y : R4Base k) (n : Fin 6) (a b : Bool) (z : R4Z) (i : ι) :=
    (E y i (skySpinChart a b z)).col n
  refine ⟨e,?_,?_⟩
  · have pr : ContinuousAt (@Prod.fst (GenerationParam k) MPt) (p,0) := continuousAt_fst
    filter_upwards [pr.eventually (hs.1.mem_nhds hp),eq,angular charts buffer hs p hp E reg]
      with y hy he h
    obtain ⟨ha,hg,_⟩ := rIntro (hs.2.2.1 _ hy)
    have tr := fun a b z i hi => (he a b z i hi).2
    constructor
    · intro n
      refine ⟨?_,?_,?_,?_⟩
      · intro a b i z hi
        apply DifferentiableAt.differentiableWithinAt
        exact differentiableAt_pi.mpr (fun m => rDeriv ha hg tr a b z (h a b z) i hi m n)
      · intro a b z i j hi hj
        exact congrArg (fun M : R4Mat => M.col n) (tr _ _ _ _ hi j hj).symm
      · intro b z i hz _ _
        have H := (charts.1 false b z true b (z.1⁻¹,z.2)).mpr
          ⟨Or.inr ⟨Bool.false_ne_true,hz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
        simp only [e,zpow_zero,one_smul,H]
      · intro a z i hz _ _
        have H := (charts.1 a false z a true (z.1,z.2⁻¹)).mpr
          ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨Bool.false_ne_true,hz,rfl⟩⟩
        simp only [e,zpow_zero,one_smul,H]
    · intro a b z i hi
      exact Matrix.linearIndependent_col_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (he a b z i hi).1)
  · intro n a b z i hi
    have hh := eventually_all.mpr (fun m => (reg a b z i hi m n).eventually_analyticAt)
    exact hh.mono fun _ hy => differentiableAt_pi.mpr fun m => (hy m).differentiableAt

end ProjectiveTwistorEinsteinGerms.Cards
