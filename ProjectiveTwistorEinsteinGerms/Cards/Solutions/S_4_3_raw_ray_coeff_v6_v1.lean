module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_coeff_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_kernel_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O11
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Prod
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

/-- Along a vector in the kernel of `dq`, multiplication by a matrix depending on `q`
commutes with the directional derivative. -/
private theorem rAlong
    {q : MPt × (ℂ × ℂ) → Fin 5 → ℂ} {K : (Fin 5 → ℂ) → R4Mat}
    {e : MPt × (ℂ × ℂ) → R4V} {p : MPt × (ℂ × ℂ)}
    (hq : DifferentiableAt ℂ q p) (hK : ∀ l k, DifferentiableAt ℂ (fun y => K y l k) (q p))
    (he : DifferentiableAt ℂ e p) :
    DifferentiableAt ℂ (fun s => (K (q s)).mulVec (e s)) p ∧
      ∀ d, fderiv ℂ q p d = 0 →
        fderiv ℂ (fun s => (K (q s)).mulVec (e s)) p d =
          (K (q p)).mulVec (fderiv ℂ e p d) := by
  have hKq (l k : Fin 6) :=
    (hK l k).hasFDerivAt.comp p hq.hasFDerivAt
  have hek (k : Fin 6) := (differentiableAt_pi.1 he k).hasFDerivAt
  have hd (l : Fin 6) :
      HasFDerivAt (fun s => ∑ k, K (q s) l k * e s k)
        (∑ k, (K (q p) l k • fderiv ℂ (fun s => e s k) p +
          e p k • (fderiv ℂ (fun y => K y l k) (q p)).comp (fderiv ℂ q p))) p :=
    HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hKq l k).fun_mul (hek k))
  have h : DifferentiableAt ℂ (fun s => (K (q s)).mulVec (e s)) p :=
    differentiableAt_pi.2 fun l => (hd l).differentiableAt
  refine ⟨h, ?_⟩
  intro d hdq
  funext l
  have hl := congrArg (fun L : _ →L[ℂ] ℂ => L d) (fderiv_apply h l)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hl
  rw [← hl]
  change fderiv ℂ (fun s => ∑ k, K (q s) l k * e s k) p d = _
  rw [(hd l).fderiv]
  simp only [sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, hdq, map_zero, smul_zero,
    add_zero, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_apply he k]
  rfl

private theorem osa {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (os : T_holo_osgood)
    {f : P → ℂ} {p : P} (h : ∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) :
    AnalyticAt ℂ f p := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact os _ U f ho (fun y hy => (hU hy : DifferentiableAt ℂ f y).differentiableWithinAt) p hx

private theorem segreDiff (c : Bool × Bool) : Differentiable ℂ (nullDir c) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  intro z
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 z.1).comp z differentiableAt_fst).mul
    ((hs c.2 p.2 z.2).comp z differentiableAt_snd)

private abbrev Space := MPt × R4Z
private abbrev Frame (ι : Type) := MPt → Fin 6 → Bool → Bool → R4Z → ι → R4V
private abbrev RayChart (S : RayTuple ι) (a b : Bool) (i : ι) (y : Space) :=
  r4Coord S y.1 a b y.2 i
private abbrev Col (E : Frame ι) (k : Fin 6) (a b : Bool) (i : ι) (y : Space) :=
  E y.1 k a b y.2 i
private abbrev EvalAt (S : RayTuple ι) (E : Frame ι) (x : MPt) :=
  (∀ k, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E x k)) ∧
  ∀ a b z i, r4Sees S x a b z i →
    LinearIndependent ℂ (fun k => E x k a b z i) ∧
    (∀ k, DifferentiableAt ℂ (Col E k a b i) (x,z))
private abbrev BMap := MPt ≃ₗ[ℂ] MPt
private abbrev Lift (ι : Type) := Bool → Bool → ι → R4Z → R4Z
private abbrev Dir (B : BMap) (a b : Bool) (z : R4Z) := B (nullDir (a,b) z)
private abbrev vel (B : BMap) (W : Lift ι) (a b : Bool) (z : R4Z) (i : ι) : Space :=
  (Dir B a b z, W a b i z)
private abbrev Lifts (S : RayTuple ι) (x : MPt) (B : BMap) (W : Lift ι) :=
  ∀ a b i z, r4Sees S x a b z i → DifferentiableAt ℂ (W a b i) z ∧ ∀ v w,
    fderiv ℂ (RayChart S a b i) (x,z) (v,w) = 0 ↔
      ∃ t : ℂ, v = t • Dir B a b z ∧ w = t • W a b i z

private def mat (E : Frame ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) : R4Mat :=
  Matrix.of fun l k => E x k a b z i l
private def readD (E : Frame ι) (x : MPt) (k : Fin 6) (B : BMap) (W : Lift ι)
    (a b : Bool) (z : R4Z) (i : ι) : R4V :=
  (mat E x a b z i)⁻¹.mulVec (fderiv ℂ (Col E k a b i) (x,z) (vel B W a b z i))

private theorem matUnit {S : RayTuple ι} {x : MPt} {E : Frame ι}
    (he : EvalAt S E x) {a b z i} (hi : r4Sees S x a b z i) :
    IsUnit (mat E x a b z i).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp
      (show LinearIndependent ℂ (mat E x a b z i).col from (he.2 _ _ _ _ hi).1))

private theorem matEval (E : Frame ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) (u : R4V) :
    (mat E x a b z i).mulVec u = ∑ m, u m • E x m a b z i := by
  funext r
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,mat,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem velKer {S : RayTuple ι} {x : MPt} {B : BMap} {W : Lift ι}
    (hw : Lifts S x B W) {a b z i} (hi : r4Sees S x a b z i) :
    fderiv ℂ (RayChart S a b i) (x,z) (vel B W a b z i) = 0 :=
  ((hw _ _ _ _ hi).2 _ _).mpr ⟨1,(one_smul _ _).symm,(one_smul _ _).symm⟩

private theorem velEq {S : RayTuple ι} {x : MPt} {B : BMap} {W : Lift ι}
    (hw : Lifts S x B W) {a b z i} (hi : r4Sees S x a b z i)
    {r : Space} (hk : fderiv ℂ (RayChart S a b i) (x,z) r = 0)
    {t : ℂ} (ht : r.1 = t • Dir B a b z) : r = t • vel B W a b z i := by
  obtain ⟨s,hs,hs'⟩ := ((hw _ _ _ _ hi).2 r.1 r.2).mp hk
  have hn : Dir B a b z ≠ 0 := by
    intro eq
    have hz : nullDir (a,b) z = 0 := B.injective (eq.trans (map_zero B).symm)
    have h := congrFun hz (p1Hat a,p1Hat b)
    simp [nullDir,p1Spinor] at h
  have e : s = t := smul_left_injective ℂ hn (hs.symm.trans ht)
  subst s
  exact Prod.ext ht hs'

private theorem readReg {S : RayTuple ι} {x : MPt} {E : Frame ι} {B : BMap} {W : Lift ι}
    (invD : T_matrix_inv_differentiableAt) (os : T_holo_osgood)
    (hc : Visible S x) (he : ∀ᶠ y in 𝓝 x, EvalAt S E y) (hw : Lifts S x B W)
    (k : Fin 6) {a b z i} (hi : r4Sees S x a b z i) :
    DifferentiableAt ℂ (fun p => readD E x k B W a b p i) z := by
  have hE := he.self_of_nhds
  have d : DifferentiableAt ℂ (fun p => (x,p)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have eD : ∀ᶠ p in 𝓝 (x,z), DifferentiableAt ℂ (Col E k a b i) p := by
    have ct : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x) := continuousAt_fst
    filter_upwards [(hc _ _ _ _ hi).1,ct.eventually he] with p hp hv
    exact (hv.2 _ _ _ _ hp).2 k
  have da : AnalyticAt ℂ (Col E k a b i) (x,z) :=
    analyticAt_pi_iff.mpr fun j => osa os (eD.mono fun _ h => differentiableAt_pi.mp h j)
  have dv : DifferentiableAt ℂ (fun p => vel B W a b p i) z :=
    (B.toLinearMap.toContinuousLinearMap.differentiableAt.comp z
      (segreDiff (a,b) z)).prodMk (hw _ _ _ _ hi).1
  have dc : DifferentiableAt ℂ
      (fun p => fderiv ℂ (Col E k a b i) (x,p) (vel B W a b p i)) z :=
    (da.fderiv.differentiableAt.comp z d).clm_apply dv
  have di := invD R4Z (Fin 6) (fun p => mat E x a b p i) z
    (fun r j => differentiableAt_pi.mp (((hE.2 _ _ _ _ hi).2 j).comp z d) r)
    (matUnit hE hi).ne_zero
  unfold readD
  exact differentiableAt_pi.mpr fun r => DifferentiableAt.fun_sum (u := Finset.univ) fun j _ =>
    (di r j).fun_mul (differentiableAt_pi.mp dc j)

private theorem readAtlas {S : RayTuple ι} {x : MPt} {E : Frame ι} {B : BMap} {W : Lift ι}
    (ha : rAtlas S) (hg : rBun S) (hc : Visible S x)
    (he : ∀ᶠ y in 𝓝 x, EvalAt S E y) (hw : Lifts S x B W) (k : Fin 6)
    {a b z i j} (hi : r4Sees S x a b z i) (hj : r4Sees S x a b z j) :
    readD E x k B W a b z i = readD E x k B W a b z j := by
  let d := vel B W a b z i
  let q := RayChart S a b i
  let g := r4G S i j
  let F := mat E x a b z i
  let H := mat E x a b z j
  have hu : r4O S i j ∈ 𝓝 (q (x,z)) := (ha.2.1 i j).1.mem_nhds (rOverlap ha hi hj).1
  have hq : RayChart S a b j =ᶠ[𝓝 (x,z)] r4Phi S i j ∘ q := by
    filter_upwards [(hc _ _ _ _ hi).1,(hc _ _ _ _ hj).1] with p hp hp'
    exact (rOverlap ha hp hp').2.symm
  have hde : DifferentiableAt ℂ q (x,z) := (hc _ _ _ _ hi).2
  have hk : fderiv ℂ q (x,z) d = 0 := velKer hw hi
  have hkj : fderiv ℂ (RayChart S a b j) (x,z) d = 0 := by
    rw [hq.fderiv_eq,fderiv_comp _ ((ha.2.2.2.1 i j).differentiableAt hu) hde,
      ContinuousLinearMap.comp_apply,hk,map_zero]
  have hv : d = vel B W a b z j := by
    simpa only [one_smul] using velEq hw hj hkj (t := 1) (one_smul _ _).symm
  have hcol (m : Fin 6) :
      Col E m a b j =ᶠ[𝓝 (x,z)] fun p => (g (q p)).mulVec (Col E m a b i p) := by
    have ct : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x) := continuousAt_fst
    filter_upwards [(hc _ _ _ _ hi).1,(hc _ _ _ _ hj).1,ct.eventually he] with p hp hp' h
    exact (h.1 m).2.1 _ _ _ i j hp hp'
  have hE := he.self_of_nhds
  have hd := (rAlong (K := g) hde (fun l m => (hg.1 i j l m).differentiableAt hu)
    ((hE.2 _ _ _ _ hi).2 k)).2 d hk
  have hmat : H = g (q (x,z)) * F := by
    ext l m
    exact congrFun (hcol m).self_of_nhds l
  have hmul : H.mulVec (readD E x k B W a b z i) =
      fderiv ℂ (Col E k a b j) (x,z) (vel B W a b z j) := by
    rw [← hv,(hcol k).fderiv_eq,hd,hmat]
    have heq : F.mulVec (readD E x k B W a b z i) =
        fderiv ℂ (Col E k a b i) (x,z) d := by
      change F.mulVec (F⁻¹.mulVec _) = _
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (matUnit hE hi),Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec,heq]
  change _ = H⁻¹.mulVec _
  rw [← hmul,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (matUnit hE hj),Matrix.one_mulVec]

private theorem readSpin {S : RayTuple ι} {x : MPt} {E : Frame ι} {B : BMap} {W : Lift ι}
    (ha : rAtlas S) (hc : Visible S x)
    (hs : ∀ᶠ y in 𝓝 x, rCompat S y) (he : ∀ᶠ y in 𝓝 x, EvalAt S E y)
    (hw : Lifts S x B W) (k : Fin 6)
    {a b c d z i} (hi : r4Sees S x a b z i) (g : R4Z → R4Z) (dg : DifferentiableAt ℂ g z)
    (same : ∀ᶠ p in 𝓝 z, P1P1Same a b p c d (g p))
    (t : ℂ) (ht : nullDir (a,b) z = t • nullDir (c,d) (g z)) :
    readD E x k B W a b z i = t • readD E x k B W c d (g z) i := by
  let f (p : Space) : Space := (p.1,g p.2)
  let u := vel B W a b z i
  let u' := vel B W c d (g z) i
  have hj := (rRepr ha hs.self_of_nhds same.self_of_nhds i hi).1
  have df : HasFDerivAt f ((ContinuousLinearMap.fst ℂ MPt R4Z).prod
      ((fderiv ℂ g z).comp (ContinuousLinearMap.snd ℂ MPt R4Z))) (x,z) :=
    hasFDerivAt_fst.prodMk (dg.hasFDerivAt.comp (x,z) hasFDerivAt_snd)
  have fst : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x) := continuousAt_fst
  have snd : Tendsto Prod.snd (𝓝 (x,z)) (𝓝 z) := continuousAt_snd
  have hq : RayChart S a b i =ᶠ[𝓝 (x,z)] RayChart S c d i ∘ f := by
    filter_upwards [(hc _ _ _ _ hi).1,fst.eventually hs,snd.eventually same] with p h h' hp
    exact (rRepr ha h' hp i h).2
  have hdq : DifferentiableAt ℂ (RayChart S c d i) (f (x,z)) := (hc _ _ _ _ hj).2
  have hk : fderiv ℂ (RayChart S c d i) (x,g z) (fderiv ℂ f (x,z) u) = 0 := by
    have hk' := velKer hw hi
    rw [hq.fderiv_eq,fderiv_comp _ hdq df.differentiableAt] at hk'
    exact hk'
  have hv : fderiv ℂ f (x,z) u = t • u' := by
    apply velEq hw hj hk
    rw [df.fderiv]
    change B (nullDir (a,b) z) = t • B (nullDir (c,d) (g z))
    rw [ht,map_smul]
  have hcol (m : Fin 6) : Col E m a b i =ᶠ[𝓝 (x,z)] Col E m c d i ∘ f := by
    filter_upwards [(hc _ _ _ _ hi).1,fst.eventually hs,snd.eventually same,
      fst.eventually he] with p h h' hp hE
    exact rSec ha h' (hE.1 m) hp i h
  have hm : mat E x a b z i = mat E x c d (g z) i := by
    ext l m
    exact congrFun (hcol m).self_of_nhds l
  have hde : DifferentiableAt ℂ (Col E k c d i) (f (x,z)) :=
    (he.self_of_nhds.2 _ _ _ _ hj).2 k
  unfold readD
  rw [hm,(hcol k).fderiv_eq,fderiv_comp _ hde df.differentiableAt,
    ContinuousLinearMap.comp_apply,hv,map_smul,Matrix.mulVec_smul]

private theorem spinFlip (j : Fin 2) (z : ℂ) (hn : z ≠ 0) :
    p1Spinor false z j = z * p1Spinor true z⁻¹ j := by
  fin_cases j <;> simp [p1Spinor,p1Hat,hn]

private theorem fromO11 (poly : T_p1p1_section_O11) (B : BMap)
    (f : Bool → Bool → R4Z → ℂ)
    (df : ∀ a b, Differentiable ℂ (f a b))
    (t1 : ∀ b (z : R4Z), z.1 ≠ 0 → f false b z = z.1 * f true b (z.1⁻¹,z.2))
    (t2 : ∀ a (z : R4Z), z.2 ≠ 0 → f a false z = z.2 * f a true (z.1,z.2⁻¹)) :
    ∃ C : FixedTangent.Index → ℂ, ∀ a b z, ∑ j, Dir B a b z j * C j = f a b z := by
  obtain ⟨α,β,γ,δ,h⟩ := poly f df t1 t2
  let A : MPt →ₗ[ℂ] ℂ :=
    { toFun := fun v => α * v (0,0) + β * v (1,0) + γ * v (0,1) + δ * v (1,1)
      map_add' := by intro u v; simp only [Pi.add_apply]; ring
      map_smul' := by intro t v; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  let L := A.comp B.symm.toLinearMap
  refine ⟨fun j => L (Pi.single j 1),?_⟩
  intro a b z
  have lin (v : MPt) : ∑ j, v j * L (Pi.single j 1) = L v := by
    have hv : ∑ j, v j • (Pi.single j 1 : MPt) = v := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L hv
  rw [lin]
  change A (B.symm (B (nullDir (a,b) z))) = _
  rw [B.symm_apply_apply]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h z
  cases a <;> cases b <;>
    simp [A,nullDir,p1Spinor,p1Hat,h₁,h₂,h₃,h₄] <;> ring

private theorem linearRead {S : RayTuple ι} {x : MPt} {E : Frame ι} {B : BMap} {W : Lift ι}
    (glue : T_4_3_sky_glue) (poly : T_p1p1_section_O11)
    (invD : T_matrix_inv_differentiableAt) (os : T_holo_osgood)
    (ha : rAtlas S) (hg : rBun S) (hc : Visible S x)
    (hs : ∀ᶠ y in 𝓝 x, rCompat S y) (he : ∀ᶠ y in 𝓝 x, EvalAt S E y)
    (hw : Lifts S x B W) (k : Fin 6) :
    ∃ C : FixedTangent.Index × Fin 6 → ℂ, ∀ a b z i, r4Sees S x a b z i →
      ∀ m, ∑ j, Dir B a b z j * C (j,m) = readD E x k B W a b z i m := by
  obtain ⟨f,df,hf⟩ := glue ι 5 (r4O S) (r4Q S x) R4V (readD E x k B W)
    (fun a b z => by
      have hi := rOwn hs.self_of_nhds a b z
      exact ⟨_,(rVisible hc hi).1,readReg invD os hc he hw k hi⟩)
    (fun _ _ _ _ _ hi hj => readAtlas ha hg hc he hw k hi hj)
  have spin {a b c d : Bool} {z : R4Z} (g : R4Z → R4Z) (dg : DifferentiableAt ℂ g z)
      (same : ∀ᶠ p in 𝓝 z, P1P1Same a b p c d (g p))
      (t : ℂ) (ht : nullDir (a,b) z = t • nullDir (c,d) (g z)) :
      f a b z = t • f c d (g z) := by
    have hi := rOwn hs.self_of_nhds a b z
    have hj := (rRepr ha hs.self_of_nhds same.self_of_nhds _ hi).1
    rw [hf _ _ _ _ hi,hf _ _ _ _ hj]
    exact readSpin ha hc hs he hw k hi g dg same t ht
  have first (b : Bool) (z : R4Z) (hz : z.1 ≠ 0) :
      f false b z = z.1 • f true b (z.1⁻¹,z.2) := by
    refine spin (fun p => (p.1⁻¹,p.2))
      ((differentiableAt_fst.fun_inv hz).prodMk differentiableAt_snd) ?_ _ ?_
    · filter_upwards [continuousAt_fst.eventually_ne hz] with p hp
      exact ⟨Or.inr ⟨Bool.false_ne_true,hp,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    · funext j
      simp only [nullDir,Pi.smul_apply,smul_eq_mul,spinFlip j.1 z.1 hz,mul_assoc]
  have second (a : Bool) (z : R4Z) (hz : z.2 ≠ 0) :
      f a false z = z.2 • f a true (z.1,z.2⁻¹) := by
    refine spin (fun p => (p.1,p.2⁻¹))
      (differentiableAt_fst.prodMk (differentiableAt_snd.fun_inv hz)) ?_ _ ?_
    · filter_upwards [continuousAt_snd.eventually_ne hz] with p hp
      exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨Bool.false_ne_true,hp,rfl⟩⟩
    · funext j
      simp only [nullDir,Pi.smul_apply,smul_eq_mul,spinFlip j.2 z.2 hz]
      ring
  have cf (m : Fin 6) := fromO11 poly B (fun a b z => f a b z m)
    (fun a b z => differentiableAt_pi.mp (df a b z) m)
    (fun b z hz => congrFun (first b z hz) m)
    (fun a z hz => congrFun (second a z hz) m)
  choose C hC using cf
  refine ⟨fun p => C p.2 p.1,fun a b z i hi m => ?_⟩
  rw [← hf a b z i hi]
  exact hC m a b z

/-- Read the vertical derivative in the evaluation frame. Ray-chart
changes contribute no derivative of the transition along the kernel,
and source-chart changes contribute precisely the Segre weight.
Apply the classification of sections and rescale to every velocity. -/
theorem S_4_3_raw_ray_coeff_v6_v1
    (ker : T_4_3_raw_ray_kernel_v6) (chart : T_4_3_sky_coord_chart)
    (invD : T_matrix_inv_differentiableAt) (os : T_holo_osgood)
    (glue : T_4_3_sky_glue) (poly : T_p1p1_section_O11) : T_4_3_raw_ray_coeff_v6 := by
  intro ι Λ S h E he
  filter_upwards [ker ι _ _ _ _ _ _ h.1,chart ι _ _ _ _ _ _ h.1,
    h.1.2.2.2.eventually_nhds,he.eventually_nhds] with x hk hc hs hE
  obtain ⟨B,hB⟩ := hk
  choose W hW using hB
  have vis : Visible S x := fun a b z i hi =>
    ⟨(hc a b z i hi).1,(hc a b z i hi).2.differentiableAt (by decide)⟩
  intro k
  obtain ⟨C,hC⟩ := linearRead glue poly invD os h.1.1 h.2.1 vis
    (hs.mono fun _ h' => h'.1) hE (B := B) (W := W) hW k
  refine ⟨C,?_⟩
  intro a b z i hi w hw
  obtain ⟨t,hv,hw'⟩ := ((hW a b i z hi).2 w.1 w.2).mp hw
  have ew : w = t • vel B W a b z i := Prod.ext hv hw'
  have hr : ∑ m, readD E x k B W a b z i m • E x m a b z i =
      fderiv ℂ (Col E k a b i) (x,z) (vel B W a b z i) := by
    rw [← matEval,readD,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (matUnit hE.self_of_nhds hi),Matrix.one_mulVec]
  change _ = fderiv ℂ (Col E k a b i) (x,z) w
  rw [hv,ew,map_smul,← hr,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← hC a b z i hi m,smul_smul,Finset.mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Dir]

end ProjectiveTwistorEinsteinGerms.Cards
