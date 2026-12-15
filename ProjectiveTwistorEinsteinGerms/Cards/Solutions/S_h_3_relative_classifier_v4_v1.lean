module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_classifier_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_ten_germ_determination_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_angular_remarking_v4
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev Z := ℂ × ℂ
private abbrev Y := Fin 5 → ℂ
private abbrev G := (Fin 3 → ℂ) × (Fin 3 → ℂ)
private abbrev X := MPt × G
private abbrev M := Fin 4 ⊕ Fin 6
private abbrev Sky (ι : Type) := Bool → Bool → Z → ι × Y
private abbrev Family (B ι : Type) := B × MPt → Sky ι
private abbrev Motion := G → Bool → Bool → Z → Z

variable {B ι R : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- Solve the ten observation equations, retaining the entire passive base. -/
private theorem finiteInverse [FiniteDimensional ℂ B] (P : M → B × X → ℂ)
    (ha : ∀ m, AnalyticAt ℂ (P m) 0)
    (hi : ∀ v : X, (∀ m, fderiv ℂ (fun x => P m (0,x)) 0 v = 0) → v = 0)
    (ρ : R → B) (F : M → R → ℂ) (hρ : AnalyticAt ℂ ρ 0) (h0 : ρ 0 = 0)
    (hf : ∀ m, AnalyticAt ℂ (F m) 0) (he : ∀ m, F m 0 = P m 0) :
    ∃ u : R → X, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      ∀ᶠ r in 𝓝 0, ∀ m, P m (ρ r,u r) = F m r := by
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  let f := fun p : B × X => (p.1,fun m => P m p)
  let g := fun r : R => (ρ r,fun m => F m r)
  have af : AnalyticAt ℂ f 0 := analyticAt_fst.prod (analyticAt_pi_iff.mpr ha)
  have ag : AnalyticAt ℂ g 0 := hρ.prod (analyticAt_pi_iff.mpr hf)
  have eg : g 0 = f 0 := Prod.ext h0 (funext he)
  let D := (ContinuousLinearMap.fst ℂ B X).prod
    (ContinuousLinearMap.pi fun m => fderiv ℂ (P m) 0)
  have df : HasFDerivAt f D 0 := by
    have d : HasFDerivAt (fun p => fun m => P m p)
        (ContinuousLinearMap.pi fun m => fderiv ℂ (P m) 0) 0 :=
      hasFDerivAt_pi.mpr fun m => (ha m).differentiableAt.hasFDerivAt
    exact hasFDerivAt_fst.prodMk d
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨b,v⟩ h
    obtain rfl : b = 0 := congrArg Prod.fst h
    refine Prod.ext rfl (hi v ?_)
    intro m
    have h' := ((ha m).differentiableAt.hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : B) (0 : X))).fderiv
    exact (congrArg (fun T : X →L[ℂ] ℂ => T v) h').trans (congrFun (congrArg Prod.snd h) m)
  have dim : Module.finrank ℂ (B × X) = Module.finrank ℂ (B × (M → ℂ)) := by
    have d : Module.finrank ℂ MPt = 4 := by
      change Module.finrank ℂ ((Fin 2 × Fin 2) → ℂ) = 4
      simp
    have d₁ : Module.finrank ℂ G = 6 := by simp [G,Module.finrank_prod]
    have d₂ : Module.finrank ℂ (M → ℂ) = 10 := by simp [M]
    change Module.finrank ℂ (B × MPt × G) = _
    rw [Module.finrank_prod,Module.finrank_prod,d,d₁,Module.finrank_prod,d₂]
  let L := (D.toLinearMap.linearEquivOfInjective inj dim).toContinuousLinearEquiv
  have eL : fderiv ℂ f 0 = L.toContinuousLinearMap :=
    df.fderiv.trans (ContinuousLinearMap.ext fun _ => rfl)
  have strict : HasStrictFDerivAt f L.toContinuousLinearMap 0 := by
    rw [← eL]
    exact af.hasStrictFDerivAt
  let e := strict.toOpenPartialHomeomorph f
  have mem : 0 ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have inverse : AnalyticAt ℂ e.symm (f 0) := e.analyticAt_symm' (i := L) mem af eL
  let H := e.symm ∘ g
  have aH : AnalyticAt ℂ H 0 := inverse.comp_of_eq ag eg
  have eH : H 0 = 0 := (congrArg e.symm eg).trans (e.left_inv mem)
  refine ⟨fun r => (H r).2,analyticAt_snd.comp aH,congrArg Prod.snd eH,?_⟩
  have tg : Tendsto g (𝓝 0) (𝓝 (f 0)) := by rw [← eg]; exact ag.continuousAt.tendsto
  filter_upwards [tg.eventually strict.eventually_right_inverse] with r h
  have e' : f (H r) = g r := h
  have b : (H r).1 = ρ r := congrArg Prod.fst e'
  intro m
  rw [← b,Prod.mk.eta]
  exact congrFun (congrArg Prod.snd e') m

private abbrev Vis (s : RelativeContactSeed B ι) (a b : Bool) (z : Z) (i : ι) :=
  AtlasInChart (s.O 0) (s.sky a b z) i

private abbrev acted (Q : Family B ι) (A : Motion) (t : B × X) (a b : Bool) (z : Z) :=
  Q (t.1,t.2.1) a b (A t.2.2 a b z)

private abbrev raw (s : RelativeContactSeed B ι) (Q : Family B ι) (A : Motion)
    (a b : Bool) (z : Z) (i : ι) (x : X) :=
  atlasCoord (s.phi 0) (acted Q A (0,x) a b z) i

/-- A zero variation of the reparametrized incidence has zero point
component by the contact Kodaira map. The remaining variation is killed
by immersion and faithfulness of the angular differential. -/
private theorem faithful (s : RelativeContactSeed B ι) (Q : Family B ι) (A : Motion)
    (zero : Q 0 = s.sky)
    (good : IsSkyAt (s.O 0) (s.phi 0) (s.alpha 0) (s.c 0) (fun x => Q (0,x)) 0)
    (hol : ∀ a b z i, Vis s a b z i → s.HolAt Q a b 0 z i)
    (idA : ∀ a b z, A 0 a b z = z)
    (ha : ∀ a b z, AnalyticAt ℂ (fun p : G × Z => A p.1 a b p.2) (0,z))
    (det : ∀ g : G, (∀ z, fderiv ℂ (fun t => A t false false z) 0 g = 0) → g = 0)
    (v : X) (h : ∀ a b z i, Vis s a b z i → fderiv ℂ (raw s Q A a b z i) 0 v = 0) :
    v = 0 := by
  let V := fun a b z i =>
    fderiv ℂ (fun x => atlasCoord (s.phi 0) (Q (0,x) a b z) i) 0 v.1
  let W := fun a b i => fderiv ℂ (fun z => atlasCoord (s.phi 0) (s.sky a b z) i)
  let T := fun a b z => fderiv ℂ (fun t => A t a b z) 0 v.2
  have total (a b : Bool) (z : Z) (i : ι) (hi : Vis s a b z i) :
      V a b z i + W a b i z (T a b z) = 0 := by
    let f := fun p : (B × MPt) × Z => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
    let D := fderiv ℂ f (0,z)
    have af : AnalyticAt ℂ f (0,z) := (hol a b z i hi).2
    have d : HasFDerivAt f D (0,z) := af.differentiableAt.hasFDerivAt
    have e₁ : V a b z i = D ((0,v.1),0) := by
      have r : HasFDerivAt (fun y : MPt => (((0 : B),y),z))
          ((ContinuousLinearMap.inr ℂ B MPt).prod 0) 0 :=
        (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : B) 0).prodMk (hasFDerivAt_const z 0)
      exact congrArg (fun l : MPt →L[ℂ] Y => l v.1) (d.comp 0 r).fderiv
    have e₂ : W a b i z (T a b z) = D (0,T a b z) := by
      unfold W
      rw [← zero]
      exact congrArg (fun l : Z →L[ℂ] Y => l (T a b z))
        (d.comp z (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : B × MPt) z)).fderiv
    have ad : AnalyticAt ℂ (fun g => A g a b z) 0 :=
      (ha a b z).comp (f := fun g : G => (g,z)) (analyticAt_id.prod analyticAt_const)
    let m := fun x : X => (((0 : B),x.1),A x.2 a b z)
    have dm : HasFDerivAt m
        (((0 : X →L[ℂ] B).prod (ContinuousLinearMap.fst ℂ MPt G)).prod
          ((fderiv ℂ (fun g => A g a b z) 0).comp (ContinuousLinearMap.snd ℂ MPt G))) 0 :=
      ((hasFDerivAt_const (0 : B) (0 : X)).prodMk hasFDerivAt_fst).prodMk
        (ad.differentiableAt.hasFDerivAt.comp (f := @Prod.snd MPt G) (0 : X) hasFDerivAt_snd)
    have dm0 : m 0 = (0,z) := Prod.ext rfl (idA a b z)
    have d' : HasFDerivAt f D (m 0) := dm0.symm ▸ d
    have e := congrArg (fun l : X →L[ℂ] Y => l v) (d'.comp 0 dm).fderiv
    rw [e₁,e₂,← map_add,Prod.mk_add_mk,add_zero,zero_add]
    exact e.symm.trans (h a b z i hi)
  have v₀ : v.1 = 0 := by
    apply good.2.2.2.2.1 v.1
    intro a b z i hi
    change AtlasInChart (s.O 0) (Q 0 a b z) i at hi
    rw [zero] at hi
    have e := congrArg (s.alpha 0 i (atlasCoord (s.phi 0) (s.sky a b z) i)) (total a b z i hi)
    unfold W at e
    rw [map_add,s.legendrian a b z i hi,add_zero,map_zero] at e
    change s.alpha 0 i (atlasCoord (s.phi 0) (Q 0 a b z) i) (V a b z i) = 0
    rw [zero]
    exact e
  refine Prod.ext v₀ (det v.2 ?_)
  intro z
  let i := (s.sky false false z).1
  have hi : Vis s false false z i :=
    (s.compatible _ _ _ _ _ _ ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  have e := total false false z i hi
  unfold V at e
  rw [v₀,map_zero,zero_add] at e
  exact s.embedded.2 false false z i hi (e.trans (map_zero _).symm)

private abbrev readAt (s : RelativeContactSeed B ι) (ρ : R → B)
    (F : R → Sky ι) (a b : Bool) (z : Z) (i : ι) (r : R) :=
  atlasCoord (s.phi (ρ r)) (F r a b z) i

private def GoodMap (s : RelativeContactSeed B ι) (ρ : R → B) (F : R → Sky ι) : Prop :=
  (∀ a b z, AtlasSame (s.O 0) (s.phi 0) (F 0 a b z) (s.sky a b z)) ∧
  (∀ a b z i, Vis s a b z i →
    (∀ᶠ p in 𝓝 ((0 : R),z), AtlasInChart (s.O (ρ p.1)) (F p.1 a b p.2) i) ∧
    AnalyticAt ℂ (fun p : R × Z => readAt s ρ F a b p.2 i p.1) (0,z)) ∧
  ∀ a b z c d w, P1P1Same a b z c d w →
    ∀ᶠ r in 𝓝 0, AtlasSame (s.O (ρ r)) (s.phi (ρ r)) (F r a b z) (F r c d w)

private theorem goodRead {s : RelativeContactSeed B ι} {ρ : R → B}
    {F : R → Sky ι} (h : GoodMap s ρ F) {a b : Bool} {z : Z} {i : ι}
    (v : Vis s a b z i) : AnalyticAt ℂ (readAt s ρ F a b z i) 0 :=
  (h.2.1 a b z i v).2.comp (f := fun t : R => (t,z)) (analyticAt_id.prod analyticAt_const)

private theorem centralRead {s : RelativeContactSeed B ι} {ρ : R → B} (h0 : ρ 0 = 0)
    {F : R → Sky ι} (h : GoodMap s ρ F) {a b : Bool} {z : Z} {i : ι}
    (v : Vis s a b z i) :
    readAt s ρ F a b z i 0 = atlasCoord (s.phi 0) (s.sky a b z) i := by
  let p := F 0 a b z
  let q := s.sky a b z
  have e := h.1 a b z
  have n : s.phi 0 p.1 q.1 p.2 ∈ s.O 0 q.1 i := by
    change s.phi 0 (F 0 a b z).1 (s.sky a b z).1 (F 0 a b z).2 ∈ _
    rw [e.2]
    exact v
  obtain ⟨_,eq⟩ := (s.atlas 0 s.zero).2.2.2.2.2.2.1 _ _ _ _ e.1 n
  unfold readAt
  rw [h0]
  exact eq.symm.trans (congrArg (s.phi 0 q.1 i) e.2)

private theorem atOrigin {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {f : E → H} (h : AnalyticAt ℂ f 0)
    (e : f 0 = 0) : Tendsto f (𝓝 0) (𝓝 0) := by
  rw [← e]
  exact h.continuousAt.tendsto

private abbrev Compat (s : RelativeContactSeed B ι) (Q : Family B ι) :=
  ∀ᶠ t in 𝓝 (0 : B × MPt), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t)

/-- The parametric formula is needed in each original affine chart near
each central point. Its poles outside that local chart play no role. -/
private theorem movedGood (s : RelativeContactSeed B ι) (Q : Family B ι) (A : Motion)
    (zero : Q 0 = s.sky) (hc : Compat s Q)
    (hol : ∀ a b z i, Vis s a b z i → s.HolAt Q a b 0 z i)
    (idA : ∀ a b z, A 0 a b z = z)
    (ha : ∀ a b z, AnalyticAt ℂ (fun p : G × Z => A p.1 a b p.2) (0,z))
    (co : ∀ a b z c d w, P1P1Same a b z c d w →
      ∀ᶠ g in 𝓝 0, P1P1Same a b (A g a b z) c d (A g c d w))
    (ρ : R → B) (v : R → X) (hρ : AnalyticAt ℂ ρ 0) (eρ : ρ 0 = 0)
    (hv : AnalyticAt ℂ v 0) (ev : v 0 = 0) :
    GoodMap s ρ (fun r => acted Q A (ρ r,v r)) := by
  let f := fun r => (ρ r,(v r).1)
  let k := fun r => (v r).2
  have af : AnalyticAt ℂ f 0 := hρ.prod (analyticAt_fst.comp hv)
  have ak : AnalyticAt ℂ k 0 := analyticAt_snd.comp hv
  have ef : f 0 = 0 := Prod.ext eρ (congrArg Prod.fst ev)
  have ek : k 0 = 0 := congrArg Prod.snd ev
  refine ⟨?_,?_,?_⟩
  · intro a b z
    change AtlasSame (s.O 0) (s.phi 0) (Q (f 0) a b (A (k 0) a b z)) _
    rw [ef,ek,idA,zero]
    exact s.compatible _ _ _ _ _ _ ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  · intro a b z i vi
    let m := fun p : R × Z => (f p.1,A (k p.1) a b p.2)
    have pr : AnalyticAt ℂ (@Prod.fst R Z) ((0 : R),z) := analyticAt_fst
    have u : AnalyticAt ℂ (fun p : R × Z => (k p.1,p.2)) (0,z) :=
      (ak.comp_of_eq pr rfl).prod analyticAt_snd
    have am : AnalyticAt ℂ m (0,z) :=
      (af.comp_of_eq pr rfl).prod
        ((ha a b z).comp_of_eq u (Prod.ext ek rfl))
    have em : m (0,z) = (0,z) := Prod.ext ef
      ((congrArg (fun g => A g a b z) ek).trans (idA a b z))
    have hm : Tendsto m (𝓝 (0,z)) (𝓝 (0,z)) := by
      rw [← em]
      exact am.continuousAt.tendsto
    obtain ⟨w,an⟩ := hol a b z i vi
    exact ⟨hm.eventually w,an.comp_of_eq am em⟩
  · intro a b z c d w he
    filter_upwards [(atOrigin af ef).eventually hc, (atOrigin ak ek).eventually (co _ _ _ _ _ _ he)]
      with r comp eq
    exact comp _ _ _ _ _ _ eq

private theorem composeSame {U : ι → Set Y} {O : ι → ι → Set Y} {φ : ι → ι → Y → Y}
    (s : IsHoloAtlas 5 U O φ) {p q r : ι × Y}
    (h : AtlasSame O φ p q) (j : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have n : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h.2]; exact j.1
  obtain ⟨m,e⟩ := s.2.2.2.2.2.2.1 _ _ _ _ h.1 n
  rw [h.2,j.2] at e
  exact ⟨m,e.symm⟩

private abbrev IsImage (s : RelativeContactSeed B ι) (Q : Family B ι)
    (ρ : R → B) (F : R → Sky ι) (x : R → MPt) (r : R) :=
  (∀ a b z, ∃ c d w, AtlasSame (s.O (ρ r)) (s.phi (ρ r)) (F r a b z) (Q (ρ r,x r) c d w)) ∧
  (∀ a b z, ∃ c d w, AtlasSame (s.O (ρ r)) (s.phi (ρ r)) (Q (ρ r,x r) a b z) (F r c d w))

private theorem compareImages (s : RelativeContactSeed B ι) (Q : Family B ι)
    (grid : Fin 4 → Z)
    (unique : ∀ᶠ t in 𝓝 (0 : (B × MPt) × MPt),
      (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
        (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)
    (ρ : R → B) (F : R → Sky ι) (hρ : AnalyticAt ℂ ρ 0) (eρ : ρ 0 = 0)
    (x y : R → MPt) (hx : AnalyticAt ℂ x 0) (ex : x 0 = 0)
    (hy : ContinuousAt y 0) (ey : y 0 = 0)
    (h : ∀ᶠ r in 𝓝 0, IsImage s Q ρ F x r) (k : ∀ᶠ r in 𝓝 0, IsImage s Q ρ F y r) :
    y =ᶠ[𝓝 0] x := by
  have ty : Tendsto y (𝓝 0) (𝓝 0) := by rw [← ey]; exact hy.tendsto
  have t := ((atOrigin hρ eρ).prodMk_nhds (atOrigin hx ex)).prodMk_nhds ty
  filter_upwards [t.eventually unique,h,k,(atOrigin hρ eρ).eventually (s.op.mem_nhds s.zero)]
    with r u left right hv
  symm
  apply u
  intro j
  obtain ⟨a,b,z,p⟩ := left.2 false false (grid j)
  obtain ⟨c,d,w,q⟩ := right.1 a b z
  exact ⟨c,d,w,composeSame (s.atlas _ hv) p q⟩

/-- The observations of the universal incidence and of the incoming
family use the same central charts and linear forms. First invert the
ten-dimensional map. Then apply analytic determination and forget the
parametrizations only after obtaining both inclusions of images. -/
theorem S_h_3_relative_classifier_v4_v1
    (ten : T_h_3_ten_germ_determination_v4)
    (motion : T_h_3_angular_remarking_v4) : T_h_3_relative_classifier_v4 := by
  intro B ι _ _ _ s Q zero good hc hol grid unique
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  obtain ⟨A,idA,ha,co,det,matchImages⟩ := motion
  obtain ⟨a,b,z,i,L,vis,test⟩ := ten s
  let P : M → B × X → ℂ := fun m p =>
    L m (atlasCoord (s.phi p.1) (acted Q A p (a m) (b m) (z m)) (i m))
  have big : GoodMap s (@Prod.fst B X) (acted Q A) :=
    movedGood s Q A zero hc hol idA ha co (@Prod.fst B X) Prod.snd
      analyticAt_fst rfl analyticAt_snd rfl
  have ap (m : M) : AnalyticAt ℂ (P m) 0 :=
    ((L m).analyticAt _).comp (goodRead big (vis m))
  have inj (v : X) (h : ∀ m, fderiv ℂ (fun x => P m (0,x)) 0 v = 0) : v = 0 := by
    let f := fun x : X => acted Q A (0,x)
    let g := fun _ : X => acted Q A 0
    let β := fun _ : X => (0 : B)
    have hf : GoodMap s β f :=
      movedGood s Q A zero hc hol idA ha co β id analyticAt_const rfl analyticAt_id rfl
    have hg : GoodMap s β g :=
      movedGood s Q A zero hc hol idA ha co β (fun _ => 0)
        analyticAt_const rfl analyticAt_const rfl
    have d := (test β analyticAt_const rfl f g hf hg).1 v (by
      intro m
      change fderiv ℂ (fun x => P m (0,x)) 0 v =
        fderiv ℂ (fun _ : X => P m 0) 0 v
      rw [h m,fderiv_const_apply]
      rfl)
    apply faithful s Q A zero good hol idA ha det v
    intro u w y j hj
    have e := d u w y j hj
    change fderiv ℂ (raw s Q A u w y j) 0 v =
      fderiv ℂ (fun _ : X => raw s Q A u w y j 0) 0 v at e
    rw [fderiv_const_apply] at e
    exact e
  intro R _ _ ρ F hρ eρ hF0 compF holF _
  have hf : GoodMap s ρ F :=
    ⟨hF0,holF,fun u w y c d p e => compF.mono fun _ h => h u w y c d p e⟩
  let Fobs := fun m r => L m (readAt s ρ F (a m) (b m) (z m) (i m) r)
  have af (m : M) : AnalyticAt ℂ (Fobs m) 0 :=
    ((L m).analyticAt _).comp (goodRead hf (vis m))
  have agree (m : M) : Fobs m 0 = P m 0 :=
    congrArg (L m) ((centralRead eρ hf (vis m)).trans (centralRead rfl big (vis m)).symm)
  obtain ⟨u,au,eu,matchMarks⟩ := finiteInverse P ap inj ρ Fobs hρ eρ af agree
  let x := fun r => (u r).1
  let k := fun r => (u r).2
  have ax : AnalyticAt ℂ x 0 := analyticAt_fst.comp au
  have ak : AnalyticAt ℂ k 0 := analyticAt_snd.comp au
  have ex : x 0 = 0 := congrArg Prod.fst eu
  have ek : k 0 = 0 := congrArg Prod.snd eu
  let H := fun r => acted Q A (ρ r,u r)
  have ah : GoodMap s ρ H := movedGood s Q A zero hc hol idA ha co ρ u hρ eρ au eu
  have localEq := (test ρ hρ eρ F H hf ah).2
    (fun m => matchMarks.mono fun _ h => (h m).symm)
  have matched : ∀ᶠ r in 𝓝 0, IsImage s Q ρ F x r := by
    refine matchImages k (s.U ∘ ρ) (s.O ∘ ρ) (s.phi ∘ ρ) F (fun r => Q (ρ r,x r))
      (atOrigin ak ek) ?_ localEq
    have jt := (atOrigin hρ eρ).prodMk_nhds (atOrigin ax ex)
    filter_upwards [(atOrigin hρ eρ).eventually (s.op.mem_nhds s.zero),compF,jt.eventually hc]
      with r hr h₁ h₂
    exact ⟨s.atlas _ hr,h₁,h₂⟩
  exact ⟨x,ax,ex,matched,fun y hy ey h =>
    compareImages s Q grid unique ρ F hρ eρ x y ax ex hy ey matched h⟩

end ProjectiveTwistorEinsteinGerms.Cards
