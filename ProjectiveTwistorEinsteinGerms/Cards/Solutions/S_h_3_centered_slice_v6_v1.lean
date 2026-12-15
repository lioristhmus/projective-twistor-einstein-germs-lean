module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_centered_slice_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_ten_germ_determination_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_sup_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_sup_complete_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Add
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

open Filter Topology TopologicalSpace H3SkySup Set Metric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev Z := ℂ × ℂ
private abbrev Y := Fin 5 → ℂ
private abbrev M := Fin 4 ⊕ Fin 6
private abbrev Sky (ι : Type) := Bool → Bool → Z → ι × Y
private abbrev X := M → ℂ
private abbrev Family (B ι : Type) := B × X → Sky ι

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
  let L := (D.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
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

private structure Fibre (ι : Type) where
  U : ι → Set Y
  O : ι → ι → Set Y
  phi : ι → ι → Y → Y
  alpha : ι → Y → Y →L[ℂ] ℂ
  c : ι → ι → Y → ℂ
  atlas : IsHoloAtlas 5 U O phi
  contact : IsHoloContact U O phi alpha c

private theorem same (s : Fibre ι) {p q : ι × Y} {i : ι}
    (h : AtlasSame s.O s.phi p q) (k : AtlasInChart s.O q i) :
    AtlasInChart s.O p i ∧ atlasCoord s.phi p i = atlasCoord s.phi q i := by
  have n : s.phi p.1 q.1 p.2 ∈ s.O q.1 i := by rw [h.2]; exact k
  obtain ⟨m,e⟩ := s.atlas.2.2.2.2.2.2.1 _ _ _ _ h.1 n
  exact ⟨m, e.symm.trans (congrArg (s.phi q.1 i) h.2)⟩

private theorem frame (s : Fibre ι) {p : ι × Y} {i j : ι}
    (a : AtlasInChart s.O p i) (b : AtlasInChart s.O p j) :
    atlasCoord s.phi p i ∈ s.O i j ∧ s.phi i j (atlasCoord s.phi p i) = atlasCoord s.phi p j :=
  same s (p := (i, atlasCoord s.phi p i)) (q := p)
    ⟨s.atlas.2.2.2.2.1 _ _ a,s.atlas.2.2.2.2.2.1 _ _ _ a⟩ b

private def fibre (s : RelativeContactSeed B ι) (b : B) (hb : b ∈ s.V) : Fibre ι :=
  ⟨s.U b,s.O b,s.phi b,s.alpha b,s.c b,s.atlas b hb,s.contact b hb⟩


private def FullHol (s : RelativeContactSeed B ι) (Q : Family B ι)
    (a b : Bool) (t : B × X) (z : Z) (i : ι) : Prop :=
  (∀ᶠ p in 𝓝 (t,z), AtlasInChart (s.O p.1.1) (Q p.1 a b p.2) i) ∧
  AnalyticAt ℂ (fun p : (B × X) × Z =>
    atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i) (t,z)

private theorem allCharts (s : RelativeContactSeed B ι) (Q : Family B ι)
    {t : B × X} (ht : t.1 ∈ s.V) {a b : Bool} {z : Z} {i j : ι}
    (hi : FullHol s Q a b t z i) (hj : AtlasInChart (s.O t.1) (Q t a b z) j) :
    FullHol s Q a b t z j := by
  let f := fun p : (B × X) × Z => (p.1.1,atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i)
  have an : AnalyticAt ℂ f (t,z) := (analyticAt_fst.comp analyticAt_fst).prod hi.2
  have mem : (f (t,z)).1 ∈ s.V ∧ (f (t,z)).2 ∈ s.O (f (t,z)).1 i j :=
    ⟨ht,(frame (fibre s t.1 ht) hi.1.self_of_nhds hj).1⟩
  have localChange : ∀ᶠ p in 𝓝 (t,z), AtlasInChart (s.O p.1.1) (Q p.1 a b p.2) j ∧
      s.changeChart i j (f p) = atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) j := by
    filter_upwards [hi.1,an.continuousAt.eventually ((s.overlap i j).mem_nhds mem)] with u hu hx
    exact (s.atlas u.1.1 hx.1).2.2.2.2.2.2.1 _ _ _ _ hu hx.2
  exact ⟨localChange.mono fun _ h => h.1,
    ((s.transition i j (f (t,z)) mem).comp (f := f) an).congr (localChange.mono fun _ h => h.2)⟩

private theorem glue [FiniteDimensional ℂ B] (osgood : T_holo_osgood) {I : Type}
    (seed : RelativeContactSeed B ι) (W : I → Opens SkySpinPoint)
    (A : I → ι) (q : B × X → I → SkySpinPoint → Fin 5 → ℂ)
    (cover : ∀ x, ∃ i, x ∈ W i)
    (center : ∀ i a b z, skySpinChart a b z ∈ W i →
      AtlasInChart (seed.O 0) (seed.sky a b z) (A i) ∧
      q 0 i (skySpinChart a b z) = atlasCoord (seed.phi 0) (seed.sky a b z) (A i))
    (good : ∀ᶠ t in 𝓝 (0 : B × X),
      (∀ i a b z, skySpinChart a b z ∈ W i →
        DifferentiableAt ℂ (fun p : (B × X) × Z => q p.1 i (skySpinChart a b p.2)) (t,z)) ∧
      ∀ i j x, x ∈ W i → x ∈ W j →
        q t i x ∈ seed.O t.1 (A i) (A j) ∧ seed.phi t.1 (A i) (A j) (q t i x) = q t j x) :
    ∃ Q : Family B ι, Q 0 = seed.sky ∧
      (∀ᶠ t in 𝓝 (0 : B × X), ∀ a b z i,
        AtlasInChart (seed.O t.1) (Q t a b z) i → FullHol seed Q a b t z i) ∧
      (∀ᶠ t in 𝓝 (0 : B × X), IsSkyChartCompatible (seed.O t.1) (seed.phi t.1) (Q t)) ∧
      ∀ᶠ t in 𝓝 (0 : B × X), ∀ i a b z, skySpinChart a b z ∈ W i →
        AtlasInChart (seed.O t.1) (Q t a b z) (A i) ∧
        atlasCoord (seed.phi t.1) (Q t a b z) (A i) = q t i (skySpinChart a b z) := by
  classical
  choose pick inside using cover
  let Q (t : B × X) (a b : Bool) (z : Z) :=
    if t = 0 then seed.sky a b z
    else (A (pick (skySpinChart a b z)),q t (pick (skySpinChart a b z)) (skySpinChart a b z))
  have zero : Q 0 = seed.sky := by funext a b z; simp [Q]
  have read : ∀ᶠ t in 𝓝 (0 : B × X), ∀ i a b z, skySpinChart a b z ∈ W i →
      AtlasInChart (seed.O t.1) (Q t a b z) (A i) ∧
      atlasCoord (seed.phi t.1) (Q t a b z) (A i) = q t i (skySpinChart a b z) := by
    filter_upwards [good] with t ht
    intro i a b z hz
    by_cases h : t = 0
    · rw [h,zero]
      exact ⟨(center i a b z hz).1, (center i a b z hz).2.symm⟩
    · simp only [Q, ite_eq_right h]
      exact ht.2 _ i _ (inside _) hz
  refine ⟨Q,zero,?_,?_,read⟩
  · have base : ∀ᶠ t in 𝓝 (0 : B × X), t.1 ∈ seed.V :=
      (continuous_fst.tendsto (0 : B × X)) (seed.op.mem_nhds seed.zero)
    filter_upwards [base,read.eventually_nhds,good.eventually_nhds] with t ht rd gd
    intro a b z j hv
    let k := pick (skySpinChart a b z)
    have inside' : ∀ᶠ w in 𝓝 z, skySpinChart a b w ∈ W k :=
      (W k).isOpen a b |>.mem_nhds (inside _)
    let r := fun p : (B × X) × Z => q p.1 k (skySpinChart a b p.2)
    have germ : ∀ᶠ p in 𝓝 (t,z), AtlasInChart (seed.O p.1.1) (Q p.1 a b p.2) (A k) ∧
        atlasCoord (seed.phi p.1.1) (Q p.1 a b p.2) (A k) = r p ∧ DifferentiableAt ℂ r p := by
      filter_upwards [continuousAt_fst.tendsto.eventually rd,continuousAt_fst.tendsto.eventually gd,
        continuousAt_snd.tendsto.eventually inside'] with p h h' hp
      exact ⟨(h k a b _ hp).1,(h k a b _ hp).2,h'.1 k a b _ hp⟩
    obtain ⟨D,hD,op,hz⟩ := _root_.eventually_nhds_iff.mp (germ.mono fun _ h => h.2.2)
    have an : AnalyticAt ℂ r (t,z) := analyticAt_pi_iff.mpr fun l =>
      osgood _ D _ op (fun u hu => (((ContinuousLinearMap.proj l : Y →L[ℂ] ℂ).differentiableAt).comp u
        (hD u hu)).differentiableWithinAt) _ hz
    exact allCharts seed Q ht (i := A k)
      ⟨germ.mono fun _ h => h.1, an.congr (germ.mono fun _ h => h.2.1.symm)⟩ hv
  · filter_upwards [good] with t ht
    by_cases h : t = 0
    · rw [h,zero]; exact seed.compatible
    intro a b z a' b' z' he
    have eq : skySpinChart a b z = skySpinChart a' b' z' :=
      Quotient.sound (s := skySpinSetoid) he
    simp only [Q, ite_eq_right h, eq]
    exact ht.2 _ _ _ (inside _) (inside _)


omit [NormedSpace ℂ B] in
private theorem tube {E : Type} [TopologicalSpace E] {K : Set E} (c : IsCompact K)
    {C : B → E → Prop} (near : ∀ z ∈ K, ∀ᶠ u in 𝓝 ((0 : B),z), C u.1 u.2) :
    ∀ᶠ t in 𝓝 (0 : B), ∀ z ∈ K, C t z := by
  let A := {p : B × E | C p.1 p.2}
  have hyp : ({0} : Set B) ×ˢ K ⊆ interior A := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    obtain rfl : p = 0 := mem_singleton_iff.mp hp
    exact mem_interior_iff_mem_nhds.mpr (near z hz)
  obtain ⟨R,D,op,_,cover,covered,inside⟩ :=
    generalized_tube_lemma isCompact_singleton c isOpen_interior hyp
  filter_upwards [op.mem_nhds (cover (Set.mem_singleton 0))] with p hp
  intro z hz
  exact interior_subset (s := A) (inside (show (p,z) ∈ R ×ˢ D from ⟨hp,covered hz⟩))

private def K : Set Z := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1

private theorem bounded (a b : Bool) (z : Z) :
    ∃ c d w, w ∈ K ∧ P1P1Same a b z c d w := by
  have chooseBounded (i : Bool) (u : ℂ) : ∃ j v, P1Same i u j v ∧ ‖v‖ ≤ 1 := by
    by_cases h : ‖u‖ ≤ 1
    · exact ⟨i,u,Or.inl ⟨rfl,rfl⟩,h⟩
    · refine ⟨!i,u⁻¹,Or.inr ⟨by cases i <;> decide,fun hz => h (by simp [hz]),rfl⟩,?_⟩
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.mp h).le
  obtain ⟨c,v,hv,mv⟩ := chooseBounded a z.1
  obtain ⟨d,w,hw,mw⟩ := chooseBounded b z.2
  refine ⟨c,d,(v,w),⟨?_,?_⟩,hv,hw⟩
  · simpa only [mem_closedBall,dist_zero_right] using mv
  · simpa only [mem_closedBall,dist_zero_right] using mw

private theorem chain (s : Fibre ι) {p q r : ι × Y}
    (h : AtlasSame s.O s.phi p q) (k : AtlasSame s.O s.phi q r) :
    AtlasSame s.O s.phi p r :=
  ⟨(same s h k.1).1,(same s h k.1).2.trans k.2⟩
private def markIn (e : Fin 4 ≃ FixedTangent.Index) : MPt →L[ℂ] X :=
  ContinuousLinearMap.pi (Sum.elim
    (fun j => (ContinuousLinearMap.proj (e j) : MPt →L[ℂ] ℂ)) (fun _ => 0))

private theorem markIn_eq (e : Fin 4 ≃ FixedTangent.Index) (t : MPt) :
    markIn e t = Sum.elim (fun j => t (e j)) (fun _ => 0) := by
  funext j
  cases j <;> rfl

private theorem centralInjective (s : RelativeContactSeed B ι) (Q : B × MPt → Sky ι)
    {I : Type} (U : I → Opens SkySpinPoint) (A : I → ι) (q : B × MPt → I → SkySpinPoint → Y)
    (grid : Fin 4 → Z) (C : Fin 4 → ι) (e : Fin 4 ≃ FixedTangent.Index)
    (cover : ∀ x, ∃ i, x ∈ U i)
    (center : ∀ i a b z, skySpinChart a b z ∈ U i →
      AtlasInChart (s.O 0) (s.sky a b z) (A i) ∧
      q 0 i (skySpinChart a b z) = atlasCoord (s.phi 0) (s.sky a b z) (A i))
    (vis : ∀ j, AtlasInChart (s.O 0) (s.sky false false (grid j)) (C j))
    (diff : ∀ v : MPt, ∃ w,
      IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) (s.O 0) (s.phi 0) s.sky w ∧
      (∀ i a b z, skySpinChart a b z ∈ U i →
        fderiv ℂ (fun t => q (0,t) i (skySpinChart a b z)) 0 v = w a b z (A i)) ∧
      ∀ j, s.alpha 0 (C j) (atlasCoord (s.phi 0) (s.sky false false (grid j)) (C j))
        (w false false (grid j) (C j)) = v (e j))
    (read : ∀ᶠ t in 𝓝 (0 : MPt), ∀ i a b z, skySpinChart a b z ∈ U i →
      atlasCoord (s.phi 0) (Q (0,t) a b z) (A i) = q (0,t) i (skySpinChart a b z)) :
    ∀ v : MPt, (∀ j i, AtlasInChart (s.O 0) (s.sky false false (grid j)) i →
      skyKod (s.phi 0) (s.alpha 0) (fun u => Q (0,u)) 0 v false false (grid j) i = 0) → v = 0 := by
  intro v vanish
  obtain ⟨w,ambient,eq,values⟩ := diff v
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  obtain ⟨i,mem⟩ := cover (skySpinChart false false (grid j))
  have hi := (center i false false (grid j) mem).1
  have zeroAt := vanish j (A i) hi
  have sameRead : (fun t => atlasCoord (s.phi 0) (Q (0,t) false false (grid j)) (A i))
      =ᶠ[𝓝 (0 : MPt)] fun t => q (0,t) i (skySpinChart false false (grid j)) :=
    read.mono fun _ h => h i false false (grid j) mem
  change s.alpha 0 (A i) (atlasCoord (s.phi 0) (Q (0,0) false false (grid j)) (A i))
    (fderiv ℂ (fun t => atlasCoord (s.phi 0) (Q (0,t) false false (grid j)) (A i)) 0 v) = 0 at zeroAt
  have h0 : atlasCoord (s.phi 0) (Q (0,0) false false (grid j)) (A i) =
      q 0 i (skySpinChart false false (grid j)) := sameRead.self_of_nhds
  rw [sameRead.fderiv_eq,h0,(center i false false (grid j) mem).2,
    eq i false false (grid j) mem] at zeroAt
  have d := ambient.2.2 false false (grid j) false false (grid j) (A i) (C j)
    trivial ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩ hi (vis j)
  have f := frame (fibre s 0 s.zero) hi (vis j)
  have h := (s.contact 0 s.zero).2.2.2.2 (A i) (C j)
    (atlasCoord (s.phi 0) (s.sky false false (grid j)) (A i)) f.1 (w false false (grid j) (A i))
  have eF : s.phi 0 (A i) (C j) (atlasCoord (s.phi 0) (s.sky false false (grid j)) (A i)) =
      atlasCoord (s.phi 0) (s.sky false false (grid j)) (C j) := f.2
  rw [d,eF,zeroAt,mul_zero,values j] at h
  exact h

private theorem reverseSame (s : Fibre ι) {p q : ι × Y}
    (h : AtlasSame s.O s.phi p q) : AtlasSame s.O s.phi q p := by
  unfold AtlasSame
  constructor
  · rw [← h.2]
    exact s.atlas.2.2.2.2.1 _ _ h.1
  · rw [← h.2]
    exact s.atlas.2.2.2.2.2.1 _ _ _ h.1

/-- Recover equality on the whole ordered quadric, not only equality
of the two images or pointwise agreement on parameter-dependent domains. -/
private theorem whole (s : RelativeContactSeed B ι) (F G : B → Sky ι)
    (fc : ∀ᶠ t in 𝓝 0, IsSkyChartCompatible (s.O t) (s.phi t) (F t))
    (gc : ∀ᶠ t in 𝓝 0, IsSkyChartCompatible (s.O t) (s.phi t) (G t))
    (eq : ∀ a b z, ∀ᶠ p in 𝓝 ((0 : B),z),
      AtlasSame (s.O p.1) (s.phi p.1) (F p.1 a b p.2) (G p.1 a b p.2)) :
    ∀ᶠ t in 𝓝 0, ∀ a b z, AtlasSame (s.O t) (s.phi t) (F t a b z) (G t a b z) := by
  have h : ∀ᶠ t in 𝓝 0, ∀ a b, ∀ z ∈ K,
      AtlasSame (s.O t) (s.phi t) (F t a b z) (G t a b z) := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ?_
    have compact : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    exact tube (B := B) compact (C := fun t z =>
      AtlasSame (s.O t) (s.phi t) (F t a b z) (G t a b z)) (fun z _ => eq a b z)
  filter_upwards [s.op.mem_nhds s.zero,fc,gc,h] with t ht hf hg he
  intro a b z
  obtain ⟨c,d,w,hw,hw'⟩ := bounded a b z
  let f := fibre s t ht
  exact chain f (hf a b z c d w hw') (chain f (he c d w hw)
    (reverseSame f (hg a b z c d w hw')))

private theorem pull (s : RelativeContactSeed B ι) (Q : Family B ι)
    (zero : Q 0 = s.sky)
    (hol : ∀ a b z i, Vis s a b z i → FullHol s Q a b 0 z i)
    (comp : ∀ᶠ t in 𝓝 (0 : B × X), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    (ρ : R → B) (u : R → X) (ar : AnalyticAt ℂ ρ 0) (er : ρ 0 = 0)
    (au : AnalyticAt ℂ u 0) (eu : u 0 = 0) :
    GoodMap s ρ (fun r => Q (ρ r,u r)) := by
  refine ⟨?_,?_,?_⟩
  · intro a b z
    change AtlasSame (s.O 0) (s.phi 0) (Q (ρ 0,u 0) a b z) (s.sky a b z)
    rw [er,eu,show ((0 : B),(0 : X)) = 0 from rfl,zero]
    exact s.compatible a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  · intro a b z i hv
    let k := fun p : R × Z => ((ρ p.1,u p.1),p.2)
    have hk : AnalyticAt ℂ k (0,z) :=
      ((ar.prod au).comp (x := ((0 : R),z)) (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
    have ek : k (0,z) = (0,z) := Prod.ext (Prod.ext er eu) rfl
    have tk : Tendsto k (𝓝 (0,z)) (𝓝 (0,z)) := by
      rw [← ek]
      exact hk.continuousAt.tendsto
    exact ⟨tk.eventually (hol a b z i hv).1,(hol a b z i hv).2.comp_of_eq hk ek⟩
  · intro a b z c d w eq
    exact (((atOrigin ar er).prodMk_nhds (atOrigin au eu)).eventually comp).mono
      fun _ h => h a b z c d w eq

/-- Determine the ten moving coordinates from the original angular map.
The chart's own continuous linear mark need not be the ten observations
used in the germ determination theorem. -/
private theorem locate [FiniteDimensional ℂ B] (ten : T_h_3_ten_germ_determination_v4)
    (s : RelativeContactSeed B ι) (Q : Family B ι)
    (zero : Q 0 = s.sky)
    (hol : ∀ a b z i, Vis s a b z i → FullHol s Q a b 0 z i)
    (comp : ∀ᶠ t in 𝓝 (0 : B × X), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    (faithful : ∀ v : X, (∀ a b z i, Vis s a b z i →
      fderiv ℂ (fun u => atlasCoord (s.phi 0) (Q (0,u) a b z) i) 0 v = 0) → v = 0)
    (F : B → Sky ι) (hf : GoodMap s id F)
    (fc : ∀ᶠ t in 𝓝 0, IsSkyChartCompatible (s.O t) (s.phi t) (F t)) :
    ∃ u : B → X, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ a b z,
        AtlasSame (s.O t) (s.phi t) (F t a b z) (Q (t,u t) a b z) := by
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  obtain ⟨a,b,z,i,L,vis,test⟩ := ten s
  let P : M → B × X → ℂ := fun m p =>
    L m (atlasCoord (s.phi p.1) (Q p (a m) (b m) (z m)) (i m))
  have big : GoodMap s (@Prod.fst B X) Q :=
    pull s Q zero hol comp Prod.fst Prod.snd analyticAt_fst rfl analyticAt_snd rfl
  have ap (m : M) : AnalyticAt ℂ (P m) 0 :=
    ((L m).analyticAt _).comp (goodRead big (vis m))
  have inj (v : X) (h : ∀ m, fderiv ℂ (fun x => P m (0,x)) 0 v = 0) : v = 0 := by
    let f := fun x : X => Q (0,x)
    let g := fun _ : X => Q 0
    let β := fun _ : X => (0 : B)
    have hf' : GoodMap s β f :=
      pull s Q zero hol comp β id analyticAt_const rfl analyticAt_id rfl
    have hg : GoodMap s β g :=
      pull s Q zero hol comp β (fun _ => 0) analyticAt_const rfl analyticAt_const rfl
    have d := (test β analyticAt_const rfl f g hf' hg).1 v (by
      intro m
      change fderiv ℂ (fun x => P m (0,x)) 0 v =
        fderiv ℂ (fun _ : X => P m 0) 0 v
      rw [h m,fderiv_const_apply]
      rfl)
    apply faithful v
    intro k l y j hj
    have e := d k l y j hj
    change fderiv ℂ (fun u => atlasCoord (s.phi 0) (Q (0,u) k l y) j) 0 v =
      fderiv ℂ (fun _ : X => atlasCoord (s.phi 0) (Q 0 k l y) j) 0 v at e
    rw [fderiv_const_apply] at e
    exact e
  let Fobs := fun m r => L m (readAt s id F (a m) (b m) (z m) (i m) r)
  have af (m : M) : AnalyticAt ℂ (Fobs m) 0 :=
    ((L m).analyticAt _).comp (goodRead hf (vis m))
  have agree (m : M) : Fobs m 0 = P m 0 :=
    congrArg (L m) ((centralRead rfl hf (vis m)).trans (centralRead rfl big (vis m)).symm)
  obtain ⟨u,au,eu,matchMarks⟩ := finiteInverse P ap inj id Fobs analyticAt_id rfl af agree
  let H := fun r => Q (r,u r)
  have ah : GoodMap s id H := pull s Q zero hol comp id u analyticAt_id rfl au eu
  have localEq := (test id analyticAt_id rfl F H hf ah).2
    (fun m => matchMarks.mono fun _ h => (h m).symm)
  have t : Tendsto (fun b => (b,u b)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (atOrigin au eu)
  exact ⟨u,au,eu,whole s F H fc (t.eventually comp) localEq⟩

/-- All ten coordinates are free on the first chart. Vanishing of the
velocity in the original charts kills its derivative as a sup cochain
by evaluation, hence kills the velocity of the linear mark. -/
private theorem chartFaithful {I : Type} (s : RelativeContactSeed B ι)
    (U : I → Opens SkySpinPoint) (A : I → ι) (c : I → SkySpinPoint → Y)
    (p : B × X → H3SkySup U 5) (mark : H3SkySup U 5 →L[ℂ] X) (Q : Family B ι)
    (center : ∀ i a b z, skySpinChart a b z ∈ U i → Vis s a b z (A i))
    (hp : AnalyticAt ℂ p 0) (hm : ∀ᶠ t in 𝓝 (0 : B × X), mark (p t) = t.2)
    (rd : ∀ᶠ t in 𝓝 (0 : B × X), ∀ i a b z, skySpinChart a b z ∈ U i →
      atlasCoord (s.phi t.1) (Q t a b z) (A i) =
        c i (skySpinChart a b z) + ev U 5 i (skySpinChart a b z) (p t)) :
    ∀ v : X, (∀ a b z i, Vis s a b z i →
      fderiv ℂ (fun u => atlasCoord (s.phi 0) (Q (0,u) a b z) i) 0 v = 0) → v = 0 := by
  intro v vanish
  let g := fun u : X => p (0,u)
  have dg : DifferentiableAt ℂ g 0 :=
    hp.differentiableAt.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : B) (0 : X)).differentiableAt
  have t : Tendsto (fun u : X => ((0 : B),u)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have killed : fderiv ℂ g 0 v = 0 := by
    apply H3SkySup.ext
    intro i x hx
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
    change skySpinChart a b z ∈ U i at hx
    let w := skySpinChart a b z
    have eq : (fun u : X => atlasCoord (s.phi 0) (Q (0,u) a b z) (A i)) =ᶠ[𝓝 0]
        fun u => c i w + ev U 5 i w (g u) :=
      (t.eventually rd).mono fun _ h => h i a b z hx
    have d := vanish a b z (A i) (center i a b z hx)
    have der := (((ev U 5 i w).hasFDerivAt.comp (f := g) (0 : X) dg.hasFDerivAt).const_add (c i w))
      |>.congr_of_eventuallyEq eq
    rw [der.fderiv] at d
    rw [map_zero]
    exact d
  have h : (fun x : X => x) =ᶠ[𝓝 0] mark ∘ g := (t.eventually hm).mono fun _ e => e.symm
  have d := ((mark.hasFDerivAt.comp (f := g) (0 : X) dg.hasFDerivAt).congr_of_eventuallyEq h).unique
    (hasFDerivAt_id (𝕜 := ℂ) (0 : X))
  have e : mark (fderiv ℂ g 0 v) = v := DFunLike.congr_fun d v
  rw [killed,map_zero] at e
  exact e.symm

/-- Replace a chart representative by the exact prescribed one on the
zero section. This uses agreement in every chart on one common base germ. -/
private theorem restrictSlice [FiniteDimensional ℂ B] (s : RelativeContactSeed B ι) (Q : Family B ι)
    (F : B → Sky ι) (u : B → X) (e : Fin 4 ≃ FixedTangent.Index)
    (au : AnalyticAt ℂ u 0) (eu : u 0 = 0)
    (rd : ∀ᶠ t in 𝓝 (0 : B × X), ∀ a b z i,
      AtlasInChart (s.O t.1) (Q t a b z) i → FullHol s Q a b t z i)
    (hc : ∀ᶠ t in 𝓝 (0 : B × X), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    (fc : ∀ᶠ t in 𝓝 0, IsSkyChartCompatible (s.O t) (s.phi t) (F t))
    (agree : ∀ᶠ t in 𝓝 0, ∀ a b z,
      AtlasSame (s.O t) (s.phi t) (F t a b z) (Q (t,u t) a b z)) :
    ∃ W : B × MPt → Sky ι, (∀ b, W (b,0) = F b) ∧
      (∀ᶠ t in 𝓝 (0 : B × MPt), ∀ a b z i,
        AtlasInChart (s.O t.1) (W t a b z) i → s.HolAt W a b t z i) ∧
      (∀ᶠ t in 𝓝 (0 : B × MPt), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (W t)) ∧
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z,
        AtlasSame (s.O 0) (s.phi 0) (W (0,x) a b z) (Q (0,markIn e x) a b z) := by
  classical
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  let k := fun t : B × MPt => (t.1,u t.1 + markIn e t.2)
  let W := fun t : B × MPt => if t.2 = 0 then F t.1 else Q (k t)
  have ak : AnalyticAt ℂ k 0 := analyticAt_fst.prod
    ((au.comp (x := (0 : B × MPt)) (f := Prod.fst) analyticAt_fst).add (((markIn e).analyticAt _).comp analyticAt_snd))
  have ek : k 0 = 0 := Prod.ext rfl (by change u 0 + markIn e 0 = 0; rw [eu,map_zero,zero_add])
  have tk := atOrigin ak ek
  have tf := (continuous_fst.tendsto (0 : B × MPt))
  have sameMap : ∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V ∧
      ∀ a b z, AtlasSame (s.O t.1) (s.phi t.1) (W t a b z) (Q (k t) a b z) := by
    filter_upwards [tf.eventually (s.op.mem_nhds s.zero),tf.eventually agree,tk.eventually hc]
      with t ht h c
    refine ⟨ht,?_⟩
    intro a b z
    by_cases h₀ : t.2 = 0
    · simpa only [W,ite_eq_left h₀,k,h₀,map_zero,add_zero] using h a b z
    rw [show W t = Q (k t) from ite_eq_right h₀]
    exact c a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨W,fun b => by simp [W],?_,?_,?_⟩
  · filter_upwards [sameMap,sameMap.eventually_nhds,tk.eventually rd,ak.eventually_analyticAt]
      with t ht near hrd ha
    intro a b z i vi
    have h := hrd a b z i (same (fibre s t.1 ht.1)
      (reverseSame (fibre s t.1 ht.1) (ht.2 a b z)) vi).1
    let K' := fun p : (B × MPt) × Z => (k p.1,p.2)
    have aK : AnalyticAt ℂ K' (t,z) := (ha.comp (x := (t,z)) (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
    have g : ∀ᶠ p in 𝓝 (t,z), AtlasInChart (s.O p.1.1) (W p.1 a b p.2) i ∧
        atlasCoord (s.phi p.1.1) (W p.1 a b p.2) i =
          atlasCoord (s.phi p.1.1) (Q (k p.1) a b p.2) i := by
      filter_upwards [continuousAt_fst.tendsto.eventually near,
        aK.continuousAt.tendsto.eventually h.1] with p hp vp
      exact same (fibre s _ hp.1) (hp.2 a b p.2) vp
    exact ⟨g.mono fun _ e => e.1,(h.2.comp (x := (t,z)) (f := K') aK).congr (g.mono fun _ e => e.2.symm)⟩
  · filter_upwards [tf.eventually fc,tk.eventually hc] with t h c
    by_cases e' : t.2 = 0
    · rw [show W t = F t.1 from ite_eq_left e']
      exact h
    rw [show W t = Q (k t) from ite_eq_right e']
    exact c
  · have t : Tendsto (fun x : MPt => ((0 : B),x)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [t.eventually sameMap] with x h
    simpa only [k,eu,zero_add] using h.2

/-- Use the implicit chart before taking its four-dimensional slice.
Translate all ten marks by the unique local coordinates of the given
parametrized family and only then vary the first four observations. -/
theorem S_h_3_centered_slice_v6_v1 (family : T_h_3_relative_sup_family_v4)
    (complete : T_h_3_sky_sup_complete_v5) (osgood : T_holo_osgood)
    (ten : T_h_3_ten_germ_determination_v4) : T_h_3_centered_slice_v6 := by
  intro B ι _ _ _ s S e₀ atlas hol
  let F := fun b => (S b).sky
  have fc : ∀ᶠ t in 𝓝 0, IsSkyChartCompatible (s.O t) (s.phi t) (F t) := by
    filter_upwards [atlas] with t h
    rw [← h.1,← h.2]
    exact (S t).compatible
  have hf : GoodMap s id F := by
    refine ⟨?_,hol,fun a b z c d w h => fc.mono fun _ k => k a b z c d w h⟩
    intro a b z
    have e : F 0 = s.sky := congrArg RawCentralContactSeed.sky e₀
    rw [e]
    exact s.compatible a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  let grid : Fin 4 → Z := ![(0,0),(1,0),(0,1),(1,1)]
  obtain ⟨I,hI,U,A,q,C,e,cover,center,near,vis,diff,_,p,mark,ap,ep,values,forward,_,_⟩ :=
    family B ι s
  let : CompleteSpace (H3SkySup U 5) := (complete I U 5).1
  let y := fun (t : B × X) i x => q 0 i x + ev U 5 i x (p t)
  have y0 : y 0 = q 0 := by
    funext i x
    simp only [y,ep,map_zero,add_zero]
  have smooth (i : I) (a b : Bool) (z : Z) (hz : skySpinChart a b z ∈ U i) :
      DifferentiableAt ℂ (fun w => q 0 i (skySpinChart a b w)) z :=
    (near.self_of_nhds.1 i a b z hz).comp
      (f := fun w : Z => ((0 : B × MPt),w)) z ((differentiableAt_const _).prodMk differentiableAt_id)
  have joint : ∀ᶠ t in 𝓝 (0 : B × X),
      (∀ i a b z, skySpinChart a b z ∈ U i →
        DifferentiableAt ℂ (fun u : (B × X) × Z => y u.1 i (skySpinChart a b u.2)) (t,z)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j →
        y t i x ∈ s.O t.1 (A i) (A j) ∧ s.phi t.1 (A i) (A j) (y t i x) = y t j x := by
    filter_upwards [ap.eventually_analyticAt,forward] with t ht h
    refine ⟨?_,h.1⟩
    intro i a b z hz
    have h₁ := (smooth i a b z hz).comp (f := (Prod.snd : (B × X) × Z → Z))
      (t,z) differentiableAt_snd
    have h₂ : DifferentiableAt ℂ (fun u : (B × X) × Z => (p u.1,u.2)) (t,z) :=
      (ht.differentiableAt.comp (f := (Prod.fst : (B × X) × Z → B × X)) (t,z)
        differentiableAt_fst).prodMk differentiableAt_snd
    have dd := ((complete I U 5).2 i a b (p t) z hz).comp
      (f := fun u : (B × X) × Z => (p u.1,u.2)) (t,z) h₂
    exact h₁.add dd
  obtain ⟨Q,zero,read,comp,raw⟩ := glue osgood s U A y cover (by rw [y0]; exact center) joint
  have faith := chartFaithful s U A (q 0) p mark Q (fun i a b z h => (center i a b z h).1)
    ap (forward.mono fun _ h => h.2)
    (raw.mono fun _ h i a b z hz => (h i a b z hz).2)
  obtain ⟨u,au,eu,agree⟩ := locate ten s Q zero
    (fun a b z i h => read.self_of_nhds a b z i (by rw [zero]; exact h))
    comp faith F hf fc
  obtain ⟨W,centered,hw,cw,along⟩ := restrictSlice s Q F u e au eu read comp fc agree
  refine ⟨W,centered,hw,cw,centralInjective s W U A q grid C e cover center vis diff ?_⟩
  have tm : Tendsto (markIn e) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (markIn e).continuous.tendsto 0
  have t : Tendsto (fun x : MPt => ((0 : B),markIn e x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tm
  filter_upwards [along,t.eventually raw] with x h r
  intro i a b z hz
  have l := r i a b z hz
  refine ((same (fibre s 0 s.zero) (h a b z) l.1).2.trans l.2).trans ?_
  change q 0 i (skySpinChart a b z) + ev U 5 i (skySpinChart a b z) (p (0,markIn e x)) = _
  rw [markIn_eq]
  exact (values (0,x) i (skySpinChart a b z)).symm

end ProjectiveTwistorEinsteinGerms.Cards
