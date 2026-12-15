module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_embedded_persistence_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology Set Metric

variable {ι : Type}

private theorem h3LocalSame_symm {a b : Bool} {t u : ℂ} (h : P1Same a t b u) : P1Same b u a t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ne,nz,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨ne.symm,inv_ne_zero nz,(inv_inv _).symm⟩

private theorem h3LocalSame_trans {a b c : Bool} {t u v : ℂ}
    (h : P1Same a t b u) (k : P1Same b u c v) : P1Same a t c v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,_,rfl⟩
  · exact k
  · rcases k with ⟨rfl,rfl⟩ | ⟨bc,_,rfl⟩
    · exact Or.inr ⟨ab,by assumption,rfl⟩
    · exact Or.inl ⟨by cases a <;> cases b <;> cases c <;> simp_all,(inv_inv _).symm⟩

private def h3LocalChange (a b a' b' : Bool) (z : ℂ × ℂ) : ℂ × ℂ :=
  (if a = a' then z.1 else z.1⁻¹, if b = b' then z.2 else z.2⁻¹)

private abbrev Z := ℂ × ℂ
private abbrev Y := Fin 5 → ℂ
private abbrev P := MPt × Z
private abbrev Family (ι : Type) := MPt → Bool → Bool → Z → ι × Y
private abbrev image (Q : Family ι) (a b : Bool) (p : P) := Q p.1 a b p.2
private abbrev coord (s : RawCentralContactSeed ι) (Q : Family ι) (a b : Bool) (j : ι) :=
  fun p : P => atlasCoord s.phi (image Q a b p) j

private theorem localInverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {f : E → F} {p : E} (ha : AnalyticAt ℂ f p)
    (hi : Function.Injective (fderiv ℂ f p)) : ∃ U ∈ 𝓝 p, InjOn f U := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨r,hr⟩ := (fderiv ℂ f p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let R := r.toContinuousLinearMap
  let g := R ∘ f
  have hg : AnalyticAt ℂ g p := (R.analyticAt _).comp ha
  have hd : fderiv ℂ g p = ContinuousLinearMap.id ℂ E := by
    rw [show fderiv ℂ g p = R.comp (fderiv ℂ f p) from
      (R.hasFDerivAt.comp p ha.differentiableAt.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hr v
  have h : HasStrictFDerivAt g (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) p := by
    have a := hg.hasStrictFDerivAt
    rwa [hd] at a
  let e := h.toOpenPartialHomeomorph g
  refine ⟨e.source, e.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro x hx y hy eq
  exact e.injOn hx hy (congrArg R eq)

private theorem localRanks (f : P → Y) (p : P) (ha : AnalyticAt ℂ f p)
    (hi : Function.Injective (fderiv ℂ (fun z => f (p.1,z)) p.2))
    (hs : Function.Surjective (fderiv ℂ f p)) :
    (∃ U ∈ 𝓝 p, InjOn (fun u : P => (u.1,f u)) U) ∧
    ∀ᶠ u in 𝓝 p, Function.Injective (fderiv ℂ (fun z => f (u.1,z)) u.2) ∧
      Function.Surjective (fderiv ℂ f u) := by
  let G : P → MPt × Y := fun u => (u.1,f u)
  have ag : AnalyticAt ℂ G p := analyticAt_fst.prod ha
  have vert (u : P) (h : DifferentiableAt ℂ f u) :
      fderiv ℂ (fun z => f (u.1,z)) u.2 =
        (fderiv ℂ f u).comp (ContinuousLinearMap.inr ℂ MPt Z) :=
    (h.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2)).fderiv
  have aug (u : P) (h : DifferentiableAt ℂ f u) :
      fderiv ℂ G u = (ContinuousLinearMap.fst ℂ MPt Z).prod (fderiv ℂ f u) :=
    (hasFDerivAt_fst.prodMk h.hasFDerivAt).fderiv
  have ig : Function.Injective (fderiv ℂ G p) := by
    rw [aug p ha.differentiableAt]
    rw [vert p ha.differentiableAt] at hi
    intro v w h
    have e : ((ContinuousLinearMap.fst ℂ MPt Z).prod (fderiv ℂ f p)) (v-w) = 0 :=
      by rw [map_sub,h,sub_self]
    have e₁ : (v-w).1 = 0 := congrArg Prod.fst e
    have e₂ : fderiv ℂ f p (v-w) = 0 := congrArg Prod.snd e
    apply sub_eq_zero.mp
    refine Prod.ext e₁ (hi ?_)
    rw [show (0 : P).2 = (0 : Z) from rfl,map_zero]
    change fderiv ℂ f p (0,(v-w).2) = 0
    rwa [show (0,(v-w).2) = v-w from Prod.ext e₁.symm rfl]
  obtain ⟨r,hr⟩ := (fderiv ℂ f p).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let R := r.toContinuousLinearMap
  let H := fun u => (fderiv ℂ f u).comp R
  have ih : Function.Injective (H p) := by
    have e : H p = ContinuousLinearMap.id ℂ Y :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hr v
    rw [e]
    exact Function.injective_id
  have ch : ContinuousAt H p := ha.fderiv.continuousAt.clm_comp continuousAt_const
  have eg : ∀ᶠ u in 𝓝 p, Function.Injective (fderiv ℂ G u) :=
    ag.fderiv.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds ig)
  have eh : ∀ᶠ u in 𝓝 p, Function.Injective (H u) :=
    ch.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds ih)
  refine ⟨localInverse ag ig, ?_⟩
  filter_upwards [eg, eh, ha.eventually_analyticAt] with u gu hu au
  constructor
  · rw [vert u au.differentiableAt]
    rw [aug u au.differentiableAt] at gu
    intro v w e
    exact congrArg Prod.snd (@gu (0,v) (0,w) (Prod.ext rfl e))
  · have onto : Function.Surjective (H u).toLinearMap :=
      (LinearMap.injective_iff_surjective (f := (H u).toLinearMap)).mp hu
    intro y
    obtain ⟨v,hv⟩ := onto y
    exact ⟨R v,hv⟩

private theorem h3direction {a b : Bool} {z y : ℂ} (h : P1Same a z b y) :
    (if a = b then z else z⁻¹) = y ∧
    (∀ᶠ t in 𝓝 z, P1Same a t b (if a = b then t else t⁻¹)) ∧
    AnalyticAt ℂ (fun t : ℂ => if a = b then t else t⁻¹) z := by
  rcases h with ⟨eq,rfl⟩ | ⟨ne,nz,rfl⟩
  · subst b
    cases a <;> exact ⟨rfl,Eventually.of_forall (fun _ => Or.inl ⟨rfl,rfl⟩),analyticAt_id⟩
  · refine ⟨by simp [ne],?_,?_⟩
    · filter_upwards [eventually_ne_nhds nz] with t ht
      exact Or.inr ⟨ne,ht,by simp [ne]⟩
    · simp only [ite_eq_right ne]
      exact (analyticAt_id (𝕜 := ℂ)).inv nz

private theorem h3angle {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') :
    let g := h3LocalChange a b a' b'
    g z = z' ∧ AnalyticAt ℂ g z ∧ ∀ᶠ y in 𝓝 z, P1P1Same a b y a' b' (g y) := by
  obtain ⟨e₁,n₁,g₁⟩ := h3direction h.1
  obtain ⟨e₂,n₂,g₂⟩ := h3direction h.2
  refine ⟨Prod.ext e₁ e₂,(g₁.comp analyticAt_fst).prod (g₂.comp analyticAt_snd),?_⟩
  exact (continuousAt_fst.tendsto.eventually n₁).and (continuousAt_snd.tendsto.eventually n₂)

private theorem sameCoord (s : RawCentralContactSeed ι) {p q : ι × Y} {j : ι}
    (h : AtlasSame s.O s.phi p q) (k : AtlasInChart s.O q j) :
    AtlasInChart s.O p j ∧ atlasCoord s.phi p j = atlasCoord s.phi q j := by
  have n : s.phi p.1 q.1 p.2 ∈ s.O q.1 j := by rw [h.2]; exact k
  obtain ⟨mem,eq⟩ := s.atlas.2.2.2.2.2.2.1 _ _ _ _ h.1 n
  exact ⟨mem, eq.symm.trans (congrArg (s.phi q.1 j) h.2)⟩

private theorem coordTransition (s : RawCentralContactSeed ι) {p q : ι × Y} {i j : ι}
    (h : AtlasSame s.O s.phi p q) (a : AtlasInChart s.O p i) (b : AtlasInChart s.O q j) :
    atlasCoord s.phi p i ∈ s.O i j ∧
      s.phi i j (atlasCoord s.phi p i) = atlasCoord s.phi q j := by
  have hj := (sameCoord s h b).1
  have h' : AtlasSame s.O s.phi (i,atlasCoord s.phi p i) p :=
    ⟨s.atlas.2.2.2.2.1 _ _ a, s.atlas.2.2.2.2.2.1 _ _ _ a⟩
  exact ⟨(sameCoord s h' hj).1, (sameCoord s h' hj).2.trans (sameCoord s h b).2⟩

private theorem transfer {f g : P → Y} {t : MPt} {z w : Z} (e : Z → Z) (m : Y → Y)
    (he : e z = w) (de : DifferentiableAt ℂ e z)
    (dg : DifferentiableAt ℂ g (t,w)) (dm : DifferentiableAt ℂ m (g (t,w)))
    (eq : ∀ᶠ p in 𝓝 (t,z), f p = m (g (p.1,e p.2)))
    (hi : Function.Injective (fderiv ℂ (fun u => f (t,u)) z))
    (hs : Function.Surjective (fderiv ℂ f (t,z))) :
    Function.Injective (fderiv ℂ (fun u => g (t,u)) w) ∧
      Function.Surjective (fderiv ℂ g (t,w)) := by
  subst w
  let E : P → P := fun u => (u.1, e u.2)
  have dE : DifferentiableAt ℂ E (t,z) :=
    differentiableAt_fst.prodMk (de.comp (t,z) differentiableAt_snd)
  let M := fderiv ℂ m (g (t,e z))
  let D := fderiv ℂ g (t,e z)
  have j : fderiv ℂ f (t,z) = M.comp (D.comp (fderiv ℂ E (t,z))) :=
    (dm.hasFDerivAt.comp (t,z) (dg.hasFDerivAt.comp (t,z) dE.hasFDerivAt)).congr_of_eventuallyEq
      eq |>.fderiv
  rw [j] at hs
  have ontoM : Function.Surjective M.toLinearMap := by
    intro y
    obtain ⟨u,h⟩ := hs y
    exact ⟨D (fderiv ℂ E (t,z) u),h⟩
  have monoM := (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mpr ontoM
  constructor
  · let G := fun u => g (t,u)
    have dG : DifferentiableAt ℂ G (e z) :=
      dg.comp (e z) ((differentiableAt_const t).prodMk differentiableAt_id)
    have J : fderiv ℂ (fun u => f (t,u)) z = M.comp ((fderiv ℂ G (e z)).comp (fderiv ℂ e z)) := by
      have cont : ContinuousAt (fun u : Z => (t,u)) z := continuousAt_const.prodMk continuousAt_id
      exact ((dm.hasFDerivAt.comp z (dG.hasFDerivAt.comp z de.hasFDerivAt)).congr_of_eventuallyEq
        (cont.tendsto.eventually eq)).fderiv
    rw [J] at hi
    have ie : Function.Injective (fderiv ℂ e z).toLinearMap := by
      intro x y h
      exact hi (congrArg (fun v => M (fderiv ℂ G (e z) v)) h)
    have se := (LinearMap.injective_iff_surjective (f := (fderiv ℂ e z).toLinearMap)).mp ie
    intro x y h
    obtain ⟨u,rfl⟩ := se x
    obtain ⟨v,rfl⟩ := se y
    exact congrArg (fderiv ℂ e z) (hi (congrArg M h))
  · intro y
    obtain ⟨u,h⟩ := hs (M y)
    exact ⟨fderiv ℂ E (t,z) u, monoM h⟩

private theorem jointRank (s : RawCentralContactSeed ι) (Q : Family ι)
    {t : MPt} (hc : ∀ᶠ t' in 𝓝 t, IsSkyChartCompatible s.O s.phi (Q t'))
    {a b a' b' : Bool} {z w : Z} {i j : ι} (ang : P1P1Same a b z a' b' w)
    (h : IsAtlasHolAt s.O s.phi (image Q a b) (t,z) i)
    (h' : IsAtlasHolAt s.O s.phi (image Q a' b') (t,w) j)
    (hi : Function.Injective (fderiv ℂ (fun u => coord s Q a b i (t,u)) z))
    (hs : Function.Surjective (fderiv ℂ (coord s Q a b i) (t,z))) :
    Function.Injective (fderiv ℂ (fun u => coord s Q a' b' j (t,u)) w) ∧
      Function.Surjective (fderiv ℂ (coord s Q a' b' j) (t,w)) := by
  let e := h3LocalChange a b a' b'
  obtain ⟨he,de,near⟩ := h3angle ang
  have c : Tendsto (fun u : P => (u.1,e u.2)) (𝓝 (t,z)) (𝓝 (t,w)) := by
    rw [← he]
    exact (continuous_fst.tendsto (t,z)).prodMk_nhds
      (de.continuousAt.tendsto.comp (continuous_snd.tendsto (t,z)))
  have ev : ∀ᶠ u in 𝓝 (t,z), coord s Q a' b' j (u.1,e u.2) ∈ s.O j i ∧
      s.phi j i (coord s Q a' b' j (u.1,e u.2)) = coord s Q a b i u := by
    filter_upwards [continuousAt_fst.tendsto.eventually hc, h.1, c.eventually h'.1,
      continuousAt_snd.tendsto.eventually near] with u hu viu vju k
    exact coordTransition s (hu _ _ _ _ _ _
      ⟨h3LocalSame_symm k.1,h3LocalSame_symm k.2⟩) vju viu
  have mem : coord s Q a' b' j (t,w) ∈ s.O j i := by rw [← he]; exact ev.self_of_nhds.1
  exact transfer (f := coord s Q a b i) (g := coord s Q a' b' j) e (s.phi j i)
    he de.differentiableAt h'.2 ((s.atlas.2.2.2.1 _ _).differentiableAt
      ((s.atlas.2.1 _ _).1.mem_nhds mem)) (ev.mono fun _ k => k.2.symm) hi hs

private theorem tube {E : Type} [TopologicalSpace E] {K : Set E} (c : IsCompact K)
    {C : MPt → E → Prop} (near : ∀ z ∈ K, ∀ᶠ u in 𝓝 ((0 : MPt),z), C u.1 u.2) :
    ∀ᶠ t in 𝓝 (0 : MPt), ∀ z ∈ K, C t z := by
  let A := {p : MPt × E | C p.1 p.2}
  have hyp : ({0} : Set MPt) ×ˢ K ⊆ interior A := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    obtain rfl : p = 0 := mem_singleton_iff.mp hp
    exact mem_interior_iff_mem_nhds.mpr (near z hz)
  obtain ⟨B,D,op,_,cover,covered,inside⟩ :=
    generalized_tube_lemma isCompact_singleton c isOpen_interior hyp
  filter_upwards [op.mem_nhds (cover (Set.mem_singleton 0))] with p hp
  intro z hz
  exact interior_subset (s := A) (inside (show (p,z) ∈ B ×ˢ D from ⟨hp,covered hz⟩))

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

private theorem injectiveNearPair (sep : T_4_3_atlas_separation)
    (s : RawCentralContactSeed ι) (Q : Family ι) (zero : Q 0 = s.sky)
    (hc : ∀ᶠ t in 𝓝 (0 : MPt), IsSkyChartCompatible s.O s.phi (Q t))
    (a b a' b' : Bool) (z w : Z) {i j : ι}
    (h : IsAtlasHolAt s.O s.phi (image Q a b) (0,z) i)
    (h' : IsAtlasHolAt s.O s.phi (image Q a' b') (0,w) j)
    (inv : ∃ U ∈ 𝓝 ((0 : MPt),z), InjOn (fun p : P => (p.1,coord s Q a b i p)) U) :
    ∀ᶠ u in 𝓝 ((0 : MPt),z,w),
      AtlasSame s.O s.phi (Q u.1 a b u.2.1) (Q u.1 a' b' u.2.2) →
      P1P1Same a b u.2.1 a' b' u.2.2 := by
  let u₀ := ((0 : MPt),z,w)
  let l : MPt × Z × Z → P := fun u => (u.1,u.2.1)
  let r : MPt × Z × Z → P := fun u => (u.1,u.2.2)
  have cl : ContinuousAt l u₀ := continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  have cr : ContinuousAt r u₀ := continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)
  by_cases eq : AtlasSame s.O s.phi (image Q a b (0,z)) (image Q a' b' (0,w))
  · change AtlasSame s.O s.phi (Q 0 a b z) (Q 0 a' b' w) at eq
    rw [zero] at eq
    obtain ⟨U,op,inj⟩ := inv
    have same := s.embedded.1 _ _ _ _ _ _ eq
    obtain ⟨e,de,near⟩ := h3angle (a := a') (b := b') (z := w) (a' := a) (b' := b) (z' := z)
      ⟨h3LocalSame_symm same.1,h3LocalSame_symm same.2⟩
    let g := h3LocalChange a' b' a b
    let R : MPt × Z × Z → P := fun u => (u.1,g u.2.2)
    have cR : Tendsto R (𝓝 u₀) (𝓝 (0,z)) := by
      have c : Tendsto R (𝓝 u₀) (𝓝 (0,g w)) := (continuous_fst.tendsto u₀).prodMk_nhds
        (de.continuousAt.tendsto.comp cr.snd.tendsto)
      exact (show ((0 : MPt),g w) = (0,z) from Prod.ext rfl e) ▸ c
    filter_upwards [cl.tendsto op, cR op, cR.eventually h.1,
      cr.snd.tendsto.eventually near, continuousAt_fst.tendsto.eventually hc] with u hu hv hv' hw ht
    intro k
    have kw := ht _ _ _ _ _ _ hw
    have read := sameCoord s kw hv'
    have ex : (l u).2 = (R u).2 :=
      congrArg Prod.snd (inj hu hv (Prod.ext rfl ((sameCoord s k read.1).2.trans read.2)))
    change P1P1Same a b (l u).2 a' b' (r u).2
    rw [ex]
    exact ⟨h3LocalSame_symm hw.1,h3LocalSame_symm hw.2⟩
  · have apart := sep P P ι 5 _ _ _ s.atlas _ _ _ _ _ _ h h' eq
    exact ((cl.prodMk cr).tendsto.eventually apart).mono fun _ k hq => (k hq).elim

/-- The two rank conditions are open in one chart and pass through every
chart change. For injectivity, use the augmented map (parameter, image) near
the diagonal, and Hausdorff separation off the diagonal. Compactness of the
closed coordinate bidiscs gives a single neighbourhood, even for pairs of
distinct sky labels tending to one another. -/
theorem S_h_3_embedded_persistence_v4_v2 (hr : T_4_2_ray_atlas_chart)
    (sep : T_4_3_atlas_separation) (ho : T_holo_osgood) : T_h_3_embedded_persistence_v4 := by
  intro ι s Q zero hq hc hs
  obtain ⟨V,hV,hol⟩ := hq
  have read : ∀ᶠ t in 𝓝 (0 : MPt), ∀ a b z j, AtlasInChart s.O (Q t a b z) j →
      IsAtlasHolAt s.O s.phi (image Q a b) (t,z) j := by
    filter_upwards [hV] with t ht
    intro a b z j vis
    obtain ⟨i,hi⟩ := hol a b (t,z) ⟨ht,mem_univ z⟩
    exact (hr P ι 5 _ _ _ _ _ _ _ s.atlas hi vis).1
  let i (a b : Bool) (z : Z) := (s.sky a b z).1
  have init (a b : Bool) (z : Z) : IsAtlasHolAt s.O s.phi (image Q a b) (0,z) (i a b z) := by
    apply read.self_of_nhds
    rw [zero]
    exact (s.compatible a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  have start (a b : Bool) (z : Z) :
      (∃ U ∈ 𝓝 ((0 : MPt),z), InjOn (fun u : P => (u.1,coord s Q a b (i a b z) u)) U) ∧
      ∀ᶠ u in 𝓝 ((0 : MPt),z),
        Function.Injective (fderiv ℂ (fun w => coord s Q a b (i a b z) (u.1,w)) u.2) ∧
        Function.Surjective (fderiv ℂ (coord s Q a b (i a b z)) u) := by
    have vis : AtlasInChart s.O (s.sky a b z) (i a b z) := by
      rw [← zero]; exact (init a b z).1.self_of_nhds
    apply localRanks
    · have ev : ∀ᶠ u in 𝓝 ((0 : MPt),z), DifferentiableAt ℂ (coord s Q a b (i a b z)) u := by
        filter_upwards [continuousAt_fst.tendsto.eventually read, (init a b z).1] with u h k
        exact (h a b _ _ k).2
      obtain ⟨D,hD,op,hz⟩ := _root_.eventually_nhds_iff.mp ev
      exact analyticAt_pi_iff.mpr fun j =>
        ho _ D _ op (fun u hu => (((ContinuousLinearMap.proj j : Y →L[ℂ] ℂ).differentiableAt).comp u
          (hD u hu)).differentiableWithinAt) _ hz
    · change Function.Injective (fderiv ℂ (fun u => atlasCoord s.phi (Q 0 a b u) (i a b z)) z)
      rw [zero]; exact s.embedded.2 _ _ _ _ vis
    · exact hs _ _ _ _ vis
  have compactK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have localPair : ∀ᶠ t in 𝓝 (0 : MPt), ∀ a b c d, ∀ p ∈ K ×ˢ K,
      AtlasSame s.O s.phi (Q t a b p.1) (Q t c d p.2) → P1P1Same a b p.1 c d p.2 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
    apply tube (compactK.prod compactK)
    intro p _
    exact injectiveNearPair sep s Q zero hc a b c d p.1 p.2
      (init a b p.1) (init c d p.2) (start a b p.1).1
  have ranks : ∀ᶠ t in 𝓝 (0 : MPt), ∀ a b, ∀ z ∈ K,
      ∃ j, AtlasInChart s.O (Q t a b z) j ∧
        Function.Injective (fderiv ℂ (fun w => coord s Q a b j (t,w)) z) ∧
        Function.Surjective (fderiv ℂ (coord s Q a b j) (t,z)) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    apply tube compactK
    intro z _
    filter_upwards [(init a b z).1, (start a b z).2] with u h k
    exact ⟨_,h,k⟩
  filter_upwards [localPair, ranks, read, hc.eventually_nhds] with t pair rk rd ct
  have allRanks (a b : Bool) (z : Z) (j : ι) (h : AtlasInChart s.O (Q t a b z) j) :
      Function.Injective (fderiv ℂ (fun u => coord s Q a b j (t,u)) z) ∧
        Function.Surjective (fderiv ℂ (coord s Q a b j) (t,z)) := by
    obtain ⟨c,d,w,m,e⟩ := bounded a b z
    obtain ⟨l,hl,inj,surj⟩ := rk c d w m
    exact jointRank s Q ct ⟨h3LocalSame_symm e.1,h3LocalSame_symm e.2⟩
      (rd c d w l hl) (rd a b z j h) inj surj
  refine ⟨⟨?_,fun a b z j h => (allRanks a b z j h).1⟩,fun a b z j h => (allRanks a b z j h).2⟩
  intro a b z a' b' w same
  obtain ⟨c,d,u,mu,eu⟩ := bounded a b z
  obtain ⟨c',d',v,mv,ev⟩ := bounded a' b' w
  have hu := ct.self_of_nhds c d u a b z ⟨h3LocalSame_symm eu.1,h3LocalSame_symm eu.2⟩
  have hv := ct.self_of_nhds a' b' w c' d' v ev
  have tr {p q r : ι × Y} (x : AtlasSame s.O s.phi p q) (y : AtlasSame s.O s.phi q r) :
      AtlasSame s.O s.phi p r := by
    have h := s.atlas.2.2.2.2.2.2.1 p.1 q.1 r.1 _ x.1 (by rw [x.2]; exact y.1)
    exact ⟨h.1, h.2.symm.trans ((congrArg (s.phi q.1 r.1) x.2).trans y.2)⟩
  have e := pair c d c' d' (u,v) ⟨mu,mv⟩ (tr hu (tr same hv))
  exact ⟨h3LocalSame_trans eu.1 (h3LocalSame_trans e.1 (h3LocalSame_symm ev.1)),
    h3LocalSame_trans eu.2 (h3LocalSame_trans e.2 (h3LocalSame_symm ev.2))⟩

end ProjectiveTwistorEinsteinGerms.Cards
