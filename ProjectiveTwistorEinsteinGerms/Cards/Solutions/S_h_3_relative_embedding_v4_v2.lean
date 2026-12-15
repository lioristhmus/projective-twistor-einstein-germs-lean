module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_embedding_v4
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

open Filter Topology Set Metric

variable {ι B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

private abbrev Z := ℂ × ℂ
private abbrev Y := Fin 5 → ℂ
private abbrev Pt (B : Type) := (B × MPt) × Z
private abbrev Family (B ι : Type) := B × MPt → Bool → Bool → Z → ι × Y
private abbrev coord (s : RelativeContactSeed B ι) (Q : Family B ι) (a b : Bool) (j : ι) :=
  fun p : Pt B => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) j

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

private theorem localRanks [FiniteDimensional ℂ B] (f : Pt B → Y) (p : Pt B) (ha : AnalyticAt ℂ f p)
    (hi : Function.Injective (fderiv ℂ (fun z => f (p.1,z)) p.2))
    :
    (∃ U ∈ 𝓝 p, InjOn (fun u : Pt B => (u.1,f u)) U) ∧
    ∀ᶠ u in 𝓝 p, Function.Injective (fderiv ℂ (fun z => f (u.1,z)) u.2) := by
  let G : Pt B → (B × MPt) × Y := fun u => (u.1,f u)
  have ag : AnalyticAt ℂ G p := analyticAt_fst.prod ha
  have vert (u : Pt B) (h : DifferentiableAt ℂ f u) :
      fderiv ℂ (fun z => f (u.1,z)) u.2 =
        (fderiv ℂ f u).comp (ContinuousLinearMap.inr ℂ (B × MPt) Z) :=
    (h.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2)).fderiv
  have aug (u : Pt B) (h : DifferentiableAt ℂ f u) :
      fderiv ℂ G u = (ContinuousLinearMap.fst ℂ (B × MPt) Z).prod (fderiv ℂ f u) :=
    (hasFDerivAt_fst.prodMk h.hasFDerivAt).fderiv
  have ig : Function.Injective (fderiv ℂ G p) := by
    rw [aug p ha.differentiableAt]
    rw [vert p ha.differentiableAt] at hi
    intro v w h
    have e : ((ContinuousLinearMap.fst ℂ (B × MPt) Z).prod (fderiv ℂ f p)) (v-w) = 0 :=
      by rw [map_sub,h,sub_self]
    have e₁ : (v-w).1 = 0 := congrArg Prod.fst e
    have e₂ : fderiv ℂ f p (v-w) = 0 := congrArg Prod.snd e
    apply sub_eq_zero.mp
    refine Prod.ext e₁ (hi ?_)
    rw [show (0 : Pt B).2 = (0 : Z) from rfl,map_zero]
    change fderiv ℂ f p (0,(v-w).2) = 0
    rwa [show (0,(v-w).2) = v-w from Prod.ext e₁.symm rfl]
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  have eg : ∀ᶠ u in 𝓝 p, Function.Injective (fderiv ℂ G u) :=
    ag.fderiv.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds ig)
  refine ⟨localInverse ag ig, ?_⟩
  filter_upwards [eg, ha.eventually_analyticAt] with u gu au
  rw [vert u au.differentiableAt]
  rw [aug u au.differentiableAt] at gu
  intro v w e
  exact congrArg Prod.snd (@gu (0,v) (0,w) (Prod.ext rfl e))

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

private theorem sameCoord (s : RelativeContactSeed B ι) {ρ : B} (hρ : ρ ∈ s.V) {p q : ι × Y} {j : ι}
    (h : AtlasSame (s.O ρ) (s.phi ρ) p q) (k : AtlasInChart (s.O ρ) q j) :
    AtlasInChart (s.O ρ) p j ∧ atlasCoord (s.phi ρ) p j = atlasCoord (s.phi ρ) q j := by
  have n : (s.phi ρ) p.1 q.1 p.2 ∈ (s.O ρ) q.1 j := by rw [h.2]; exact k
  obtain ⟨mem,eq⟩ := (s.atlas ρ hρ).2.2.2.2.2.2.1 _ _ _ _ h.1 n
  exact ⟨mem, eq.symm.trans (congrArg ((s.phi ρ) q.1 j) h.2)⟩

private theorem coordTransition (s : RelativeContactSeed B ι) {ρ : B} (hρ : ρ ∈ s.V) {p q : ι × Y} {i j : ι}
    (h : AtlasSame (s.O ρ) (s.phi ρ) p q) (a : AtlasInChart (s.O ρ) p i) (b : AtlasInChart (s.O ρ) q j) :
    atlasCoord (s.phi ρ) p i ∈ (s.O ρ) i j ∧
      (s.phi ρ) i j (atlasCoord (s.phi ρ) p i) = atlasCoord (s.phi ρ) q j := by
  have hj := (sameCoord s hρ h b).1
  have h' : AtlasSame (s.O ρ) (s.phi ρ) (i,atlasCoord (s.phi ρ) p i) p :=
    ⟨(s.atlas ρ hρ).2.2.2.2.1 _ _ a, (s.atlas ρ hρ).2.2.2.2.2.1 _ _ _ a⟩
  exact ⟨(sameCoord s hρ h' hj).1, (sameCoord s hρ h' hj).2.trans (sameCoord s hρ h b).2⟩

private theorem transfer {f g : Z → Y} {z w : Z} (e : Z → Z) (m : Y → Y)
    (he : e z = w) (de : DifferentiableAt ℂ e z)
    (dg : DifferentiableAt ℂ g w) (dm : DifferentiableAt ℂ m (g w))
    (eq : ∀ᶠ y in 𝓝 z, f y = m (g (e y)))
    (hi : Function.Injective (fderiv ℂ f z)) :
    Function.Injective (fderiv ℂ g w) := by
  subst w
  let M := fderiv ℂ m (g (e z))
  have J : fderiv ℂ f z = M.comp ((fderiv ℂ g (e z)).comp (fderiv ℂ e z)) :=
    ((dm.hasFDerivAt.comp z (dg.hasFDerivAt.comp z de.hasFDerivAt)).congr_of_eventuallyEq eq).fderiv
  rw [J] at hi
  have ie : Function.Injective (fderiv ℂ e z).toLinearMap := by
    intro x y h
    exact hi (congrArg (fun v => M (fderiv ℂ g (e z) v)) h)
  have se := (LinearMap.injective_iff_surjective (f := (fderiv ℂ e z).toLinearMap)).mp ie
  intro x y h
  obtain ⟨u,rfl⟩ := se x
  obtain ⟨v,rfl⟩ := se y
  exact congrArg (fderiv ℂ e z) (hi (congrArg M h))

private theorem angularRank (s : RelativeContactSeed B ι) (Q : Family B ι)
    {t : B × MPt} (bt : t.1 ∈ s.V) (hc : IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    {a b a' b' : Bool} {z w : Z} {i j : ι} (ang : P1P1Same a b z a' b' w)
    (h : s.HolAt Q a b t z i) (h' : s.HolAt Q a' b' t w j)
    (hi : Function.Injective (fderiv ℂ (fun u => coord s Q a b i (t,u)) z)) :
    Function.Injective (fderiv ℂ (fun u => coord s Q a' b' j (t,u)) w) := by
  let e := h3LocalChange a b a' b'
  obtain ⟨he,de,near⟩ := h3angle ang
  have c : Tendsto (fun u => (t,e u)) (𝓝 z) (𝓝 (t,w)) := by
    rw [← he]
    exact tendsto_const_nhds.prodMk_nhds de.continuousAt.tendsto
  have l : ContinuousAt (fun u : Z => (t,u)) z := continuousAt_const.prodMk continuousAt_id
  have ev : ∀ᶠ u in 𝓝 z, coord s Q a' b' j (t,e u) ∈ s.O t.1 j i ∧
      s.phi t.1 j i (coord s Q a' b' j (t,e u)) = coord s Q a b i (t,u) := by
    filter_upwards [l.tendsto.eventually h.1,c.eventually h'.1,near] with u viu vju k
    exact coordTransition s bt (hc _ _ _ _ _ _
      ⟨h3LocalSame_symm k.1,h3LocalSame_symm k.2⟩) vju viu
  have mem : coord s Q a' b' j (t,w) ∈ s.O t.1 j i := by rw [← he]; exact ev.self_of_nhds.1
  exact transfer (f := fun u => coord s Q a b i (t,u))
    (g := fun u => coord s Q a' b' j (t,u)) e (s.phi t.1 j i)
    he de.differentiableAt h'.2.curry_right.differentiableAt (((s.atlas t.1 bt).2.2.2.1 _ _).differentiableAt
      (((s.atlas t.1 bt).2.1 _ _).1.mem_nhds mem)) (ev.mono fun _ k => k.2.symm) hi

omit [NormedSpace ℂ B] in
private theorem tube {E : Type} [TopologicalSpace E] {K : Set E} (c : IsCompact K)
    {C : (B × MPt) → E → Prop} (near : ∀ z ∈ K, ∀ᶠ u in 𝓝 ((0 : (B × MPt)),z), C u.1 u.2) :
    ∀ᶠ t in 𝓝 (0 : (B × MPt)), ∀ z ∈ K, C t z := by
  let A := {p : (B × MPt) × E | C p.1 p.2}
  have hyp : ({0} : Set (B × MPt)) ×ˢ K ⊆ interior A := by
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

private theorem injectiveNearPair (s : RelativeContactSeed B ι)
    (Q : Family B ι) (zero : Q 0 = s.sky)
    (hc : ∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V ∧ IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    (a b a' b' : Bool) (z w : Z)
    (h : s.HolAt Q a b 0 z (s.sky a b z).1)
    (h' : s.HolAt Q a' b' 0 w (s.sky a' b' w).1)
    (inv : ∃ U ∈ 𝓝 ((0 : B × MPt),z),
      InjOn (fun p : Pt B => (p.1,coord s Q a b (s.sky a b z).1 p)) U) :
    ∀ᶠ u in 𝓝 ((0 : B × MPt),z,w),
      AtlasSame (s.O u.1.1) (s.phi u.1.1) (Q u.1 a b u.2.1) (Q u.1 a' b' u.2.2) →
      P1P1Same a b u.2.1 a' b' u.2.2 := by
  let i := (s.sky a b z).1
  let j := (s.sky a' b' w).1
  let u₀ := ((0 : B × MPt),z,w)
  let l : (B × MPt) × Z × Z → Pt B := fun u => (u.1,u.2.1)
  let r : (B × MPt) × Z × Z → Pt B := fun u => (u.1,u.2.2)
  have cl : ContinuousAt l u₀ := continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  have cr : ContinuousAt r u₀ := continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)
  by_cases eq : AtlasSame (s.O 0) (s.phi 0) (s.sky a b z) (s.sky a' b' w)
  · obtain ⟨U,op,inj⟩ := inv
    have same := s.embedded.1 _ _ _ _ _ _ eq
    obtain ⟨e,de,near⟩ := h3angle (a := a') (b := b') (z := w) (a' := a) (b' := b) (z' := z)
      ⟨h3LocalSame_symm same.1,h3LocalSame_symm same.2⟩
    let g := h3LocalChange a' b' a b
    let R : (B × MPt) × Z × Z → Pt B := fun u => (u.1,g u.2.2)
    have cR : Tendsto R (𝓝 u₀) (𝓝 (0,z)) := by
      have c : Tendsto R (𝓝 u₀) (𝓝 (0,g w)) := (continuous_fst.tendsto u₀).prodMk_nhds
        (de.continuousAt.tendsto.comp cr.snd.tendsto)
      exact (show ((0 : (B × MPt)),g w) = (0,z) from Prod.ext rfl e) ▸ c
    filter_upwards [cl.tendsto op, cR op, cR.eventually h.1,
      cr.snd.tendsto.eventually near, continuousAt_fst.tendsto.eventually hc] with u hu hv hv' hw ht
    intro k
    have kw := ht.2 _ _ _ _ _ _ hw
    have read := sameCoord s ht.1 kw hv'
    have ex : (l u).2 = (R u).2 :=
      congrArg Prod.snd (inj hu hv (Prod.ext rfl ((sameCoord s ht.1 k read.1).2.trans read.2)))
    change P1P1Same a b (l u).2 a' b' (r u).2
    rw [ex]
    exact ⟨h3LocalSame_symm hw.1,h3LocalSame_symm hw.2⟩
  · have mem (c d : Bool) (y : Z) : (s.sky c d y).2 ∈ s.U 0 (s.sky c d y).1 :=
      ((s.atlas 0 s.zero).2.1 _ _).2
        (s.compatible c d y c d y ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
    have e0 (c d : Bool) (y : Z) :
        coord s Q c d (s.sky c d y).1 (0,y) = (s.sky c d y).2 := by
      change atlasCoord (s.phi 0) (Q 0 c d y) (s.sky c d y).1 = _
      rw [zero]
      exact ((s.atlas 0 s.zero).2.2.1 _).2 _ (mem c d y)
    have apart := s.separated 0 s.zero i j _ (mem a b z) _ (mem a' b' w) eq
    let F := fun u : (B × MPt) × Z × Z =>
      (u.1.1,coord s Q a b i (l u),coord s Q a' b' j (r u))
    have c : ContinuousAt F u₀ := (continuousAt_fst.comp continuousAt_fst).prodMk
      ((ContinuousAt.comp (g := coord s Q a b i) (f := l) h.2.continuousAt cl).prodMk
        (ContinuousAt.comp (g := coord s Q a' b' j) (f := r) h'.2.continuousAt cr))
    have t : Tendsto F (𝓝 u₀) (𝓝 ((0 : B),(s.sky a b z).2,(s.sky a' b' w).2)) := by
      have eF : F u₀ = ((0 : B),(s.sky a b z).2,(s.sky a' b' w).2) :=
        Prod.ext rfl (Prod.ext (e0 a b z) (e0 a' b' w))
      rw [← eF]
      exact c.tendsto
    filter_upwards [cl.tendsto.eventually h.1,cr.tendsto.eventually h'.1,
      continuousAt_fst.tendsto.eventually hc,t.eventually apart] with u hu hv ht sep
    intro k
    exact (sep (coordTransition s ht.1 k hu hv)).elim

private theorem contactFormula (s : RelativeContactSeed B ι) (Q : Family B ι)
    {t : B × MPt} {a b : Bool} {z : Z} {i : ι} (h : s.HolAt Q a b t z i) (v : MPt) :
    skyKod (s.phi t.1) (s.alpha t.1) (fun u => Q (t.1,u)) t.2 v a b z i =
      s.alpha t.1 i (coord s Q a b i (t,z)) (fderiv ℂ (coord s Q a b i) (t,z) ((0,v),0)) := by
  have embed : HasFDerivAt (fun y : MPt => ((t.1,y),z))
      ((ContinuousLinearMap.inr ℂ B MPt).prod 0) t.2 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) t.1 t.2).prodMk (hasFDerivAt_const z t.2)
  unfold skyKod
  exact congrArg (fun L : MPt →L[ℂ] Y => s.alpha t.1 i (coord s Q a b i (t,z)) (L v))
    (h.2.differentiableAt.hasFDerivAt.comp t.2 embed).fderiv

private theorem injectiveNear (s : RelativeContactSeed B ι) (Q : Family B ι)
    (read : ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ a b z i,
      AtlasInChart (s.O t.1) (Q t a b z) i → s.HolAt Q a b t z i)
    (hi : ∀ v : MPt, (∀ a b z i, AtlasInChart (s.O 0) (Q 0 a b z) i →
      skyKod (s.phi 0) (s.alpha 0) (fun u => Q (0,u)) 0 v a b z i = 0) → v = 0) :
    ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ v : MPt, (∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
      skyKod (s.phi t.1) (s.alpha t.1) (fun u => Q (t.1,u)) t.2 v a b z i = 0) → v = 0 := by
  let D (t : B × MPt) (v : MPt) := ∃ a b z i,
    AtlasInChart (s.O t.1) (Q t a b z) i ∧
      skyKod (s.phi t.1) (s.alpha t.1) (fun u => Q (t.1,u)) t.2 v a b z i ≠ 0
  have ok : ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ v ∈ sphere (0 : MPt) 1, D t v := by
    apply tube (isCompact_sphere _ _)
    intro v hv
    have nz : v ≠ 0 := by intro e; simp [e] at hv
    have h : D 0 v := by
      by_contra none
      apply nz
      apply hi
      intro a b z i vis
      by_contra ne
      exact none ⟨a,b,z,i,vis,ne⟩
    obtain ⟨a,b,z,i,vis,k⟩ := h
    let q := coord s Q a b i
    have j := read.self_of_nhds a b z i vis
    have m : q (0,z) ∈ s.U 0 i := ((s.atlas 0 s.zero).2.1 _ _).2
      ((s.atlas 0 s.zero).2.2.2.2.1 _ _ vis)
    have em : ContinuousAt (fun p : (B × MPt) × MPt => (p.1,z)) (0,v) :=
      continuousAt_fst.prodMk continuousAt_const
    have c : ContinuousAt (fun p : (B × MPt) × MPt => (p.1.1,q (p.1,z))) (0,v) :=
      (continuousAt_fst.comp continuousAt_fst).prodMk (j.2.continuousAt.comp (g := q)
        (f := fun p : (B × MPt) × MPt => (p.1,z)) em)
    have ct : ContinuousAt (fun p : (B × MPt) × MPt =>
        s.alpha p.1.1 i (q (p.1,z)) (fderiv ℂ q (p.1,z) ((0,p.2),0))) (0,v) :=
      ((s.form i (0,q (0,z)) ⟨s.zero,m⟩).continuousAt.comp (g := fun u : B × Y => s.alpha u.1 i u.2)
        (f := fun p : (B × MPt) × MPt => (p.1.1,q (p.1,z))) c).clm_apply
        ((j.2.fderiv.continuousAt.comp (g := fderiv ℂ q) (f := fun p : (B × MPt) × MPt => (p.1,z)) em).clm_apply
          ((continuousAt_const.prodMk continuousAt_snd).prodMk continuousAt_const))
    have nk : s.alpha 0 i (q (0,z)) (fderiv ℂ q (0,z) ((0,v),0)) ≠ 0 :=
      fun he => k ((contactFormula s Q j v).trans he)
    filter_upwards [em.tendsto.eventually j.1, continuousAt_fst.tendsto.eventually read,
      ct.eventually (eventually_ne_nhds nk)] with p hp hrd kn
    refine ⟨a,b,z,i,hp,?_⟩
    rw [contactFormula s Q (hrd a b z i hp)]
    exact kn
  filter_upwards [ok] with t ht
  intro v hv
  by_contra h
  let u := (‖v‖ : ℂ)⁻¹ • v
  have mem : u ∈ sphere (0 : MPt) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  obtain ⟨a,b,z,i,vis,ne⟩ := ht u mem
  have zero := hv a b z i vis
  unfold skyKod at zero ne
  apply ne
  change s.alpha t.1 i _ (fderiv ℂ (fun y => atlasCoord (s.phi t.1) (Q (t.1,y) a b z) i) t.2 u) = 0
  unfold u
  rw [map_smul,map_smul,zero,smul_zero]

theorem S_h_3_relative_embedding_v4_v2 : T_h_3_relative_embedding_v4 := by
  intro B ι _ _ _ s Q zero read hc hi
  have base : ∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V :=
    (continuous_fst.tendsto (0 : B × MPt)) (s.op.mem_nhds s.zero)
  have inj := injectiveNear s Q read (fun v hv => hi v
    (fun a b z j h => hv a b z j (by rwa [zero])))
  let i (a b : Bool) (z : Z) := (s.sky a b z).1
  have init (a b : Bool) (z : Z) : s.HolAt Q a b 0 z (i a b z) := by
    apply read.self_of_nhds
    rw [zero]
    exact (s.compatible a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  have start (a b : Bool) (z : Z) :
      (∃ U ∈ 𝓝 ((0 : B × MPt),z), InjOn (fun u : Pt B => (u.1,coord s Q a b (i a b z) u)) U) ∧
      ∀ᶠ u in 𝓝 ((0 : B × MPt),z),
        Function.Injective (fderiv ℂ (fun w => coord s Q a b (i a b z) (u.1,w)) u.2) := by
    have vis : AtlasInChart (s.O 0) (s.sky a b z) (i a b z) := by
      rw [← zero]; exact (init a b z).1.self_of_nhds
    apply localRanks (coord s Q a b (i a b z)) (0,z) (init a b z).2
    change Function.Injective (fderiv ℂ (fun u => atlasCoord (s.phi 0) (Q 0 a b u) (i a b z)) z)
    rw [zero]; exact s.embedded.2 _ _ _ _ vis
  have compactK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have localPair : ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ a b c d, ∀ p ∈ K ×ˢ K,
      AtlasSame (s.O t.1) (s.phi t.1) (Q t a b p.1) (Q t c d p.2) → P1P1Same a b p.1 c d p.2 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
    apply tube (compactK.prod compactK)
    intro p _
    exact injectiveNearPair s Q zero (base.and hc) a b c d p.1 p.2
      (init a b p.1) (init c d p.2) (start a b p.1).1
  have ranks : ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ a b, ∀ z ∈ K,
      ∃ j, AtlasInChart (s.O t.1) (Q t a b z) j ∧
        Function.Injective (fderiv ℂ (fun w => coord s Q a b j (t,w)) z) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    apply tube compactK
    intro z _
    filter_upwards [(init a b z).1, (start a b z).2] with u h k
    exact ⟨_,h,k⟩
  filter_upwards [localPair,ranks,read,hc,base,inj] with t pair rk rd ct bt kt
  refine ⟨⟨?_,?_⟩,kt⟩
  · intro a b z a' b' w same
    obtain ⟨c,d,u,mu,eu⟩ := bounded a b z
    obtain ⟨c',d',v,mv,ev⟩ := bounded a' b' w
    have hu := ct c d u a b z ⟨h3LocalSame_symm eu.1,h3LocalSame_symm eu.2⟩
    have hv := ct a' b' w c' d' v ev
    have tr {p q r : ι × Y} (x : AtlasSame (s.O t.1) (s.phi t.1) p q)
        (y : AtlasSame (s.O t.1) (s.phi t.1) q r) :
        AtlasSame (s.O t.1) (s.phi t.1) p r := by
      have h := (s.atlas t.1 bt).2.2.2.2.2.2.1 p.1 q.1 r.1 _ x.1 (by rw [x.2]; exact y.1)
      exact ⟨h.1, h.2.symm.trans ((congrArg (s.phi t.1 q.1 r.1) x.2).trans y.2)⟩
    have e := pair c d c' d' (u,v) ⟨mu,mv⟩ (tr hu (tr same hv))
    exact ⟨h3LocalSame_trans eu.1 (h3LocalSame_trans e.1 (h3LocalSame_symm ev.1)),
      h3LocalSame_trans eu.2 (h3LocalSame_trans e.2 (h3LocalSame_symm ev.2))⟩
  · intro a b z j h
    obtain ⟨c,d,w,m,e⟩ := bounded a b z
    obtain ⟨l,hl,injw⟩ := rk c d w m
    exact angularRank s Q bt ct ⟨h3LocalSame_symm e.1,h3LocalSame_symm e.2⟩
      (rd c d w l hl) (rd a b z j h) injw

end ProjectiveTwistorEinsteinGerms.Cards
