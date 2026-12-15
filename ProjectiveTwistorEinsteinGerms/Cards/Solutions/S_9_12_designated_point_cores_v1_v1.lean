module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_designated_point_cores_v1
import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

variable {k n : ℕ} {Z E U J : Type} {D : ConditionedDiagramData k Z E U J}

private theorem graphSnoc {u v w : Z} (p : H1PassiveParameterV1 k)
    (path : DiagramPath D.src D.tgt u v) (s : DiagramStep D.src D.tgt v w)
    (x : Fin (D.dim u) → ℂ) :
    pathEval D p.1 p.2 (thm912GraphSnocV1 path s) x =
      stepEval D p.1 p.2 s (pathEval D p.1 p.2 path x) := by
  induction path with
  | nil => rfl
  | cons a tail ih =>
    rw [thm912GraphSnocV1, pathEval, pathEval]
    exact ih s _

private theorem graphZero (t : Thm912DiagramTraceV1 D n) (y : H1PassivePointV1 k) :
    thm912GraphReadV1 t 0 y = y.2 := by
  exact (t.read 0).apply_symm_apply _

private theorem graphSucc (t : Thm912DiagramTraceV1 D n) (i : Fin n) (y : H1PassivePointV1 k) :
    thm912GraphReadV1 t i.succ y =
      t.read i.succ (stepEval D y.1.1 y.1.2 (t.step i)
        ((t.read i.castSucc).symm (thm912GraphReadV1 t i.castSucc y))) := by
  unfold thm912GraphReadV1
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact congrArg (t.read i.succ)
    (graphSnoc (D := D) y.1 (thm912GraphPrefixV1 t i.castSucc) (t.step i) _)

private theorem graphJets {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f g : A → MPt} {x : A} (hg : AnalyticAt ℂ g x) (he : f =ᶠ[𝓝 x] g) :
    ∀ N, h5JetEq N x f g :=
  fun _ => ⟨hg.congr he.symm, hg,
    fun j _ => (Filter.EventuallyEq.iteratedFDeriv ℂ he j).eq_of_nhds⟩

/- Transfer germs of individual steps along the actual prefix graph.
The product coordinate includes all parameters and the amplitude. -/
private theorem graphChart (t : Thm912DiagramTraceV1 D n) (y : H1PassivePointV1 k)
    (ha : ∀ i, AnalyticAt ℂ (thm912GraphReadV1 t i) y) :
    ∀ i, Thm912GraphChartV1 t i y := by
  intro i
  refine ⟨ha i, ?_⟩
  intro f hf
  apply graphJets (ha i)
  induction i using Fin.induction with
  | zero => exact Eventually.of_forall fun u => (graphZero t u).symm
  | succ l ih =>
    have hc : ContinuousAt (fun u => (u.1, thm912GraphReadV1 t l.castSucc u)) y :=
      continuousAt_fst.prodMk (ha l.castSucc).continuousAt
    filter_upwards [ih, hc.eventually (hf l)] with u hu hv
    change f l (u.1, j6ePathBase (fun j x => f j (u.1,x)) l.castSucc u.2) = _
    rw [hu, graphSucc]
    exact hv

private theorem graphInParent (t : Thm912DiagramTraceV1 D n) (i : Fin (n+1)) {x : MPt}
    (hx : x ∈ t.read i '' D.parent (t.u i)) :
    (t.read i).symm x ∈ D.parent (t.u i) := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact hz

private theorem graphPhysical (t : Thm912DiagramTraceV1 D n) (p : H1PassiveParameterV1 k)
    (f : Fin n → MPt → MPt)
    (hf : ∀ i : Fin n, ∀ y ∈ D.parent (t.u i.castSucc),
      f i (t.read i.castSucc y) = t.read i.succ (stepEval D p.1 p.2 (t.step i) y))
    (z : MPt) (hQ : ∀ i, thm912GraphReadV1 t i (p,z) ∈ t.read i '' D.parent (t.u i)) :
    ∀ i, j6ePathBase f i z = thm912GraphReadV1 t i (p,z) := by
  intro i
  induction i using Fin.induction with
  | zero => exact (graphZero t (p,z)).symm
  | succ l ih =>
    change f l (j6ePathBase f l.castSucc z) = _
    rw [ih, graphSucc]
    have h := hf l _ (graphInParent t _ (hQ l.castSucc))
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h

variable [Fintype Z] [Fintype E] [Fintype U] [Fintype J]
  {a : GenerationInput k} {Tin : ℝ} {K : Set (H1PassiveParameterV1 k)}

private theorem graphStep (hD : IsConditionedFiniteDiagram a Tin D)
    {u v : Z} (s : DiagramStep D.src D.tgt u v)
    {p : H1PassiveParameterV1 k} {z : Fin (D.dim u) → ℂ}
    (hp : p ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin) (hz : z ∈ D.parent u) :
    AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × (Fin (D.dim u) → ℂ) =>
      stepEval D y.1.1 y.1.2 s y.2) (p,z) := by
  cases s with
  | fwd e => exact (hD.2.2.1 e).2.1 (p,z) ⟨hp,hz⟩
  | bwd e => exact (hD.2.2.1 e).2.2.1 (p,z) ⟨hp,hz⟩

private theorem graphAnalytic (hD : IsConditionedFiniteDiagram a Tin D)
    (t : Thm912DiagramTraceV1 D n) (y : H1PassivePointV1 k)
    (hp : y.1 ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin)
    (hQ : ∀ i, thm912GraphReadV1 t i y ∈ t.read i '' D.parent (t.u i)) :
    ∀ i, AnalyticAt ℂ (thm912GraphReadV1 t i) y := by
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [show thm912GraphReadV1 t 0 = Prod.snd from funext (graphZero t)]
    exact (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) MPt).analyticAt _
  | succ l ih =>
    have h₁ : AnalyticAt ℂ (@Prod.fst (H1PassiveParameterV1 k) MPt) y :=
      (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) MPt).analyticAt _
    have h₂ : AnalyticAt ℂ (fun x => (t.read l.castSucc).symm
        (thm912GraphReadV1 t l.castSucc x)) y :=
      ((t.read l.castSucc).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp ih
    have hu := (graphStep hD (t.step l) hp (graphInParent t _ (hQ l.castSucc))).comp₂ h₁ h₂
    rw [funext (graphSucc t l)]
    exact ((t.read l.succ).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp hu

/- The suffix after i steps starts at precisely the prefix readout. -/
omit [Fintype Z] [Fintype E] [Fintype U] [Fintype J] in
private theorem graphAtStart (t : Thm912DiagramTraceV1 D n) (p : H1PassiveParameterV1 k) (w : MPt)
    (h0 : PathAdmissibleOn D p.1 p.2 (t.tail 0) ((t.read 0).symm w)) :
    ∀ i, thm912GraphReadV1 t i (p,w) ∈ t.read i '' D.parent (t.u i) := by
  have ht : ∀ i, PathAdmissibleOn D p.1 p.2 (t.tail i)
      ((t.read i).symm (thm912GraphReadV1 t i (p,w))) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [graphZero]
      exact h0
    | succ l ih =>
      rw [t.peel l, PathAdmissibleOn] at ih
      rw [graphSucc, LinearIsometryEquiv.symm_apply_apply]
      exact ih.2
  have head : ∀ {u w : Z} (path : DiagramPath D.src D.tgt u w) (x : Fin (D.dim u) → ℂ),
      PathAdmissibleOn D p.1 p.2 path x → x ∈ D.parent u := by
    intro u w path x hx
    cases path with
    | nil => exact hx
    | cons => exact hx.1
  exact fun i => ⟨_, head _ _ (ht i), (t.read i).apply_symm_apply _⟩

/- The positive-side filter also handles an empty list. -/
private theorem graphCommon {I : Type} [Fintype I] (c : I → ℝ) (hc : ∀ j, 0 < c j) :
    ∃ b > 0, ∀ j, b ≤ c j := by
  have hall : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ j, b ≤ c j := by
    apply Filter.eventually_all.mpr
    intro j
    have h : ∀ᶠ b in 𝓝 (0 : ℝ), b < c j := gt_mem_nhds (hc j)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ hb => hb.le
  have hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  exact (hpos.and hall).exists

/- A single thickening around all prescribed parameter-point pairs.
The last factor is independent of the perturbation of the starting pair. -/
omit [Fintype Z] [Fintype E] [Fintype U] [Fintype J] in
private theorem coreTube {L : Set (H1PassivePointV1 k)} (hL : IsCompact L)
    (g : Fin (n + 1) → H1PassivePointV1 k → MPt)
    (G : Fin (n + 1) → Set (H1PassivePointV1 k))
    (hG : ∀ i, IsOpen (G i))
    (hg : ∀ y ∈ L, ∀ i, ContinuousAt (g i) y)
    (h0 : ∀ y ∈ L, ∀ i, (y.1,g i y) ∈ G i) :
    ∃ b > 0, ∀ y ∈ L, ∀ u ∈ Metric.ball y b,
      ∀ i, ∀ x ∈ Metric.ball (g i u) b, (u.1,x) ∈ G i := by
  let A : Set (H1PassivePointV1 k × MPt) :=
    {z | ∀ i, (z.1.1, g i z.1 + z.2) ∈ G i}
  have hs : L ×ˢ {(0 : MPt)} ⊆ interior A := by
    rintro ⟨y,w⟩ ⟨hy,hw⟩
    change w = 0 at hw
    subst w
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ z in 𝓝 (y,(0 : MPt)), ∀ i, (z.1.1, g i z.1 + z.2) ∈ G i
    apply Filter.eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun z : H1PassivePointV1 k × MPt =>
        (z.1.1, g i z.1 + z.2)) (y,0) :=
      continuousAt_fst.fst.prodMk (((hg y hy i).comp (f := Prod.fst)
        continuousAt_fst).add continuousAt_snd)
    exact hc.preimage_mem_nhds ((hG i).mem_nhds (by simpa using h0 y hy i))
  obtain ⟨b,hb,hsub⟩ := (hL.prod isCompact_singleton
    ).exists_thickening_subset_open isOpen_interior hs
  refine ⟨b,hb,?_⟩
  intro y hy u hu i x hx
  let z := (u,x - g i u)
  have hd : dist z (y,0) < b := by
    apply max_lt (Metric.mem_ball.mp hu)
    change dist (x - g i u) (0 : MPt) < b
    simpa only [dist_zero_right, ← dist_eq_norm] using (Metric.mem_ball.mp hx)
  have hz : z ∈ A := interior_subset (hsub (Metric.mem_thickening_iff.mpr
    ⟨(y,0), ⟨hy,rfl⟩, hd⟩))
  have hh := hz i
  change (u.1, g i u + (x - g i u)) ∈ G i at hh
  rw [add_comm, sub_add_cancel] at hh
  exact hh

/-- Read the supplied maps by induction over each oriented prefix. Use
compactness only after identifying every image in its own target. -/
theorem S_9_12_designated_point_cores_v1_v1 : T_9_12_designated_point_cores_v1 := by
  intro k Z E U J _ _ _ _ a Tin D hD ho Ω V I _ n v t L f hL hA hf X Y K
  let R := fun j => thm912GraphReadV1 (t j)
  let Q := fun j i => (t j).read i '' D.parent ((t j).u i)
  have hQ : ∀ j, ∀ y ∈ L j, ∀ i, R j i y ∈ Q j i :=
    fun j y hy => graphAtStart (t j) y.1 y.2 (hA j y hy).2
  have hR : ∀ j, ∀ y ∈ L j, ∀ i, AnalyticAt ℂ (R j i) y :=
    fun j y hy => graphAnalytic hD (t j) y (hA j y hy).1 (hQ j y hy)
  have he : ∀ j, ∀ y ∈ L j, ∀ i, X j i y = R j i y := fun j y hy =>
    graphPhysical (t j) y.1 (fun l x => f j l (y.1,x))
      (fun i => hf j i y.1 (hA j y hy).1) y.2 (hQ j y hy)
  refine ⟨?_,?_,?_⟩
  · intro w
    apply isCompact_iUnion
    intro j
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    have hc : ContinuousOn (fun y => (y.1, R j i y)) (L j) :=
      fun y hy => (continuousAt_fst.prodMk (hR j y hy i).continuousAt).continuousWithinAt
    exact (hL j).image_of_continuousOn
      (hc.congr fun y hy => Prod.ext rfl (he j y hy i))
  · intro j y hy i
    exact ⟨mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨rfl,mem_image_of_mem (Y j i) hy⟩⟩⟩, he j y hy i⟩
  intro G hG h0
  let W := fun j i => (Ω ×ˢ Q j i) ∩ G j i
  have hW : ∀ j i, IsOpen (W j i) := fun j i =>
    (((ho.prod Metric.isOpen_ball).prod
      (((t j).read i).toHomeomorph.isOpenMap _ (hD.2.1 _).1))).inter (hG j i)
  have hmem : ∀ j, ∀ y ∈ L j, ∀ i, (y.1,R j i y) ∈ W j i := by
    intro j y hy i
    refine ⟨⟨(hA j y hy).1,hQ j y hy i⟩,?_⟩
    rw [← he j y hy i]
    exact h0 j y hy i
  choose c hc ht using fun j => coreTube (hL j) (R j) (W j) (hW j)
    (fun y hy i => (hR j y hy i).continuousAt) (hmem j)
  obtain ⟨b,hb,hle⟩ := graphCommon c hc
  refine ⟨b,hb,?_⟩
  intro j y hy u hu i
  have hw : ∀ z ∈ Metric.ball y b, ∀ l, (z.1,R j l z) ∈ W j l :=
    fun z hz l => ht j y hy z (Metric.ball_subset_ball (hle j) hz) l _
      (Metric.mem_ball_self (hc j))
  have eq : ∀ z ∈ Metric.ball y b, ∀ l, X j l z = R j l z := fun z hz =>
    graphPhysical (t j) z.1 (fun l x => f j l (z.1,x))
      (fun m => hf j m z.1 (hw z hz 0).1.1) z.2 (fun l => (hw z hz l).1.2)
  have ha := graphAnalytic hD (t j) u (hw u hu 0).1.1 (fun l => (hw u hu l).1.2)
  refine ⟨(hw u hu i).1.1, graphChart (t j) u ha i, eq u hu i, graphJets (ha i) ?_,?_⟩
  · exact (Metric.isOpen_ball.eventually_mem hu).mono fun z hz => eq z hz i
  intro x hx
  rw [eq u hu i] at hx
  have h := ht j y hy u (Metric.ball_subset_ball (hle j) hu) i x
    (Metric.ball_subset_ball (hle j) hx)
  exact ⟨h.1.2,h.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
