module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_graph_path_comparison_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_unconditional_arrow_lift_v1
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

private theorem graphOrigin (hD : IsConditionedFiniteDiagram a Tin D)
    (hsub : K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin)
    {u w : Z} {path : DiagramPath D.src D.tgt u w}
    (h : Thm912DiagramOriginV1 D K path) :
    ∀ p ∈ K, PathAdmissibleOn D p.1 p.2 path 0 := by
  cases h with
  | direct h => exact h
  | specified c hc =>
    intro p hp
    exact ((hD.2.2.2.2 c).2.2 p.1 (hsub hp).1 p.2 (hsub hp).2 0 hc).1

/- The suffix after i steps starts at precisely the prefix readout. -/
omit [Fintype Z] [Fintype E] [Fintype U] [Fintype J] in
private theorem graphAtMark (t : Thm912DiagramTraceV1 D n) (p : H1PassiveParameterV1 k)
    (h0 : PathAdmissibleOn D p.1 p.2 (t.tail 0) 0) :
    ∀ i, thm912GraphReadV1 t i (p,0) ∈ t.read i '' D.parent (t.u i) := by
  have ht : ∀ i, PathAdmissibleOn D p.1 p.2 (t.tail i)
      ((t.read i).symm (thm912GraphReadV1 t i (p,0))) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [graphZero, map_zero]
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

/- The two perturbations z and w are independent. Only the values on
the zero slice have to lie in the prescribed open targets. -/
private theorem graphCompact {I : Type} [Finite I] (hK : IsCompact K)
    (g : I → H1PassivePointV1 k → MPt) (U : I → Set (H1PassivePointV1 k))
    (hU : ∀ i, IsOpen (U i))
    (hg : ∀ p ∈ K, ∀ i, ContinuousAt (g i) (p,0))
    (h0 : ∀ p ∈ K, ∀ i, (p, g i (p,0)) ∈ U i) :
    ∃ b > 0, ∀ p ∈ K, ∀ q ∈ Metric.ball p b, ∀ z ∈ Metric.ball (0 : MPt) b,
      ∀ i, ∀ x ∈ Metric.ball (g i (q,z)) b, (q,x) ∈ U i := by
  let A : Set (H1PassivePointV1 k × MPt) :=
    {y | ∀ i, (y.1.1, g i y.1 + y.2) ∈ U i}
  have hs : (K ×ˢ {(0 : MPt)}) ×ˢ {(0 : MPt)} ⊆ interior A := by
    rintro ⟨⟨p,z⟩,w⟩ ⟨⟨hp,hz⟩,hw⟩
    change z = 0 at hz
    change w = 0 at hw
    subst z w
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ y in 𝓝 ((p, (0 : MPt)), (0 : MPt)), ∀ i, (y.1.1, g i y.1 + y.2) ∈ U i
    apply Filter.eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun y : H1PassivePointV1 k × MPt =>
        (y.1.1, g i y.1 + y.2)) ((p,0),0) :=
      continuousAt_fst.fst.prodMk (((hg p hp i).comp (f := Prod.fst)
        continuousAt_fst).add continuousAt_snd)
    exact hc.preimage_mem_nhds ((hU i).mem_nhds (by simpa using h0 p hp i))
  obtain ⟨b,hb,hsub⟩ := ((hK.prod isCompact_singleton).prod isCompact_singleton
    ).exists_thickening_subset_open isOpen_interior hs
  refine ⟨b,hb,?_⟩
  intro p hp q hq z hz i x hx
  let y := ((q,z),x - g i (q,z))
  have hd : dist y ((p,0),0) < b := by
    apply max_lt (max_lt (Metric.mem_ball.mp hq) (Metric.mem_ball.mp hz))
    change dist (x - g i (q,z)) (0 : MPt) < b
    simpa only [dist_zero_right, ← dist_eq_norm] using (Metric.mem_ball.mp hx)
  have hy : y ∈ A := interior_subset
    (hsub (Metric.mem_thickening_iff.mpr ⟨((p,0),0), ⟨⟨hp,rfl⟩,rfl⟩, hd⟩))
  have hh := hy i
  change (q, g i (q,z) + (x - g i (q,z))) ∈ U i at hh
  rw [add_comm, sub_add_cancel] at hh
  exact hh

/- Intersect the two actual targets before using compactness. No
normal or edge radius occurs in this compactness argument. -/
private theorem graphUniform (hD : IsConditionedFiniteDiagram a Tin D)
    (hK : IsCompact K) (hsub : K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin)
    (t : Thm912DiagramTraceV1 D n)
    (G : Fin (n+1) → Set (H1PassivePointV1 k))
    (hG : ∀ i, IsOpen (G i))
    (hΩ : ∀ i, G i ⊆ (a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ (univ : Set MPt))
    (f : K → Fin n → MPt → MPt)
    (h0 : Thm912DiagramOriginV1 D K (t.tail 0))
    (hf : ∀ (p : K) (i : Fin n), ∀ y ∈ D.parent (t.u i.castSucc),
      f p i (t.read i.castSucc y) =
        t.read i.succ (stepEval D p.1.1 p.1.2 (t.step i) y))
    (hmark : ∀ (p : K) i, (p.1, j6ePathBase (f p) i 0) ∈ G i) :
    ∃ b > 0, ∀ p : K, ∀ q ∈ Metric.ball p.1 b, ∀ z ∈ Metric.ball (0 : MPt) b, ∀ i,
      Thm912GraphChartV1 t i (q,z) ∧
        ∀ x ∈ Metric.ball (thm912GraphReadV1 t i (q,z)) b,
          x ∈ t.read i '' D.parent (t.u i) ∧ (q,x) ∈ G i := by
  let Q := fun i => t.read i '' D.parent (t.u i)
  let U := fun i => (Prod.snd ⁻¹' Q i) ∩ G i
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (((t.read i).toHomeomorph.isOpenMap _ (hD.2.1 _).1).preimage continuous_snd).inter (hG i)
  have hQ := fun p hp => graphAtMark t p (graphOrigin hD hsub h0 p hp)
  have hac := fun p hp i => (graphAnalytic hD t (p,0) (hsub hp) (hQ p hp) i).continuousAt
  have hstart : ∀ p ∈ K, ∀ i, (p, thm912GraphReadV1 t i (p,0)) ∈ U i := by
    intro p hp i
    refine ⟨hQ p hp i,?_⟩
    rw [← graphPhysical t p (f ⟨p,hp⟩) (hf ⟨p,hp⟩) 0 (hQ p hp) i]
    exact hmark ⟨p,hp⟩ i
  obtain ⟨b,hb,hu⟩ := graphCompact hK (thm912GraphReadV1 t) U hU hac hstart
  refine ⟨b,hb,?_⟩
  intro p q hq z hz i
  have h := hu p.1 p.2 q hq z hz
  have hc := fun l => h l _ (Metric.mem_ball_self hb)
  have hq' := (hΩ 0 (hc 0).2).1
  exact ⟨graphChart t (q,z) (graphAnalytic hD t (q,z) hq' (fun l => (hc l).1)) i, h i⟩

omit [Fintype Z] [Fintype E] [Fintype U] [Fintype J] in
private theorem graphAgrees (t : Thm912DiagramTraceV1 D n) (p : H1PassiveParameterV1 k)
    (f : Fin n → MPt → MPt)
    (hf : ∀ i : Fin n, ∀ y ∈ D.parent (t.u i.castSucc),
      f i (t.read i.castSucc y) = t.read i.succ (stepEval D p.1 p.2 (t.step i) y))
    {b : ℝ} (h : ∀ z ∈ Metric.ball (0 : MPt) b, ∀ i, Thm912GraphChartV1 t i (p,z) ∧
      thm912GraphReadV1 t i (p,z) ∈ t.read i '' D.parent (t.u i)) :
    ∀ i, Thm912GraphAgreesV1 t i p b (j6ePathBase f i) := by
  have he := fun z hz => graphPhysical t p f hf z (fun i => (h z hz i).2)
  intro i z hz
  refine ⟨he z hz i, graphJets (h z hz i).1.1.curry_right ?_⟩
  exact (Metric.isOpen_ball.eventually_mem hz).mono fun x hx => he x hx i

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

/- As in the proof of J.6's designated path theorem, transport the
target calibration along the actual marked-point equality. Keep the
stronger function equality from the H.4 lift in the conclusion. -/
private theorem graphCast {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂] {m n : ℕ}
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {O1' : IndependentOperatorTuple (Fin m)} {O2' : IndependentOperatorTuple (Fin n)}
    {ref1 : Fin m → ι₁} {ref2 : Fin n → ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {comp : OpPhysicalComparison (Fin m) (Fin n)}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    {x2 : MPt} (hx2 : x2 ∈ W₂) (h0 : comp.affHom.base 0 = x2)
    {γ δ : Type} [fγ : Fintype γ] [fδ : Fintype δ]
    {keep2 : MPt → Fin n → H3ModQ → Prop}
    (hk2 : keep2 = fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b)
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₁) (fun _ => O₁) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₁.modDom 0 i))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₂) (fun _ => O₂) (fun _ => x2)
      (fun _ j q => (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₂.modDom x2 j))
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
    (old1 : γ → Fin m × α₁) (old2 : δ → Fin n × β₂)
    (hAS : h4AnchoredEndpointRootV1 (C := root₁) ref1 Cs)
    (hAT : h4AnchoredEndpointRootV1 (C := oldT₂ x2 hx2) ref2 Ct)
    (hIS : ∀ a, Cs.index (old1 a) = ref1 (N1.index a))
    (hIT : ∀ a, Ct.index (old2 a) = ref2 (N2.index a))
    (hFS : ∀ s, N1.flat s = Cs.flat 0) (hFT : ∀ s, N2.flat s = Ct.flat 0)
    (hSS : h4SameOriginalRootSliceV1 Cs N1 old1) (hST : h4SameOriginalRootSliceV1 Ct N2 old2)
    (hR : IsRootedOpPhysicalComparisonV1 O1' O2' ρ E φ ψ comp N1 (h0.symm ▸ N2)) :
    ∃ (hx1 : comp.affHom.base 0 ∈ W₂) (γ' δ' : Type) (fγ' : Fintype γ') (fδ' : Fintype δ'),
      letI := fγ'; letI := fδ'
      ∃ (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₁) (fun _ => O₁) (fun _ => (0 : MPt))
          (fun _ i q => (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₁.modDom 0 i))
        (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₂) (fun _ => O₂) (fun _ => comp.affHom.base 0)
          (fun _ j q => (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₂.modDom (comp.affHom.base 0) j))
        (N1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => O1') (fun _ => (0 : MPt))
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
        (N2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => O2') (fun _ => comp.affHom.base 0)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (comp.affHom.base 0) b))
        (old1' : γ' → Fin m × α₁) (old2' : δ' → Fin n × β₂),
        h4AnchoredEndpointRootV1 (C := root₁) ref1 Cs' ∧
        h4AnchoredEndpointRootV1 (C := oldT₂ (comp.affHom.base 0) hx1) ref2 Ct' ∧
        (∀ a, Cs'.index (old1' a) = ref1 (N1'.index a)) ∧
        (∀ a, Ct'.index (old2' a) = ref2 (N2'.index a)) ∧
        (∀ s, N1'.flat s = Cs'.flat 0) ∧ (∀ s, N2'.flat s = Ct'.flat 0) ∧
        h4SameOriginalRootSliceV1 Cs' N1' old1' ∧ h4SameOriginalRootSliceV1 Ct' N2' old2' ∧
        IsRootedOpPhysicalComparisonV1 O1' O2' ρ E φ ψ comp N1' N2' := by
  subst hk2
  subst h0
  exact ⟨hx2, γ, δ, fγ, fδ, Cs, Ct, N1, N2, old1, old2,
    hAS, hAT, hIS, hIT, hFS, hFT, hSS, hST, hR⟩

private theorem graphBetaNear {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {B : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can B)
    (W : Set MPt) (hW : IsOpen W ∧ 0 ∈ W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b > 0, Metric.ball (0 : MPt) b ⊆ W ∧ MapsTo (Can Λ B.gE B.hgE).ψ_can
      (Metric.ball (0 : MPt) b) (Metric.ball (0 : Point) δ) := by
  have hT := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hm := hT.2.2.2.2.2.2.2.1.1
  have ht := hm.2.2.2.2.2.1.continuousAt.tendsto
  rw [hm.2.2.2.2.2.2.1] at ht
  have hn : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W ∧
      (Can Λ B.gE B.hgE).ψ_can x ∈ Metric.ball (0 : Point) δ :=
    (hW.1.eventually_mem hW.2).and (ht.eventually (Metric.ball_mem_nhds _ hδ))
  obtain ⟨b,hb,hs⟩ := Metric.eventually_nhds_iff.mp hn
  exact ⟨b,hb,fun _ hx => (hs hx).1,fun _ hx => (hs hx).2⟩

set_option maxHeartbeats 500000 in
private theorem graphExactLift (hLift : T_h_4c2c_unconditional_arrow_lift_v1)
    {Λ : ℂ} {ι₁ α₁ ι₂ β₂ α₂ : Type} [Fintype α₁] [Fintype β₂] [Fintype α₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    {Can : J6eCanonicalModelAssignment} {B : J6eObjectBetaEntry Λ O₂ root₂ Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O₂ root₂ Can B)
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    {h : CalibratedAffineHom ι₁ ι₂} {s : FullSpinGroup.Spin}
    (hp : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁)
      (opToCalibratedAffine O₂) ρ E φ ψ h s)
    (hxW : h.base 0 ∈ W₂ ∧ h.base 0 ∈ B.data.W_beta) :
    ∃ d : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂,
      J6ePathLiftOf h s d ∧ d.1.2.2.2.2.2.2.2.2.affHom.base = h.base := by
  have hT := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨f_O, hf1, hf2⟩ := hT.2.2.2.1
  have hMov := hT.2.2.2.2.1 _ hxW.2
  have hL := hLift O₁ O₂ ρ E φ ψ h s root₁ (oldT₂ (h.base 0) hxW.1)
    hO₁ hO₂ hp hMov.1 hMov.2.1
    ⟨B.data.W_beta, f_O, hT.1.mem_nhds hxW.2, hT.1, hf1, hf2⟩
  rcases hL with
    ⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp, γ, δ, fγ, fδ,
      Cs, Ct, N1, N2, old1, old2, hc0,
      hO1', hO2', hr1, hr2, hSky', hNear', hfB, hfV, hfF, hfC, htB, htV, htI, htC, hCov,
      hBase, hSpin, hGerm, hAS, hAT, hIS, hIT, hFS, hFT, hSS, hST, hRoot⟩
  have hRoots := graphCast (oldT₂ := oldT₂) (fγ := fγ) (fδ := fδ) hxW.1 hc0 rfl Cs Ct N1 N2 old1 old2
    hAS hAT hIS hIT hFS hFT hSS hST hRoot
  exact ⟨⟨⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp⟩,
      hO1', hO2', hr1, hr2, hc0.symm ▸ hSky', hc0.symm ▸ hNear',
      hfB, hfV, hfF, hfC, htB, htV, htI, htC, hc0.symm ▸ hCov,
      ⟨h, hSpin.symm ▸ hp, hc0.symm, hSpin.symm ▸ hGerm⟩, hRoots⟩,
    ⟨Eventually.of_forall (congrFun hBase), hSpin, hGerm⟩, hBase⟩

/- Work with the two thresholds as real numbers. Avoid reducing the
full comparison assignments during substitution of the base map. -/
private theorem graphWindow {φ ψ f g : MPt → MPt} {W V : Set MPt} {a b : ℝ}
    (h : ∀ x, ψ x ∈ Metric.ball 0 b → φ (ψ x) = x → x ∈ W ∧ x ∈ V)
    (he : f = g) (hp : φ (ψ (f 0)) = f 0)
    (hx : ψ (g 0) ∈ Metric.ball 0 (min a b)) : f 0 ∈ W := by
  subst g
  exact (h _ (Metric.ball_subset_ball (min_le_right _ _) hx) hp).1

omit [Fintype Z] [Fintype E] [Fintype U] [Fintype J] in
private theorem graphTransfer {t : Thm912DiagramTraceV1 D n} {i : Fin (n+1)}
    {p : H1PassiveParameterV1 k} {b : ℝ} {f g : MPt → MPt}
    (he : f = g) (ha : Thm912GraphAgreesV1 t i p b g) : Thm912GraphAgreesV1 t i p b f :=
  he.symm ▸ ha

set_option maxHeartbeats 1200000 in
/-- Use the pointwise windows for the rooted comparisons at the actual
marks. The independent graph argument gives a common point-coordinate
domain for precisely their base maps, without restricting K. -/
theorem S_9_12_graph_path_comparison_v1_projective_v1_v1
    (lift : T_h_4c2c_unconditional_arrow_lift_v1) : T_9_12_graph_path_comparison_v1_projective_v1 := by
  intro Can β hAll retained k V _ ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G sites F K Λ hL O C
  have fibres := fun p : K => retained (Λ p) (V := V) (k := fun _ => k)
    (ι := ι) (α := α) (γ := γ) (V₀ := V₀) (E := E₀) (U := U₀) (C₀ := C₀)
    (a := fun _ => a) (Tin := fun _ => Tin) (R := fun _ => R) (D := D₀)
    (L := L) (G := G) (sites := sites) F (fun _ => p.1) (fun _ => p.2) (hL p)
  let hO := fun p : K => (fibres p).choose
  let W := fun p : K => (fibres p).choose_spec.choose
  have hw := fun p : K => (fibres p).choose_spec.choose_spec
  refine ⟨hO, W, fun p => (hw p).1,
    ⟨fun p => (hw p).2.1.choose, fun p => (hw p).2.1.choose_spec⟩, ?_⟩
  intro root hroot B M r Y edge
  have rooted := fun p : K => (hw p).2.2 (root p) (hroot p)
  let δ₀ := fun p : K => (rooted p).choose
  let old := fun p : K => (rooted p).choose_spec.choose
  have usePath := fun p : K => (rooted p).choose_spec.choose_spec
  have valid := fun (p : K) v => hAll.1.2.2 (Λ p) (O p v) (root p v) (hO p v)
  have win := fun (p : K) v => hAll.2.2.1 (Λ p) (O p v) (root p v) (hO p v)
  let δ := fun (p : K) v => min (δ₀ p v) (win p v).choose
  refine ⟨δ,old,?_,?_⟩
  · intro p v
    have ho := (usePath p).1 v
    have hd : 0 < δ p v := lt_min ho.1 (win p v).choose_spec.1
    exact ⟨hd, (min_le_left _ _).trans ho.2.1, ho.2.2.1, ho.2.2.2.1,
      graphBetaNear (valid p v) _ ((hw p).1 v) hd⟩
  intro Z E U J _ _ _ _ D hD I _ n v t h A X Q P h0 hphys hread hedge hsite
  have hpath : ∀ j, ∃ c > 0, ∀ p : K, ∀ q ∈ Metric.ball p.1 c,
      ∀ z ∈ Metric.ball (0 : MPt) c, ∀ i,
        Thm912GraphChartV1 (t j) i (q,z) ∧
        ∀ x ∈ Metric.ball (thm912GraphReadV1 (t j) i (q,z)) c,
          x ∈ Q j i ∧ (q,x) ∈ (F (v j i)).pointParent := by
    intro j
    let F₀ := F (v j 0)
    have hK : IsCompact K := F₀.parameter_compact.prod (isCompact_closedBall _ _)
    have hsub : K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin := by
      intro p hp
      exact ⟨F₀.parameter_retained hp.1, Metric.closedBall_subset_ball F₀.amplitude_upper hp.2⟩
    apply graphUniform hD hK hsub (t j) (fun i => (F (v j i)).pointParent)
      (fun i => (F (v j i)).pointParent_open) (fun i => (F (v j i)).pointParent_subset)
      (fun p i => (h p j i).base) (h0 j) (fun p => hread p j)
    intro p i
    rcases (hsite p j i).1 with hwx | hs
    · exact (((usePath p).1 (v j i)).2.2.2.1 _ (Or.inl hwx)).1
    exact (F (v j i)).pointCore_subset hs.1
  choose c hc hall using hpath
  obtain ⟨b,hb,hle⟩ := graphCommon c hc
  refine ⟨b,hb,?_⟩
  intro p j
  have hball : ∀ q ∈ Metric.ball p.1 b, ∀ z ∈ Metric.ball (0 : MPt) b, ∀ i,
      Thm912GraphChartV1 (t j) i (q,z) ∧
      ∀ x ∈ Metric.ball (thm912GraphReadV1 (t j) i (q,z)) b,
        x ∈ Q j i ∧ (q,x) ∈ (F (v j i)).pointParent := by
    intro q hq z hz i
    have h' := hall j p q (Metric.ball_subset_ball (hle j) hq)
      z (Metric.ball_subset_ball (hle j) hz) i
    exact ⟨h'.1, fun x hx => h'.2 x (Metric.ball_subset_ball (hle j) hx)⟩
  have he : ∀ i, Thm912GraphAgreesV1 (t j) i p.1 b (X p j i) := by
    apply graphAgrees (t j) p.1 (fun i => (h p j i).base) (hread p j)
    intro z hz i
    have hh := hball _ (Metric.mem_ball_self hb) z hz i
    exact ⟨hh.1, (hh.2 _ (Metric.mem_ball_self hb)).1⟩
  obtain ⟨H,S,hcomp,hlift,_⟩ :=
    (usePath p).2.2 (n j) (v j) (h p j) (A p j) (hphys p j)
      (fun i => Metric.mem_nhds_iff.mp (hedge p j i))
      (fun i => ⟨(hsite p j i).1, Metric.ball_subset_ball (min_le_left _ _) (hsite p j i).2⟩)
  refine ⟨hball,he,H,S,hcomp,?_⟩
  intro i u w N
  have eqH : (H i).base = X p j i := (hcomp.2.2.1 i).1
  have ha : Thm912GraphAgreesV1 (t j) i p.1 b (H i).base := graphTransfer eqH (he i)
  have hp := (hcomp.2.2.1 i).2
  have hnorm := (hlift i).2
  have hx := graphWindow (a := δ₀ p w) (win p w).choose_spec.2.2.1
    eqH hp.2.2.1 (hsite p j i).2
  obtain ⟨d,hd,hbase⟩ := graphExactLift lift (root₁ := root p u) (oldT₂ := old p w)
    (valid p w) (hO p u) (hO p w) hp ⟨hnorm.2.choose,hx⟩
  exact ⟨(hlift i).1, hnorm, ha, d, hd, hbase, graphTransfer hbase ha⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
