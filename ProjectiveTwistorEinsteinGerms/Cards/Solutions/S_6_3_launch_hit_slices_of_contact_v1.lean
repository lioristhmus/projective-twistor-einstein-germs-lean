module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_hit_slices_of_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_launch_fresh_optics_to_fresh
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem atlasCoord_eq_of_cocycle {O : K5Chart → K5Chart → Set P9Pt}
    {φ : K5Chart → K5Chart → P9Pt → P9Pt}
    (hcoc : ∀ i j l, ∀ x ∈ O i j, φ i j x ∈ O j l → x ∈ O i l ∧ φ j l (φ i j x) = φ i l x)
    (p : K5Chart × P9Pt) (i j : K5Chart) (z : P9Pt) (hz : z ∈ O i j)
    (hin : AtlasInChart O p i) (hcoord : atlasCoord φ p i = z) :
    atlasCoord φ p j = φ i j z := by
  unfold atlasCoord at hcoord ⊢
  have h := hcoc p.1 i j p.2 hin (by rw [hcoord]; exact hz)
  rw [← h.2, hcoord]

/-- The stored hit map of the fresh optics is the stored contact transition. -/
private theorem storedHit_eq_contact_of_fresh {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField}
    (hG : IsStoredRayGeometry D Y S) (hFr : IsFreshStoredOptics P D Y S g)
    (i j : K5Chart) (q : Fin 5) (z : P9Pt) (hz : z ∈ S.2.1 i j) :
    Y (.hit i j q) z = Y (.contact i j q) z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -, hrel⟩ := hG
  obtain ⟨-, -, -, -, -, -, hcoc, -⟩ := hAtlas
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTSG, hτ, -, -, -, -, -, -, hhit, -⟩ :=
    hFr i j z hz
  obtain ⟨-, -, -, -, -, -, hall⟩ := hTSG
  obtain ⟨hin, hcoord, -⟩ := hall _ hτ
  have hj := atlasCoord_eq_of_cocycle hcoc _ i j z hz hin hcoord
  rw [hhit q, hj, (hrel i j z hz).1]
  rfl

private theorem eventually_eq_slices_of_analytic {f g : ℂ × P9Pt → ℂ} {x : P9Pt}
    (hf : AnalyticAt ℂ f (0, x)) (hg : AnalyticAt ℂ g (0, x))
    (h : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 x, f (ε, y) = g (ε, y)) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℂ), f (ε, y) = g (ε, y) := by
  obtain ⟨r, hr, hfg⟩ :=
    Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr hδ)] with ε hε
  have hε' : dist ε 0 < min r δ := Metric.mem_ball.mp hε
  have hεr : dist ε 0 < r := lt_of_lt_of_le hε' (min_le_left _ _)
  have hεδ : dist ε 0 < δ := lt_of_lt_of_le hε' (min_le_right _ _)
  have hslice : ∀ φ : ℂ × P9Pt → ℂ, (∀ z : ℂ × P9Pt, dist z (0, x) < r → AnalyticAt ℂ φ z) →
      AnalyticOnNhd ℂ (fun y' => φ (ε, y')) (Metric.ball x r) := by
    intro φ hφ y' hy'
    have hz : dist (ε, y') ((0 : ℂ), x) < r := by
      rw [Prod.dist_eq]
      exact max_lt hεr (Metric.mem_ball.mp hy')
    exact AnalyticAt.comp (g := φ) (f := fun y'' : P9Pt => (ε, y'')) (hφ _ hz)
      (analyticAt_const.prod analyticAt_id)
  have hEq := (hslice f (fun z hz => (hfg hz).1)).eqOn_of_preconnected_of_eventuallyEq
    (hslice g (fun z hz => (hfg hz).2)) (convex_ball x r).isPreconnected
    (Metric.mem_ball_self hr) (hh hεδ)
  exact hEq hy

private theorem analyticAt_slice_of_componentAnalyticOn {k : ℕ}
    {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set P9Pt}
    {Yc : GenerationParam k → ℂ → P9Pt → ℂ}
    (h : componentAnalyticOn (E := P9Pt) base Tc parent Yc) {p : GenerationParam k}
    (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : P9Pt} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => Yc p e.1 e.2) (0, x) := by
  have h1 : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × P9Pt => Yc v.1 v.2.1 v.2.2)
      (p, (0 : ℂ), x) :=
    h (p, (0 : ℂ), x) (Set.mk_mem_prod hp (Set.mk_mem_prod (Metric.mem_closedBall_self hTc) hx))
  exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × P9Pt => Yc v.1 v.2.1 v.2.2)
    (f := fun e : ℂ × P9Pt => (p, e)) h1 (analyticAt_const.prod analyticAt_id)

private theorem geometry_overlap_open {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hG : IsStoredRayGeometry D Y S) (i j : K5Chart) :
    IsOpen (S.2.1 i j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  exact (hAtlas.2.1 i j).1

private theorem central_overlap_mem {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hdr : 1 < D.directionRadius) (hC : IsActualCentralStorage D Y S)
    (i j : K5Chart) (x : P9Pt) (hx : CompactModelSkyOverlap i j x) : x ∈ S.2.1 i j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, hov⟩ := hC
  obtain ⟨⟨hs, h2, h4⟩, hov', ⟨hs', h2', h4'⟩⟩ := hx
  have hm : ModelSkyOverlap D i j x := by
    unfold ModelSkyOverlap ModelSkyIn
    exact ⟨⟨hs, h2.trans_lt hdr, h4.trans_lt hdr⟩, hov',
      ⟨hs', h2'.trans_lt hdr, h4'.trans_lt hdr⟩⟩
  exact (hov i j x hm).1

/-- One side: if, for all amplitudes near zero, the stored geometry, the fresh optics and
the central storage hold, then `.hit` and `.contact` agree as joint germs at each point of
the compact overlap core. -/
private theorem hit_contact_side {P : GenerationPresentation} {D : GenerationDomains}
    {Yf : ℂ → StoredRayTuple ℂ} (hdr : 1 < D.directionRadius)
    (hEv : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (S : RayTuple K5Chart) (g : MetricField),
      IsStoredRayGeometry D (Yf ε) S ∧ IsFreshStoredOptics P D (Yf ε) S g ∧
        IsActualCentralStorage D (Yf ε) S)
    (i j : K5Chart) (q : Fin 5) (x : P9Pt) (hx : CompactModelSkyOverlap i j x)
    (hanH : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.hit i j q) e.2) (0, x))
    (hanC : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.contact i j q) e.2) (0, x)) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℂ), Yf ε (.hit i j q) y = Yf ε (.contact i j q) y := by
  refine eventually_eq_slices_of_analytic (f := fun e : ℂ × P9Pt => Yf e.1 (.hit i j q) e.2)
    (g := fun e : ℂ × P9Pt => Yf e.1 (.contact i j q) e.2) hanH hanC ?_
  filter_upwards [hEv] with ε hε
  obtain ⟨S, g, hG, hFr, hC⟩ := hε
  filter_upwards [(geometry_overlap_open hG i j).mem_nhds (central_overlap_mem hdr hC i j x hx)]
    with y hy
  exact storedHit_eq_contact_of_fresh hG hFr i j q y hy

private theorem jetTrunc_congr_of_eventually (N : ℕ) {f g : ℂ → ℂ}
    (h : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε = g ε) : jetTrunc N f = jetTrunc N g := by
  have hfg : f =ᶠ[𝓝 (0 : ℂ)] g := h
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold ampTaylorCoeff
  rw [hfg.iteratedDeriv_eq n]

/-- Group 5, component `.hit`: for the successor normalizations, the germ comparison of the
stored contact transitions gives that of the stored hit maps. -/
private theorem launchHitSlicesOfContact (toFresh : T_6_2_launch_fresh_optics_to_fresh) {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (hContact : ∀ (i j : K5Chart) (q : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.contact i j q) →
      F.X N p (.contact i j q) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j q) y))
    (i j : K5Chart) (q : Fin 5) (x : P9Pt) (hx : x ∈ StoredSkyCore (.hit i j q)) :
    F.X N p (.hit i j q) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.hit i j q) y) := by
  have hxS : CompactModelSkyOverlap i j x := hx
  have hxC : x ∈ StoredSkyCore (.contact i j q) := hxS
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  -- finite side
  obtain ⟨-, hJoint, hFp⟩ := hF
  obtain ⟨hbuf, -, L, _, normalized, Y, -, -, -, -, -, hanal, hev, -, hX⟩ := hFp N p hpF
  obtain ⟨-, hdr, -, -, -, -, -, -, _, -, hm⟩ := hbuf
  have hcoreF : ∀ s : StoredRayComponent, ∀ y, (p, y) ∈ F.nearby ×ˢ StoredSkyCore s →
      y ∈ (F.domain N p).core s := fun s y hy =>
    ((hJoint N s).2.2 (p, y) ((hJoint N s).2.1 hy)).2
  have hxH : x ∈ (F.domain N p).core (.hit i j q) :=
    hcoreF (.hit i j q) x (Set.mk_mem_prod hpF hx)
  have hxCo : x ∈ (F.domain N p).core (.contact i j q) :=
    hcoreF (.contact i j q) x (Set.mk_mem_prod hpF hxC)
  have hanH : AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.hit i j q) e.2) (0, x) :=
    analyticAt_slice_of_componentAnalyticOn (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.hit i j q)) (Yc := fun _ ε => Y ε (.hit i j q))
      (hanal (.hit i j q)) (p := 0) (Set.mem_univ _) le_rfl ((hm _).2.2.1 hxH)
  have hanC : AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.contact i j q) e.2) (0, x) :=
    analyticAt_slice_of_componentAnalyticOn (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.contact i j q)) (Yc := fun _ ε => Y ε (.contact i j q))
      (hanal (.contact i j q)) (p := 0) (Set.mem_univ _) le_rfl ((hm _).2.2.1 hxCo)
  have hEvF : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (S : RayTuple K5Chart) (g : MetricField),
      IsStoredRayGeometry (F.domain N p) (Y ε) S ∧
        IsFreshStoredOptics P (F.domain N p) (Y ε) S g ∧
        IsActualCentralStorage (F.domain N p) (Y ε) S := by
    filter_upwards [hev] with ε hε
    obtain ⟨-, -, -, hG, hFr, hC, -⟩ := hε
    exact ⟨normalized ε, L.metric ε, hG, toFresh hFr, hC⟩
  have finSide := hit_contact_side hdr hEvF i j q x hxS hanH hanC
  have hXH : ∀ᶠ y in 𝓝 x, F.X N p (.hit i j q) y = jetTrunc N (fun ε => Y ε (.hit i j q) y) := by
    filter_upwards [((hm _).2.1).mem_nhds hxH] with y hy
    exact hX _ y hy
  have hXC : ∀ᶠ y in 𝓝 x,
      F.X N p (.contact i j q) y = jetTrunc N (fun ε => Y ε (.contact i j q) y) := by
    filter_upwards [((hm _).2.1).mem_nhds hxCo] with y hy
    exact hX _ y hy
  -- analytic side
  obtain ⟨-, hBbuf, hTc, -, hcoreB, hanB, -, -, hper⟩ := hB
  obtain ⟨-, hdrB, -, -, -, -, -, -, _, -, hmB⟩ := hBbuf
  have hxHB : x ∈ B.D.core (.hit i j q) := hcoreB _ hx
  have hxCB : x ∈ B.D.core (.contact i j q) := hcoreB _ hxC
  have hTc0 : 0 ≤ B.Tc := le_of_lt (lt_trans zero_lt_one hTc)
  have hanHB : AnalyticAt ℂ (fun e : ℂ × P9Pt => B.Y p e.1 (.hit i j q) e.2) (0, x) :=
    analyticAt_slice_of_componentAnalyticOn (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.hit i j q)) (Yc := fun p' ε => B.Y p' ε (.hit i j q))
      (hanB (.hit i j q)) hpB hTc0 ((hmB _).2.2.1 hxHB)
  have hanCB : AnalyticAt ℂ (fun e : ℂ × P9Pt => B.Y p e.1 (.contact i j q) e.2) (0, x) :=
    analyticAt_slice_of_componentAnalyticOn (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.contact i j q)) (Yc := fun p' ε => B.Y p' ε (.contact i j q))
      (hanB (.contact i j q)) hpB hTc0 ((hmB _).2.2.1 hxCB)
  have hEvB : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (S : RayTuple K5Chart) (g : MetricField),
      IsStoredRayGeometry B.D (B.Y p ε) S ∧ IsFreshStoredOptics P B.D (B.Y p ε) S g ∧
        IsActualCentralStorage B.D (B.Y p ε) S := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (lt_trans zero_lt_one hTc)] with ε hε
    obtain ⟨-, -, -, -, hG, -, hC, hFr, -⟩ := hper p hpB ε hε
    exact ⟨B.ray p ε, W.metric p ε, hG, toFresh hFr, hC⟩
  have anaSide := hit_contact_side hdrB hEvB i j q x hxS hanHB hanCB
  filter_upwards [finSide, anaSide, hXH, hXC, hContact i j q x hxC] with y h1 h2 h3 h4 h5
  exact h3.trans ((jetTrunc_congr_of_eventually N h1).trans (h4.symm.trans
    (h5.trans (jetTrunc_congr_of_eventually N (h2.mono fun ε hε => hε.symm)))))

/-- The card `T_6_3_launch_hit_slices_of_contact`. -/
theorem S_6_3_launch_hit_slices_of_contact_v1
    (h1 : T_6_2_launch_fresh_optics_to_fresh) :
    T_6_3_launch_hit_slices_of_contact := by
  unfold T_6_3_launch_hit_slices_of_contact
  intro k P a E F W B hF hB N p hp hContact i j q x hx
  exact @launchHitSlicesOfContact h1 k P a E F W B hF hB N p hp hContact i j q x hx

end ProjectiveTwistorEinsteinGerms.Cards
