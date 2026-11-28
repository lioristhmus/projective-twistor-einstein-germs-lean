module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp3_launch_optical_inv_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_inv
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tp3i_analyticAt_slice {k : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Yc : GenerationParam k → ℂ → E → ℂ}
    (h : componentAnalyticOn base Tc parent Yc) {p : GenerationParam k}
    (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun e : ℂ × E => Yc p e.1 e.2) (0, x) := by
  have h1 : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
      (p, (0 : ℂ), x) :=
    h (p, (0 : ℂ), x) (Set.mk_mem_prod hp (Set.mk_mem_prod (Metric.mem_closedBall_self hTc) hx))
  exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
    (f := fun e : ℂ × E => (p, e)) h1 (analyticAt_const.prod analyticAt_id)

private theorem tp3i_jetTrunc_congr (N : ℕ) {f g : ℂ → ℂ}
    (h : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε = g ε) : jetTrunc N f = jetTrunc N g := by
  have hfg : f =ᶠ[𝓝 (0 : ℂ)] g := h
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold ampTaylorCoeff
  rw [hfg.iteratedDeriv_eq n]

private theorem tp3i_overlap_open {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hG : IsStoredRayGeometry D Y S) (i j : K5Chart) :
    IsOpen (S.2.1 i j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  exact (hAtlas.2.1 i j).1

private theorem tp3i_geom_inv {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hG : IsStoredRayGeometry D Y S) {i j : K5Chart} {z : P9Pt}
    (hz : z ∈ S.2.1 i j) :
    storedOptical Y i j true z = (storedOptical Y i j false z)⁻¹ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, -, -, hrel⟩ := hG
  exact (hrel i j z hz).2.2.2.1

private theorem tp3i_central {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hdr : 1 < D.directionRadius) (hG : IsStoredRayGeometry D Y S)
    (hC : IsActualCentralStorage D Y S) {i j : K5Chart} {x : P9Pt}
    (hx : CompactModelSkyOverlap i j x) :
    x ∈ S.2.1 i j ∧ (storedOptical Y i j false x).det ≠ 0 := by
  have hmo : ModelSkyOverlap D i j x := by
    obtain ⟨⟨hs, h2, h4⟩, hov', ⟨hs', h2', h4'⟩⟩ := hx
    unfold ModelSkyOverlap ModelSkyIn
    exact ⟨⟨hs, h2.trans_lt hdr, h4.trans_lt hdr⟩, hov',
      ⟨hs', h2'.trans_lt hdr, h4'.trans_lt hdr⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, -, -, hrel⟩ := hG
  obtain ⟨-, -, -, -, -, -, hov⟩ := hC
  obtain ⟨hxO, -⟩ := hov i j x hmo
  obtain ⟨-, hc, hmul, -, -, hdet⟩ := hrel i j x hxO
  refine ⟨hxO, ?_⟩
  rw [hdet, hc]
  intro h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

private theorem tp3i_ev_swap {X : Type} [PseudoMetricSpace X] {Φ : ℂ × X → Prop} {x : X}
    (h : ∀ᶠ q in 𝓝 ((0 : ℂ), x), Φ q) : ∀ᶠ y in 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℂ), Φ (ε, y) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with ε hε
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hε) (Metric.mem_ball.mp hy)

private theorem tp3i_eventually_eq_slices {f g : ℂ × P9Pt → ℂ} {x : P9Pt}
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

/-- **One side.** Near a core point, the amplitude jets of the stored inverse optical matrix are
the `A_N`-inverse of the jets of the stored optical matrix. -/
private theorem tp3_opticalInv_jets_side (minv : T_6_jet_trunc_matrix_inv) {D : GenerationDomains}
    {Yf : ℂ → StoredRayTuple ℂ} {Sf : ℂ → RayTuple K5Chart} (hdr : 1 < D.directionRadius)
    (hev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsStoredRayGeometry D (Yf ε) (Sf ε) ∧ IsActualCentralStorage D (Yf ε) (Sf ε))
    (i j : K5Chart) (x : P9Pt) (hx : CompactModelSkyOverlap i j x)
    (aF : ∀ a b, AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.optical i j false a b) e.2)
      ((0 : ℂ), x))
    (aT : ∀ a b, AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.optical i j true a b) e.2)
      ((0 : ℂ), x)) (N : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ a b, jetTrunc N (fun ε => Yf ε (.optical i j true a b) y) =
      (Matrix.of fun a' b' => jetTrunc N (fun ε => Yf ε (.optical i j false a' b') y) :
        Matrix (Fin 2) (Fin 2) (JetAlgebra N))⁻¹ a b := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.2 fun a =>
    Filter.eventually_all.2 fun b => (aF a b).eventually_analyticAt)
  have hAn : ∀ a b, AnalyticOnNhd ℂ
      (fun e : ℂ × P9Pt => storedOptical (Yf e.1) i j false e.2 a b)
      (Metric.ball ((0 : ℂ), x) r) := fun a b e he => hball (Metric.mem_ball.mp he) a b
  obtain ⟨hWo, hWan, hjet⟩ := minv P9Pt 2 (Metric.ball ((0 : ℂ), x) r)
    (fun e => storedOptical (Yf e.1) i j false e.2) Metric.isOpen_ball hAn
  obtain ⟨hG0, hC0⟩ := hev.self_of_nhds
  have hx0W : ((0 : ℂ), x) ∈ Metric.ball ((0 : ℂ), x) r ∩
      {e : ℂ × P9Pt | (storedOptical (Yf e.1) i j false e.2).det ≠ 0} :=
    ⟨Metric.mem_ball_self hr, (tp3i_central hdr hG0 hC0 hx).2⟩
  have hs : ∀ a b, ∀ᶠ y in 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℂ),
      Yf ε (.optical i j true a b) y = (storedOptical (Yf ε) i j false y)⁻¹ a b := by
    intro a b
    refine tp3i_eventually_eq_slices
      (g := fun e : ℂ × P9Pt => (storedOptical (Yf e.1) i j false e.2)⁻¹ a b)
      (aT a b) (hWan a b _ hx0W) ?_
    filter_upwards [hev] with ε hε
    obtain ⟨hG, hC⟩ := hε
    filter_upwards [(tp3i_overlap_open hG i j).mem_nhds (tp3i_central hdr hG hC hx).1] with y hy
    exact congrFun (congrFun (tp3i_geom_inv hG hy) a) b
  have hWev : ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∈ Metric.ball ((0 : ℂ), x) r ∩
      {e : ℂ × P9Pt | (storedOptical (Yf e.1) i j false e.2).det ≠ 0} :=
    hWo.mem_nhds hx0W
  filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hs a b,
    tp3i_ev_swap hWev] with y hy hyW
  intro a b
  obtain ⟨-, -, hBA, -⟩ := hjet y hyW.self_of_nhds N
  rw [tp3i_jetTrunc_congr N (hy a b)]
  exact congrFun (congrFun hBA a) b

/-- **Group 5, component `.optical i j true m n`.** For the successor normalizations, the germ
comparison of the four entries of `.optical i j false` gives that of the inverse entries. -/
private theorem tp3_launchOpticalInvSlices {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (minv : T_6_jet_trunc_matrix_inv)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (i j : K5Chart) (m n : Fin 2) (x : P9Pt) (hx : x ∈ StoredSkyCore (.optical i j true m n))
    (hFalse : ∀ a b, F.X N p (.optical i j false a b) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false a b) y)) :
    F.X N p (.optical i j true m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j true m n) y) := by
  have hxS : CompactModelSkyOverlap i j x := hx
  have hxO : ∀ (inv : Bool) (a b : Fin 2), x ∈ StoredSkyCore (.optical i j inv a b) :=
    fun _ _ _ => hxS
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  -- finite side
  obtain ⟨-, hJoint, hFp⟩ := hF
  obtain ⟨hbuf, -, L, _, normalized, Y, -, -, -, -, -, hanal, hev, -, hX⟩ := hFp N p hpF
  have cF : ∀ (inv : Bool) (a b : Fin 2), x ∈ (F.domain N p).core (.optical i j inv a b) :=
    fun inv a b => ((hJoint N (.optical i j inv a b)).2.2 (p, x)
      ((hJoint N (.optical i j inv a b)).2.1 (Set.mk_mem_prod hpF (hxO inv a b)))).2
  obtain ⟨-, hdr, -, -, -, -, -, -, _, -, hm⟩ := hbuf
  have anF : ∀ (inv : Bool) (a b : Fin 2),
      AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.optical i j inv a b) e.2) ((0 : ℂ), x) :=
    fun inv a b => tp3i_analyticAt_slice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.optical i j inv a b))
      (Yc := fun _ ε => Y ε (.optical i j inv a b)) (hanal (.optical i j inv a b))
      (p := 0) (Set.mem_univ _) le_rfl ((hm (.optical i j inv a b)).2.2.1 (cF inv a b))
  have hevF : ∀ᶠ ε in 𝓝 (0 : ℂ), IsStoredRayGeometry (F.domain N p) (Y ε) (normalized ε) ∧
      IsActualCentralStorage (F.domain N p) (Y ε) (normalized ε) := by
    filter_upwards [hev] with ε hε
    obtain ⟨-, -, -, hG, -, hC, -⟩ := hε
    exact ⟨hG, hC⟩
  have sideF := tp3_opticalInv_jets_side minv hdr hevF i j x hxS (anF false) (anF true) N
  -- analytic side
  obtain ⟨-, hBbuf, hTc, -, hcoreB, hanB, -, -, hper⟩ := hB
  obtain ⟨-, hdrB, -, -, -, -, -, -, _, -, hmB⟩ := hBbuf
  have hTcpos : 0 < B.Tc := lt_trans zero_lt_one hTc
  have anB : ∀ (inv : Bool) (a b : Fin 2),
      AnalyticAt ℂ (fun e : ℂ × P9Pt => B.Y p e.1 (.optical i j inv a b) e.2) ((0 : ℂ), x) :=
    fun inv a b => tp3i_analyticAt_slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.optical i j inv a b))
      (Yc := fun p' ε => B.Y p' ε (.optical i j inv a b)) (hanB (.optical i j inv a b))
      hpB hTcpos.le ((hmB (.optical i j inv a b)).2.2.1
        (hcoreB (.optical i j inv a b) (hxO inv a b)))
  have hevB : ∀ᶠ ε in 𝓝 (0 : ℂ), IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) ∧
      IsActualCentralStorage B.D (B.Y p ε) (B.ray p ε) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hTcpos] with ε hε
    obtain ⟨-, -, -, -, hG, -, hC, -⟩ := hper p hpB ε hε
    exact ⟨hG, hC⟩
  have sideB := tp3_opticalInv_jets_side minv hdrB hevB i j x hxS (anB false) (anB true) N
  -- the forward jets
  have hFJ : ∀ a b : Fin 2, ∀ᶠ y in 𝓝 x,
      jetTrunc N (fun ε => Y ε (.optical i j false a b) y) =
        jetTrunc N (fun ε => B.Y p ε (.optical i j false a b) y) := by
    intro a b
    filter_upwards [hFalse a b, ((hm (.optical i j false a b)).2.1).mem_nhds (cF false a b)]
      with y h1 h2
    exact (hX (.optical i j false a b) y h2).symm.trans h1
  filter_upwards [sideF, sideB, Filter.eventually_all.2 fun a => Filter.eventually_all.2 (hFJ a),
    ((hm (.optical i j true m n)).2.1).mem_nhds (cF true m n)] with y h1 h2 h3 h4
  have hmat : (Matrix.of fun a' b' => jetTrunc N (fun ε => Y ε (.optical i j false a' b') y) :
      Matrix (Fin 2) (Fin 2) (JetAlgebra N)) =
      Matrix.of fun a' b' => jetTrunc N (fun ε => B.Y p ε (.optical i j false a' b') y) := by
    ext a' b'
    exact h3 a' b'
  exact (hX (.optical i j true m n) y h4).trans ((h1 m n).trans
    ((congrArg (fun M : Matrix (Fin 2) (Fin 2) (JetAlgebra N) => M⁻¹ m n) hmat).trans
      (h2 m n).symm))

/-- The card `T_6_3_tp3_launch_optical_inv_slices`. -/
theorem S_6_3_tp3_launch_optical_inv_slices_v1
    (h1 : T_6_jet_trunc_matrix_inv) :
    T_6_3_tp3_launch_optical_inv_slices := by
  unfold T_6_3_tp3_launch_optical_inv_slices
  intro k P a E F W B hF hB N p hp i j m n x hx hFalse
  exact @tp3_launchOpticalInvSlices k P a E F W B h1 hF hB N p hp i j m n x hx hFalse

end ProjectiveTwistorEinsteinGerms.Cards
