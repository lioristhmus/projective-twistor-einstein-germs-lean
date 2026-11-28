module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_launch_optical_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_convex_inter_is_preconnected
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_fundamental_eq_on_of_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_tangent_graph_native_frame_change_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_fundamental_eq_on_same_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_potential_constant_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_optical_hit_jets
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tp4_hitBase_flat_sky (c : Bool × Bool) {x : P9Pt} (hx0 : x 0 = 0)
    (hx1 : x 1 = 0) (hx3 : x 3 = 0) : hitBase c (generationFlatToPhysical x) = 0 := by
  have h0 : generationFlatToPhysical x 0 = 0 := by
    show -x 3 = 0
    rw [hx3, neg_zero]
  have h1 : generationFlatToPhysical x 1 = 0 := by
    show x 1 = 0
    exact hx1
  have h2 : generationFlatToPhysical x 2 = 0 := by
    show x 0 + x 4 * x 3 = 0
    rw [hx0, hx3, mul_zero, add_zero]
  funext q
  simp only [hitBase]
  split_ifs
  · rfl
  · exact h0
  · exact h1
  · exact h2

private theorem tp4_analyticAt_hitBase (c : Bool × Bool) (v : P9Pt) :
    AnalyticAt ℂ (fun w : P9Pt => hitBase c w) v := by
  refine AnalyticAt.pi (f := fun q (w : P9Pt) => hitBase c w q) fun q => ?_
  simp only [hitBase]
  split_ifs
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt v

private theorem tp4_analyticAt_slice {k : ℕ} {E : Type} [NormedAddCommGroup E]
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

private theorem tp4_jetTrunc_congr (N : ℕ) {f g : ℂ → ℂ}
    (h : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε = g ε) : jetTrunc N f = jetTrunc N g := by
  have hfg : f =ᶠ[𝓝 (0 : ℂ)] g := h
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold ampTaylorCoeff
  rw [hfg.iteratedDeriv_eq n]

private theorem tp4_compactSky_mem_chart {D : GenerationDomains} (hbuf : HasCommonSkyBuffer D)
    (i : K5Chart) {x : P9Pt} (hx : CompactModelSky x) : x ∈ D.chart i := by
  obtain ⟨-, hdr, -, -, ⟨δ, hδ, htube⟩, -⟩ := hbuf
  obtain ⟨⟨hs0, hs1, hs3⟩, h2, h4⟩ := hx
  apply htube i
  show ‖x 0‖ < δ ∧ ‖x 1‖ < δ ∧ ‖x 3‖ < δ ∧ ‖x 2‖ < D.directionRadius ∧
    ‖x 4‖ < D.directionRadius
  refine ⟨?_, ?_, ?_, lt_of_le_of_lt h2 hdr, lt_of_le_of_lt h4 hdr⟩
  · rw [hs0, norm_zero]
    exact hδ
  · rw [hs1, norm_zero]
    exact hδ
  · rw [hs3, norm_zero]
    exact hδ

private theorem tp4_modelOverlap {D : GenerationDomains} (hdr : 1 < D.directionRadius)
    {i j : K5Chart} {x : P9Pt} (hx : CompactModelSkyOverlap i j x) : ModelSkyOverlap D i j x := by
  obtain ⟨⟨hs, h2, h4⟩, hov', ⟨hs', h2', h4'⟩⟩ := hx
  unfold ModelSkyOverlap ModelSkyIn
  exact ⟨⟨hs, h2.trans_lt hdr, h4.trans_lt hdr⟩, hov',
    ⟨hs', h2'.trans_lt hdr, h4'.trans_lt hdr⟩⟩

private theorem tp4_overlap_open {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hG : IsStoredRayGeometry D Y S) (i j : K5Chart) :
    IsOpen (S.2.1 i j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  exact (hAtlas.2.1 i j).1

private theorem tp4_central_facts {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart}
    (hbuf : HasCommonSkyBuffer D) (hG : IsStoredRayGeometry D Y S)
    (hC : IsActualCentralStorage D Y S) {i j : K5Chart} {x : P9Pt}
    (hx : CompactModelSkyOverlap i j x) :
    x ∈ S.2.1 i j ∧ storedPoint Y i j x = k5Transition i j x ∧
      Y (.multiplier i j false) x ≠ 0 ∧ storedEval Y false 0 = 0 ∧
      hitBase (P.physicalChart i) (storedMoser Y i false x) = 0 ∧
      hitBase (P.physicalChart j) (storedMoser Y j false (k5Transition i j x)) = 0 := by
  have hx' := hx
  obtain ⟨hx1, -, hx3⟩ := hx'
  have hxc := tp4_compactSky_mem_chart hbuf i hx1
  have hx'c := tp4_compactSky_mem_chart hbuf j hx3
  obtain ⟨-, hdr, -⟩ := hbuf
  have hmo := tp4_modelOverlap hdr hx
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨hU, -, -, -, -, -, -, -, -, hrel⟩ := hG
  obtain ⟨hE0, -, -, -, -, hmos, hov⟩ := hC
  obtain ⟨hxO, hφ⟩ := hov i j x hmo
  obtain ⟨hφs, -, hmul, -⟩ := hrel i j x hxO
  have flat : ∀ (l : K5Chart) (z : P9Pt), z ∈ D.chart l → CompactModelSky z →
      hitBase (P.physicalChart l) (storedMoser Y l false z) = 0 := by
    intro l z hzc hz
    have hzU : z ∈ U l := by
      rw [hU]
      exact hzc
    obtain ⟨⟨hs0, hs1, hs3⟩, h2, h4⟩ := hz
    have hmodel : ModelSkyIn D z := by
      show z ∈ k5Sky ∧ ‖z 2‖ < D.directionRadius ∧ ‖z 4‖ < D.directionRadius
      exact ⟨⟨hs0, hs1, hs3⟩, lt_of_le_of_lt h2 hdr, lt_of_le_of_lt h4 hdr⟩
    rw [(hmos l z hzU hmodel).1]
    exact tp4_hitBase_flat_sky _ hs0 hs1 hs3
  refine ⟨hxO, hφs.symm.trans hφ, ?_, hE0, flat i x hxc hx1, flat j _ hx'c hx3⟩
  intro h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

private theorem tp4_ev_swap {X : Type} [PseudoMetricSpace X] {Φ : ℂ × X → Prop} {x : X}
    (h : ∀ᶠ q in 𝓝 ((0 : ℂ), x), Φ q) : ∀ᶠ y in 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℂ), Φ (ε, y) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with ε hε
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hε) (Metric.mem_ball.mp hy)

private theorem tp4_ev_curry {X : Type} [PseudoMetricSpace X] {Φ : ℂ × X → Prop} {x : X}
    (h : ∀ᶠ q in 𝓝 ((0 : ℂ), x), Φ q) : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 x, Φ (ε, y) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with ε hε
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hε) (Metric.mem_ball.mp hy)

private theorem tp4_tendsto_of_eq {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} {x : X} {z : Z} (hf : ContinuousAt f x) (h : f x = z) :
    Tendsto f (𝓝 x) (𝓝 z) := by
  subst h
  exact hf.tendsto

private theorem tp4_ev_norm_lt {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    {f : X → E} {q0 : X} (hf : ContinuousAt f q0) (h0 : f q0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 q0, ‖f q‖ < δ := by
  filter_upwards [(tp4_tendsto_of_eq hf h0).eventually (Metric.ball_mem_nhds (0 : E) hδ)]
    with q hq
  exact mem_ball_zero_iff.mp hq

private theorem tp4_unit_family (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 ≠ 0) :
    ∃ c : ℂ → ℂˣ, ∀ᶠ ε in 𝓝 (0 : ℂ), (c ε : ℂ) = f ε := by
  classical
  refine ⟨fun ε => if h : f ε = 0 then 1 else Units.mk0 (f ε) h, ?_⟩
  filter_upwards [hf.continuousAt.eventually_ne h0] with ε hε
  show ((if h : f ε = 0 then 1 else Units.mk0 (f ε) h : ℂˣ) : ℂ) = f ε
  split
  · exact absurd ‹f ε = 0› hε
  · exact Units.val_mk0 _

private theorem tp4_analyticAt_diag_entry {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → ℂ} {q : X} (hf : AnalyticAt ℂ f q) (m k : Fin 2) :
    AnalyticAt ℂ (fun e => !![1, 0; 0, f e] m k) q := by
  fin_cases m <;> fin_cases k
  · show AnalyticAt ℂ (fun _ => (1 : ℂ)) q
    exact analyticAt_const
  · show AnalyticAt ℂ (fun _ => (0 : ℂ)) q
    exact analyticAt_const
  · show AnalyticAt ℂ (fun _ => (0 : ℂ)) q
    exact analyticAt_const
  · show AnalyticAt ℂ (fun e => f e) q
    exact hf

private theorem tp4_analyticAt_diag_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → ℂ} {M : X → Matrix (Fin 2) (Fin 2) ℂ} {q : X} (hf : AnalyticAt ℂ f q)
    (hM : ∀ a b, AnalyticAt ℂ (fun e => M e a b) q) (m n : Fin 2) :
    AnalyticAt ℂ (fun e => (!![1, 0; 0, f e] * M e) m n) q := by
  have h : (fun e => (!![1, 0; 0, f e] * M e) m n) =
      fun e => !![1, 0; 0, f e] m 0 * M e 0 n + !![1, 0; 0, f e] m 1 * M e 1 n := by
    funext e
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]
  exact ((tp4_analyticAt_diag_entry hf m 0).mul (hM 0 n)).add
    ((tp4_analyticAt_diag_entry hf m 1).mul (hM 1 n))

private theorem tp4_eventually_eq_slices {f g : ℂ × P9Pt → ℂ} {x : P9Pt}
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

/-- The entries of an optical fundamental matrix are analytic on its (open) domain. -/
private theorem tp4_fundamental_entry_analytic {D : Set ℂ} {κ : ℂ → ℂ}
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsOpticalFundamentalOn D κ F) (a b : Fin 2) :
    AnalyticOnNhd ℂ (fun s => F s a b) D := by
  have hd : DifferentiableOn ℂ (fun s => F s a b) D := by
    intro t ht
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · exact ((h.2.2.2 t ht b).1.differentiableAt).differentiableWithinAt
    · exact ((h.2.2.2 t ht b).2.differentiableAt).differentiableWithinAt
  exact hd.analyticOnNhd h.1

/-- **One witness.** If the native graph `T` reads the tangent sky of a witness near `0`, the
witness's fundamental matrix and the native one agree on the whole common domain `U ∩ V`. -/
private theorem tp4_witness_fundamental_eqOn (tp_convex_inter_isPreconnected : T_6_3_tp_convex_inter_is_preconnected) (tp_fundamental_eqOn_of_frame_change : T_5_3_optical_fundamental_eq_on_same_potential → T_5_3_optical_potential_constant_frame_change → T_6_3_tp_fundamental_eq_on_of_frame_change) (tp_tangent_graph_native_frame_change_core : T_6_3_tp_tangent_graph_native_frame_change_core)
    (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change)
    {O : K5Chart → K5Chart → Set (Fin 5 → ℂ)}
    {φ : K5Chart → K5Chart → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : K5Chart → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × (Fin 5 → ℂ)} {i : K5Chart} {z : P9Pt}
    {A B : Bool} {x : ℂ → MPt} {w : ℂ → ℂ × ℂ} {e f : Fin 2 → P9Pt} {U V : Set ℂ}
    {G T : ℂ → Fin 2 → Fin 2 → ℂ} {F Fc : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hα : α i z = k5AlphaCLM z)
    (hW : IsTangentSkyGraph O φ α Q i z A B x w e f U G)
    (hFw : IsOpticalFundamentalOn U (opticalPotential G) F)
    (hU : Convex ℝ U) (hVo : IsOpen V) (hV : Convex ℝ V) (hTd : DifferentiableOn ℂ T V)
    (hTdet : ∀ u ∈ V, (matDeriv 1 T u).det ≠ 0)
    (hFc : IsOpticalFundamentalOn V (opticalPotential T) Fc)
    (hread : ∀ᶠ u in 𝓝 (0 : ℂ), (∀ k l, T u k l = T u l k) ∧ ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) A B w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)) :
    Set.EqOn F Fc (U ∩ V) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hread
  have h0U : (0 : ℂ) ∈ U := hFw.2.1
  have h0V : (0 : ℂ) ∈ V := hFc.2.1
  have hUo : IsOpen U := hFw.1
  set W : Set ℂ := V ∩ Metric.ball (0 : ℂ) δ
  have hWo : IsOpen W := hVo.inter Metric.isOpen_ball
  have h0W : (0 : ℂ) ∈ W := ⟨h0V, Metric.mem_ball_self hδ⟩
  obtain ⟨A', B', C', D', hrel⟩ := tp_tangent_graph_native_frame_change_core
    (U := U) (V := W) hα hW (fun u hu => (hball u hu.2).1) (fun u hu => (hball u hu.2).2)
  have hFcW : IsOpticalFundamentalOn W (opticalPotential T) Fc :=
    ⟨hWo, h0W, hFc.2.2.1, fun t ht => hFc.2.2.2 t ht.1⟩
  have hGd : DifferentiableOn ℂ G U := hW.2.2.2.2.2.1
  have hdw : ∀ u ∈ U ∩ W, IsUnit (matDeriv 1 G u).det := fun u hu =>
    isUnit_iff_ne_zero.mpr (hW.2.2.2.2.2.2 u hu.1).2.2.2.1
  have heq : Set.EqOn F Fc (U ∩ W) := tp_fundamental_eqOn_of_frame_change uniq fc A' B' C' D'
    hFw hFcW (tp_convex_inter_isPreconnected hU (hV.inter (convex_ball (0 : ℂ) δ)))
    hGd (hTd.mono Set.inter_subset_left) hdw
    (fun u hu => isUnit_iff_ne_zero.mpr (hTdet u hu.2.1))
    (fun u hu => (hrel u hu).1) (fun u hu => (hrel u hu).2)
  have hnb : U ∩ W ∈ 𝓝 (0 : ℂ) := (hUo.inter hWo).mem_nhds ⟨h0U, h0W⟩
  have hext : ∀ a b, Set.EqOn (fun s => F s a b) (fun s => Fc s a b) (U ∩ V) := by
    intro a b
    have hFa := (tp4_fundamental_entry_analytic hFw a b).mono (Set.inter_subset_left (t := V))
    have hFca := (tp4_fundamental_entry_analytic hFc a b).mono (Set.inter_subset_right (s := U))
    refine hFa.eqOn_of_preconnected_of_eventuallyEq hFca
      (tp_convex_inter_isPreconnected hU hV) ⟨h0U, h0V⟩ ?_
    filter_upwards [hnb] with s hs
    exact congrFun (congrFun (heq hs) a) b
  intro s hs
  exact Matrix.ext fun a b => hext a b hs

/-- **Pointwise.** At an overlap point in chart `i` whose two endpoints lie in the half ball, the
stored optical matrix is `diag(1, c_ij) · Fc(τ_ij)` for any native graph reading the rays near
their start. -/
private theorem tp4_storedOptical_formula (tp_convex_inter_isPreconnected : T_6_3_tp_convex_inter_is_preconnected) (tp_fundamental_eqOn_of_frame_change : T_5_3_optical_fundamental_eq_on_same_potential → T_5_3_optical_potential_constant_frame_change → T_6_3_tp_fundamental_eq_on_of_frame_change) (tp_tangent_graph_native_frame_change_core : T_6_3_tp_tangent_graph_native_frame_change_core)
    (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change)
    {P : GenerationPresentation} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {phys S : RayTuple K5Chart} {g : MetricField}
    (hN : IsLaunchChartNormalization P D Y phys S) (hG : IsStoredRayGeometry D Y S)
    (hFr : IsLaunchFreshStoredOptics P D Y S g) (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ S.2.1 i j) (hzc : z ∈ D.chart i)
    (h1 : ‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
      D.pointRadius / 2)
    (h2 : ‖storedEval Y false (hitBase (P.physicalChart j)
      (storedMoser Y j false (storedPoint Y i j z)))‖ < D.pointRadius / 2)
    {V : Set ℂ} {T : ℂ → Fin 2 → Fin 2 → ℂ} {Fc : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hVo : IsOpen V) (hV : Convex ℝ V) (hTd : DifferentiableOn ℂ T V)
    (hTdet : ∀ u ∈ V, (matDeriv 1 T u).det ≠ 0)
    (hFc : IsOpticalFundamentalOn V (opticalPotential T) Fc)
    (hτV : Y (.hitTime i j) z ∈ V)
    (hread : TP4NativeReadsNear P Y g S.2.1 S.2.2.1 S.2.2.2.1 S.2.2.2.2.2.1 i z T) :
    storedOptical Y i j false z =
      !![1, 0; 0, Y (.multiplier i j false) z] * Fc (Y (.hitTime i j) z) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨U₀, O, φ, α, c, Q, _, _, _, _, _⟩ := S
  obtain ⟨hα, -, hball⟩ := hN
  obtain ⟨hU, -, -, -, -, -, -, -, -, hrel⟩ := hG
  obtain ⟨hφ, hc, -⟩ := hrel i j z hz
  have hzU : z ∈ U₀ i := by
    rw [hU]
    exact hzc
  obtain ⟨A, B, x, w, e, f, U, G, F, unit, si, sj, htsg, hτ, -, hFw, h0, -, hode, hunit, -,
    hopt, -, -, -, -, -, hconf⟩ := hFr i j z hz
  obtain ⟨hUc, hin⟩ := hconf h1 (by rw [hφ]; exact h2)
  have h0U : (0 : ℂ) ∈ U := hFw.2.1
  have hx0 : x 0 = launchRayStart P Y i z := by
    rw [launchRayStart, ← h0]
    exact ((hball (x 0) (hin 0 h0U)).1).symm
  have hr := hread A B x w e f U G htsg h0U hUc hx0 hode
  have hEq := (tp4_witness_fundamental_eqOn tp_convex_inter_isPreconnected tp_fundamental_eqOn_of_frame_change tp_tangent_graph_native_frame_change_core) uniq fc (hα i z hzU) htsg hFw hUc hVo hV hTd hTdet
    hFc hr
  rw [hopt]
  show !![1, 0; 0, (unit : ℂ)] * F (Y (.hitTime i j) z) =
    !![1, 0; 0, Y (.multiplier i j false) z] * Fc (Y (.hitTime i j) z)
  rw [hEq ⟨hτ, hτV⟩, hunit, hc]

/-- **One side.** Near a core point `x`, for `ε` near `0` and `y` near `x`, the stored optical
matrix is the native formula. Also returns `τ_ij(0, x) = 0` and `c_ij(0, x) ≠ 0`. -/
private theorem tp4_storedOptical_formula_germ (tp_convex_inter_isPreconnected : T_6_3_tp_convex_inter_is_preconnected) (tp_fundamental_eqOn_of_frame_change : T_5_3_optical_fundamental_eq_on_same_potential → T_5_3_optical_potential_constant_frame_change → T_6_3_tp_fundamental_eq_on_of_frame_change) (tp_tangent_graph_native_frame_change_core : T_6_3_tp_tangent_graph_native_frame_change_core)
    (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change)
    {P : GenerationPresentation} {D : GenerationDomains} {Yf : ℂ → StoredRayTuple ℂ}
    {Sf : ℂ → RayTuple K5Chart} {gf : ℂ → MetricField} (hbuf : HasCommonSkyBuffer D)
    (hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ phys : RayTuple K5Chart,
      IsLaunchChartNormalization P D (Yf ε) phys (Sf ε) ∧ IsStoredRayGeometry D (Yf ε) (Sf ε) ∧
      IsLaunchFreshStoredOptics P D (Yf ε) (Sf ε) (gf ε) ∧
      IsActualCentralStorage D (Yf ε) (Sf ε) ∧ CentralHitTimeStorage D (Yf ε))
    (i j : K5Chart) (x : P9Pt) (hx : CompactModelSkyOverlap i j x)
    (hanC : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedPoint (Yf e.1) i j e.2) ((0 : ℂ), x))
    (hanMi : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Yf e.1) i false e.2) ((0 : ℂ), x))
    (hanMj : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Yf e.1) j false e.2)
      ((0 : ℂ), k5Transition i j x))
    (hanE : AnalyticAt ℂ (fun e : ℂ × MPt => storedEval (Yf e.1) false e.2) ((0 : ℂ), (0 : MPt)))
    (hanT : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.hitTime i j) e.2) ((0 : ℂ), x))
    {V : Set ℂ} {T : ℂ → P9Pt → ℂ → Fin 2 → Fin 2 → ℂ}
    {Fc : ℂ → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hVo : IsOpen V) (hVc : Convex ℝ V) (hV0 : (0 : ℂ) ∈ V)
    (hnat : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), x),
      TP4NativeReads P (Yf q.1) (Sf q.1) (gf q.1) i q.2 V (T q.1 q.2) (Fc q.1 q.2)) :
    Yf 0 (.hitTime i j) x = 0 ∧ Yf 0 (.multiplier i j false) x ≠ 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 x, storedOptical (Yf ε) i j false y =
        !![1, 0; 0, Yf ε (.multiplier i j false) y] * Fc ε y (Yf ε (.hitTime i j) y) := by
  have hbuf' := hbuf
  obtain ⟨hpr, hdr, -, hchartOpen, -⟩ := hbuf'
  have hx' := hx
  obtain ⟨hx1, -, -⟩ := hx'
  have hxc : x ∈ D.chart i := tp4_compactSky_mem_chart hbuf i hx1
  obtain ⟨_, -, hG0, -, hC0, hH0⟩ := hev.self_of_nhds
  obtain ⟨-, hpt0, hmul0, hE0, hL0i, hL0j⟩ := tp4_central_facts (P := P) hbuf hG0 hC0 hx
  have hτ0 : Yf 0 (.hitTime i j) x = 0 := hH0 i j x (tp4_modelOverlap hdr hx)
  refine ⟨hτ0, hmul0, ?_⟩
  have hin1 : ContinuousAt (fun e : ℂ × P9Pt =>
      (e.1, hitBase (P.physicalChart i) (storedMoser (Yf e.1) i false e.2))) ((0 : ℂ), x) :=
    continuousAt_fst.prodMk
      ((tp4_analyticAt_hitBase (P.physicalChart i) _).continuousAt.comp hanMi.continuousAt)
  have hc1 : ContinuousAt (fun e : ℂ × P9Pt =>
      storedEval (Yf e.1) false (hitBase (P.physicalChart i) (storedMoser (Yf e.1) i false e.2)))
      ((0 : ℂ), x) :=
    ContinuousAt.comp_of_eq (g := fun e : ℂ × MPt => storedEval (Yf e.1) false e.2)
      hanE.continuousAt hin1
      (by
        show ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (Yf 0) i false x)) =
          ((0 : ℂ), (0 : MPt))
        rw [hL0i])
  have hin2a : ContinuousAt (fun e : ℂ × P9Pt => (e.1, storedPoint (Yf e.1) i j e.2))
      ((0 : ℂ), x) :=
    continuousAt_fst.prodMk hanC.continuousAt
  have hmj : ContinuousAt (fun e : ℂ × P9Pt =>
      storedMoser (Yf e.1) j false (storedPoint (Yf e.1) i j e.2)) ((0 : ℂ), x) :=
    ContinuousAt.comp_of_eq (g := fun e : ℂ × P9Pt => storedMoser (Yf e.1) j false e.2)
      hanMj.continuousAt hin2a
      (by
        show ((0 : ℂ), storedPoint (Yf 0) i j x) = ((0 : ℂ), k5Transition i j x)
        rw [hpt0])
  have hin2 : ContinuousAt (fun e : ℂ × P9Pt => (e.1, hitBase (P.physicalChart j)
      (storedMoser (Yf e.1) j false (storedPoint (Yf e.1) i j e.2)))) ((0 : ℂ), x) :=
    continuousAt_fst.prodMk
      ((tp4_analyticAt_hitBase (P.physicalChart j) _).continuousAt.comp hmj)
  have hc2 : ContinuousAt (fun e : ℂ × P9Pt => storedEval (Yf e.1) false
      (hitBase (P.physicalChart j) (storedMoser (Yf e.1) j false (storedPoint (Yf e.1) i j e.2))))
      ((0 : ℂ), x) :=
    ContinuousAt.comp_of_eq (g := fun e : ℂ × MPt => storedEval (Yf e.1) false e.2)
      hanE.continuousAt hin2
      (by
        show ((0 : ℂ), hitBase (P.physicalChart j)
            (storedMoser (Yf 0) j false (storedPoint (Yf 0) i j x))) = ((0 : ℂ), (0 : MPt))
        rw [hpt0, hL0j])
  have hsm1 := tp4_ev_norm_lt hc1
    (by
      show storedEval (Yf 0) false (hitBase (P.physicalChart i) (storedMoser (Yf 0) i false x)) = 0
      rw [hL0i, hE0])
    (half_pos hpr)
  have hsm2 := tp4_ev_norm_lt hc2
    (by
      show storedEval (Yf 0) false (hitBase (P.physicalChart j)
        (storedMoser (Yf 0) j false (storedPoint (Yf 0) i j x))) = 0
      rw [hpt0, hL0j, hE0])
    (half_pos hpr)
  have hτV : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), x), Yf q.1 (.hitTime i j) q.2 ∈ V :=
    (tp4_tendsto_of_eq hanT.continuousAt hτ0).eventually (hVo.mem_nhds hV0)
  have hchart : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), x), q.2 ∈ D.chart i :=
    continuousAt_snd.preimage_mem_nhds ((hchartOpen i).mem_nhds hxc)
  have hall := tp4_ev_curry (hsm1.and (hsm2.and (hτV.and (hchart.and hnat))))
  filter_upwards [hev, hall] with ε hε hq
  obtain ⟨_, hN, hG, hFr, hC, -⟩ := hε
  filter_upwards [(tp4_overlap_open hG i j).mem_nhds
    (tp4_central_facts (P := P) hbuf hG hC hx).1, hq] with y hyO hy
  obtain ⟨h1, h2, hτ, hyc, hTd, hTdet, hFc, hread⟩ := hy
  exact (tp4_storedOptical_formula tp_convex_inter_isPreconnected tp_fundamental_eqOn_of_frame_change tp_tangent_graph_native_frame_change_core) uniq fc hN hG hFr i j y hyO hyc h1 h2 hVo hVc hTd hTdet hFc hτ
    hread

private theorem tp4_entry_slices {Yf : ℂ → StoredRayTuple ℂ} {i j : K5Chart} {m n : Fin 2}
    {x : P9Pt} {Fc : ℂ → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (aO : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.optical i j false m n) e.2) ((0 : ℂ), x))
    (aM : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.multiplier i j false) e.2) ((0 : ℂ), x))
    (aT : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.hitTime i j) e.2) ((0 : ℂ), x))
    (hτ0 : Yf 0 (.hitTime i j) x = 0)
    (aFc : ∀ a b, AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => Fc q.1 q.2.1 q.2.2 a b)
      ((0 : ℂ), x, (0 : ℂ)))
    (hform : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 x, storedOptical (Yf ε) i j false y =
      !![1, 0; 0, Yf ε (.multiplier i j false) y] * Fc ε y (Yf ε (.hitTime i j) y)) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℂ), Yf ε (.optical i j false m n) y =
      (!![1, 0; 0, Yf ε (.multiplier i j false) y] * Fc ε y (Yf ε (.hitTime i j) y)) m n := by
  have hin : AnalyticAt ℂ (fun e : ℂ × P9Pt => (e.1, e.2, Yf e.1 (.hitTime i j) e.2))
      ((0 : ℂ), x) :=
    analyticAt_fst.prod (analyticAt_snd.prod aT)
  have aE : ∀ a b, AnalyticAt ℂ
      (fun e : ℂ × P9Pt => Fc e.1 e.2 (Yf e.1 (.hitTime i j) e.2) a b) ((0 : ℂ), x) :=
    fun a b => AnalyticAt.comp_of_eq (g := fun q : ℂ × P9Pt × ℂ => Fc q.1 q.2.1 q.2.2 a b)
      (f := fun e : ℂ × P9Pt => (e.1, e.2, Yf e.1 (.hitTime i j) e.2)) (aFc a b) hin
      (by
        show ((0 : ℂ), x, Yf 0 (.hitTime i j) x) = ((0 : ℂ), x, (0 : ℂ))
        rw [hτ0])
  have aG := tp4_analyticAt_diag_mul (f := fun e : ℂ × P9Pt => Yf e.1 (.multiplier i j false) e.2)
    (M := fun e : ℂ × P9Pt => Fc e.1 e.2 (Yf e.1 (.hitTime i j) e.2)) aM aE m n
  exact tp4_eventually_eq_slices aO aG
    (hform.mono fun _ hε => hε.mono fun _ hy => congrFun (congrFun hy m) n)

/-- **Jets.** With the native optical agreement and equal jets of the multiplier and the hit time
near `x`, the entry `(m, n)` of the stored optical matrix has equal jets near `x`. -/
private theorem tp4_optical_jets_of_sides (tp_convex_inter_isPreconnected : T_6_3_tp_convex_inter_is_preconnected) (tp_fundamental_eqOn_of_frame_change : T_5_3_optical_fundamental_eq_on_same_potential → T_5_3_optical_potential_constant_frame_change → T_6_3_tp_fundamental_eq_on_of_frame_change) (tp_tangent_graph_native_frame_change_core : T_6_3_tp_tangent_graph_native_frame_change_core)
    (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change) (hit : T_6_3_optical_hit_jets)
    (N : ℕ) {P : GenerationPresentation} {DF DB : GenerationDomains}
    {YF YB : ℂ → StoredRayTuple ℂ} {SF SB : ℂ → RayTuple K5Chart} {gF gB : ℂ → MetricField}
    (hbufF : HasCommonSkyBuffer DF) (hbufB : HasCommonSkyBuffer DB)
    (hevF : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ phys : RayTuple K5Chart,
      IsLaunchChartNormalization P DF (YF ε) phys (SF ε) ∧ IsStoredRayGeometry DF (YF ε) (SF ε) ∧
      IsLaunchFreshStoredOptics P DF (YF ε) (SF ε) (gF ε) ∧
      IsActualCentralStorage DF (YF ε) (SF ε) ∧ CentralHitTimeStorage DF (YF ε))
    (hevB : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ phys : RayTuple K5Chart,
      IsLaunchChartNormalization P DB (YB ε) phys (SB ε) ∧ IsStoredRayGeometry DB (YB ε) (SB ε) ∧
      IsLaunchFreshStoredOptics P DB (YB ε) (SB ε) (gB ε) ∧
      IsActualCentralStorage DB (YB ε) (SB ε) ∧ CentralHitTimeStorage DB (YB ε))
    (i j : K5Chart) (m n : Fin 2) (x : P9Pt) (hx : CompactModelSkyOverlap i j x)
    (hanF : TP4SideAnalytic YF i j m n x) (hanB : TP4SideAnalytic YB i j m n x)
    (hNat : TP4NativeOpticalAgreement P N YF YB SF SB gF gB i x)
    (hmultJ : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => YF ε (.multiplier i j false) y) =
      jetTrunc N (fun ε => YB ε (.multiplier i j false) y))
    (htimeJ : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => YF ε (.hitTime i j) y) =
      jetTrunc N (fun ε => YB ε (.hitTime i j) y)) :
    ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => YF ε (.optical i j false m n) y) =
      jetTrunc N (fun ε => YB ε (.optical i j false m n) y) := by
  obtain ⟨V, TF, TB, FF, FB, hVo, hVc, hV0, hFFa, hFBa, hnat, hjet⟩ := hNat
  obtain ⟨aOF, aMF, aTF, aCF, aMiF, aMjF, aEF⟩ := hanF
  obtain ⟨aOB, aMB, aTB, aCB, aMiB, aMjB, aEB⟩ := hanB
  obtain ⟨hτ0F, hm0F, hformF⟩ := (tp4_storedOptical_formula_germ tp_convex_inter_isPreconnected tp_fundamental_eqOn_of_frame_change tp_tangent_graph_native_frame_change_core) uniq fc hbufF hevF i j x hx
    aCF aMiF aMjF aEF aTF hVo hVc hV0 (hnat.mono fun _ h => h.1)
  obtain ⟨hτ0B, hm0B, hformB⟩ := (tp4_storedOptical_formula_germ tp_convex_inter_isPreconnected tp_fundamental_eqOn_of_frame_change tp_tangent_graph_native_frame_change_core) uniq fc hbufB hevB i j x hx
    aCB aMiB aMjB aEB aTB hVo hVc hV0 (hnat.mono fun _ h => h.2)
  have hsF := tp4_entry_slices (m := m) (n := n) aOF aMF aTF hτ0F hFFa hformF
  have hsB := tp4_entry_slices (m := m) (n := n) aOB aMB aTB hτ0B hFBa hformB
  have tF := tp4_ev_swap aTF.eventually_analyticAt
  have tB := tp4_ev_swap aTB.eventually_analyticAt
  have mF := tp4_ev_swap aMF.eventually_analyticAt
  have mB := tp4_ev_swap aMB.eventually_analyticAt
  have nzF := tp4_ev_swap (aMF.continuousAt.eventually_ne hm0F)
  have nzB := tp4_ev_swap (aMB.continuousAt.eventually_ne hm0B)
  have vF := tp4_ev_swap ((tp4_tendsto_of_eq aTF.continuousAt hτ0F).eventually (hVo.mem_nhds hV0))
  have hFcEvF : ∀ᶠ w in 𝓝 ((0 : ℂ), x, (0 : ℂ)), ∀ a b,
      AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => FF q.1 q.2.1 q.2.2 a b) w :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (hFFa a b).eventually_analyticAt
  have hFcEvB : ∀ᶠ w in 𝓝 ((0 : ℂ), x, (0 : ℂ)), ∀ a b,
      AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => FB q.1 q.2.1 q.2.2 a b) w :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (hFBa a b).eventually_analyticAt
  have hτsl : ContinuousAt (fun y : P9Pt => YF 0 (.hitTime i j) y) x :=
    aTF.continuousAt.comp (f := fun y : P9Pt => ((0 : ℂ), y))
      (continuous_const.prodMk continuous_id).continuousAt
  have tY : Tendsto (fun y : P9Pt => ((0 : ℂ), y, YF 0 (.hitTime i j) y)) (𝓝 x)
      (𝓝 ((0 : ℂ), x, (0 : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds (tp4_tendsto_of_eq hτsl hτ0F))
  filter_upwards [hsF, hsB, tF, tB, mF, mB, nzF, nzB, vF, tY.eventually hFcEvF,
    tY.eventually hFcEvB, hjet, hmultJ, htimeJ] with y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14
  have aτF : AnalyticAt ℂ (fun ε : ℂ => YF ε (.hitTime i j) y) 0 :=
    AnalyticAt.comp (g := fun e : ℂ × P9Pt => YF e.1 (.hitTime i j) e.2)
      (f := fun ε : ℂ => (ε, y)) h3.self_of_nhds (analyticAt_id.prod analyticAt_const)
  have aτB : AnalyticAt ℂ (fun ε : ℂ => YB ε (.hitTime i j) y) 0 :=
    AnalyticAt.comp (g := fun e : ℂ × P9Pt => YB e.1 (.hitTime i j) e.2)
      (f := fun ε : ℂ => (ε, y)) h4.self_of_nhds (analyticAt_id.prod analyticAt_const)
  have aμF : AnalyticAt ℂ (fun ε : ℂ => YF ε (.multiplier i j false) y) 0 :=
    AnalyticAt.comp (g := fun e : ℂ × P9Pt => YF e.1 (.multiplier i j false) e.2)
      (f := fun ε : ℂ => (ε, y)) h5.self_of_nhds (analyticAt_id.prod analyticAt_const)
  have aμB : AnalyticAt ℂ (fun ε : ℂ => YB ε (.multiplier i j false) y) 0 :=
    AnalyticAt.comp (g := fun e : ℂ × P9Pt => YB e.1 (.multiplier i j false) e.2)
      (f := fun ε : ℂ => (ε, y)) h6.self_of_nhds (analyticAt_id.prod analyticAt_const)
  obtain ⟨cF, hcF⟩ := tp4_unit_family (fun ε => YF ε (.multiplier i j false) y) aμF
    h7.self_of_nhds
  obtain ⟨cB, hcB⟩ := tp4_unit_family (fun ε => YB ε (.multiplier i j false) y) aμB
    h8.self_of_nhds
  have acF : AnalyticAt ℂ (fun ε => (cF ε : ℂ)) 0 := aμF.congr (hcF.mono fun _ h => h.symm)
  have acB : AnalyticAt ℂ (fun ε => (cB ε : ℂ)) 0 := aμB.congr (hcB.mono fun _ h => h.symm)
  have hcd : jetTrunc N (fun ε => (cF ε : ℂ)) = jetTrunc N (fun ε => (cB ε : ℂ)) :=
    (tp4_jetTrunc_congr N hcF).trans (h13.trans (tp4_jetTrunc_congr N hcB).symm)
  have hFA : AnalyticAt ℂ (fun e : ℂ × ℂ => fun a b => FF e.1 y e.2 a b)
      ((0 : ℂ), YF 0 (.hitTime i j) y) :=
    AnalyticAt.pi (f := fun a (e : ℂ × ℂ) => fun b => FF e.1 y e.2 a b) fun a =>
      AnalyticAt.pi (f := fun b (e : ℂ × ℂ) => FF e.1 y e.2 a b) fun b =>
        AnalyticAt.comp (g := fun q : ℂ × P9Pt × ℂ => FF q.1 q.2.1 q.2.2 a b)
          (f := fun e : ℂ × ℂ => (e.1, y, e.2)) (h10 a b)
          (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
  have hHA : AnalyticAt ℂ (fun e : ℂ × ℂ => fun a b => FB e.1 y e.2 a b)
      ((0 : ℂ), YF 0 (.hitTime i j) y) :=
    AnalyticAt.pi (f := fun a (e : ℂ × ℂ) => fun b => FB e.1 y e.2 a b) fun a =>
      AnalyticAt.pi (f := fun b (e : ℂ × ℂ) => FB e.1 y e.2 a b) fun b =>
        AnalyticAt.comp (g := fun q : ℂ × P9Pt × ℂ => FB q.1 q.2.1 q.2.2 a b)
          (f := fun e : ℂ × ℂ => (e.1, y, e.2)) (h11 a b)
          (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
  have hres := hit N V hVo (fun e : ℂ × ℂ => fun a b => FF e.1 y e.2 a b)
    (fun e : ℂ × ℂ => fun a b => FB e.1 y e.2 a b) (fun ε => YF ε (.hitTime i j) y)
    (fun ε => YB ε (.hitTime i j) y) cF cB h9.self_of_nhds aτF aτB hFA hHA acF acB h14 hcd
    (fun t ht => funext fun a => funext fun b => h12 t ht a b) m n
  calc jetTrunc N (fun ε => YF ε (.optical i j false m n) y)
      = jetTrunc N (fun ε => opticalHitMatrix (fun _ : Unit => cF ε)
          (fun _ => YF ε (.hitTime i j) y)
          (fun t _ => (fun e : ℂ × ℂ => fun a b => FF e.1 y e.2 a b) (ε, t)) () m n) := by
        apply tp4_jetTrunc_congr N
        filter_upwards [h1, hcF] with ε hε hc
        refine hε.trans ?_
        show (!![1, 0; 0, YF ε (.multiplier i j false) y] * FF ε y (YF ε (.hitTime i j) y)) m n =
          (!![1, 0; 0, ((cF ε : ℂˣ) : ℂ)] * FF ε y (YF ε (.hitTime i j) y)) m n
        rw [hc]
    _ = jetTrunc N (fun ε => opticalHitMatrix (fun _ : Unit => cB ε)
          (fun _ => YB ε (.hitTime i j) y)
          (fun t _ => (fun e : ℂ × ℂ => fun a b => FB e.1 y e.2 a b) (ε, t)) () m n) := hres
    _ = jetTrunc N (fun ε => YB ε (.optical i j false m n) y) := by
        apply tp4_jetTrunc_congr N
        filter_upwards [h2, hcB] with ε hε hc
        refine Eq.trans ?_ hε.symm
        show (!![1, 0; 0, ((cB ε : ℂˣ) : ℂ)] * FB ε y (YB ε (.hitTime i j) y)) m n =
          (!![1, 0; 0, YB ε (.multiplier i j false) y] * FB ε y (YB ε (.hitTime i j) y)) m n
        rw [hc]

private theorem tp4_side_analytic {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {p : GenerationParam k} (hp : p ∈ base) (hTc : 0 ≤ Tc) (hbuf : HasCommonSkyBuffer D)
    (hA : ∀ s, StoredRayAnalyticOn base Tc D Y s) (i j : K5Chart) (m n : Fin 2) (x : P9Pt)
    (hx : CompactModelSkyOverlap i j x) (hcO : x ∈ D.core (.optical i j false m n))
    (hcM : x ∈ D.core (.multiplier i j false)) (hcT : x ∈ D.core (.hitTime i j))
    (hcC : ∀ q, x ∈ D.core (.contact i j q)) :
    TP4SideAnalytic (Y p) i j m n x := by
  have hx' := hx
  obtain ⟨hx1, -, hx3⟩ := hx'
  have hxc := tp4_compactSky_mem_chart hbuf i hx1
  have hx'c := tp4_compactSky_mem_chart hbuf j hx3
  obtain ⟨hpr, -, -, -, -, hchM, -, hball8, _, -, hm⟩ := hbuf
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) D.pointRadius := Metric.mem_ball_self hpr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tp4_analyticAt_slice (E := P9Pt) (parent := D.parent (.optical i j false m n))
      (Yc := fun p' ε => Y p' ε (.optical i j false m n)) (hA (.optical i j false m n)) hp hTc
      ((hm _).2.2.1 hcO)
  · exact tp4_analyticAt_slice (E := P9Pt) (parent := D.parent (.multiplier i j false))
      (Yc := fun p' ε => Y p' ε (.multiplier i j false)) (hA (.multiplier i j false)) hp hTc
      ((hm _).2.2.1 hcM)
  · exact tp4_analyticAt_slice (E := P9Pt) (parent := D.parent (.hitTime i j))
      (Yc := fun p' ε => Y p' ε (.hitTime i j)) (hA (.hitTime i j)) hp hTc ((hm _).2.2.1 hcT)
  · exact AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => Y p e.1 (.contact i j s) e.2) fun s =>
      tp4_analyticAt_slice (E := P9Pt) (parent := D.parent (.contact i j s))
        (Yc := fun p' ε => Y p' ε (.contact i j s)) (hA (.contact i j s)) hp hTc
        ((hm _).2.2.1 (hcC s))
  · exact AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => Y p e.1 (.moser i false s) e.2) fun s =>
      tp4_analyticAt_slice (E := P9Pt) (parent := D.parent (.moser i false s))
        (Yc := fun p' ε => Y p' ε (.moser i false s)) (hA (.moser i false s)) hp hTc
        ((hm _).2.2.1 (hchM i s hxc))
  · exact AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => Y p e.1 (.moser j false s) e.2) fun s =>
      tp4_analyticAt_slice (E := P9Pt) (parent := D.parent (.moser j false s))
        (Yc := fun p' ε => Y p' ε (.moser j false s)) (hA (.moser j false s)) hp hTc
        ((hm _).2.2.1 (hchM j s hx'c))
  · exact AnalyticAt.pi (f := fun s (e : ℂ × MPt) => Y p e.1 (.evaluation false s) e.2) fun s =>
      tp4_analyticAt_slice (E := MPt) (parent := D.parent (.evaluation false s))
        (Yc := fun p' ε => Y p' ε (.evaluation false s)) (hA (.evaluation false s)) hp hTc
        ((hm _).2.2.1 ((hball8 0 h0ball).1 false s))

/-- **Group 5, component `.optical i j false m n`.** For the successor normalizations (v009),
the germ comparisons of the multiplier (group 2) and of the hit time, and the native optical
agreement for every finite witness, give the germ comparison of the stored optical matrix
entry at every point of the compact overlap core. -/
private theorem tp4_launchOpticalSlices (tp_convex_inter_isPreconnected : T_6_3_tp_convex_inter_is_preconnected) (tp_fundamental_eqOn_of_frame_change : T_5_3_optical_fundamental_eq_on_same_potential → T_5_3_optical_potential_constant_frame_change → T_6_3_tp_fundamental_eq_on_of_frame_change) (tp_tangent_graph_native_frame_change_core : T_6_3_tp_tangent_graph_native_frame_change_core) {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change) (hit : T_6_3_optical_hit_jets)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (i j : K5Chart) (m n : Fin 2) (x : P9Pt) (hx : x ∈ StoredSkyCore (.optical i j false m n))
    (hMult : F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y))
    (hTime : F.X N p (.hitTime i j) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y))
    (hNative : ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        TP4NativeOpticalAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x) :
    F.X N p (.optical i j false m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false m n) y) := by
  have hxS : CompactModelSkyOverlap i j x := hx
  have hxM : x ∈ StoredSkyCore (.multiplier i j false) := hxS
  have hxT : x ∈ StoredSkyCore (.hitTime i j) := hxS
  have hxC : ∀ q, x ∈ StoredSkyCore (.contact i j q) := fun _ => hxS
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  -- finite side
  obtain ⟨-, hJoint, hFp⟩ := hF
  obtain ⟨hbuf, -, L, A₀, normalized, Y, hwit⟩ := hFp N p hpF
  have hNat := hNative L A₀ normalized Y hwit
  obtain ⟨-, -, -, -, -, hanal, hev, -, hX⟩ := hwit
  have hcoreF : ∀ s : StoredRayComponent, ∀ y, (p, y) ∈ F.nearby ×ˢ StoredSkyCore s →
      y ∈ (F.domain N p).core s := fun s y hy =>
    ((hJoint N s).2.2 (p, y) ((hJoint N s).2.1 hy)).2
  have cO : x ∈ (F.domain N p).core (.optical i j false m n) :=
    hcoreF (.optical i j false m n) x (Set.mk_mem_prod hpF hx)
  have cM : x ∈ (F.domain N p).core (.multiplier i j false) :=
    hcoreF (.multiplier i j false) x (Set.mk_mem_prod hpF hxM)
  have cT : x ∈ (F.domain N p).core (.hitTime i j) := hcoreF (.hitTime i j) x (Set.mk_mem_prod hpF hxT)
  have cC : ∀ q, x ∈ (F.domain N p).core (.contact i j q) := fun q =>
    hcoreF (.contact i j q) x (Set.mk_mem_prod hpF (hxC q))
  have hbuf' := hbuf
  obtain ⟨-, -, -, -, -, -, -, -, _, -, hm⟩ := hbuf'
  have anF : TP4SideAnalytic Y i j m n x :=
    tp4_side_analytic (base := Set.univ) (Tc := 0) (Y := fun _ => Y) (p := 0) (Set.mem_univ _)
      le_rfl hbuf hanal i j m n x hxS cO cM cT cC
  have hevF : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ phys : RayTuple K5Chart,
      IsLaunchChartNormalization P (F.domain N p) (Y ε) phys (normalized ε) ∧
      IsStoredRayGeometry (F.domain N p) (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P (F.domain N p) (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage (F.domain N p) (Y ε) (normalized ε) ∧
      CentralHitTimeStorage (F.domain N p) (Y ε) := by
    filter_upwards [hev] with ε hε
    obtain ⟨-, hN, -, hG, hFr, hC, -, -, -, hH⟩ := hε
    exact ⟨_, hN, hG, hFr, hC, hH⟩
  -- analytic side
  obtain ⟨-, hBbuf, hTc, -, hcoreB, hanB, -, -, hper⟩ := hB
  have hTcpos : 0 < B.Tc := lt_trans zero_lt_one hTc
  have anB : TP4SideAnalytic (B.Y p) i j m n x :=
    tp4_side_analytic hpB hTcpos.le hBbuf hanB i j m n x hxS (hcoreB (.optical i j false m n) hx)
      (hcoreB (.multiplier i j false) hxM) (hcoreB (.hitTime i j) hxT)
      (fun q => hcoreB (.contact i j q) (hxC q))
  have hevB : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ phys : RayTuple K5Chart,
      IsLaunchChartNormalization P B.D (B.Y p ε) phys (B.ray p ε) ∧
      IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) ∧
      IsLaunchFreshStoredOptics P B.D (B.Y p ε) (B.ray p ε) (W.metric p ε) ∧
      IsActualCentralStorage B.D (B.Y p ε) (B.ray p ε) ∧
      CentralHitTimeStorage B.D (B.Y p ε) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hTcpos] with ε hε
    obtain ⟨-, -, hN, -, hG, -, hC, hFr, -, -, -, -, hH, -⟩ := hper p hpB ε hε
    exact ⟨_, hN, hG, hFr, hC, hH⟩
  -- the input jets
  have hmJ : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => Y ε (.multiplier i j false) y) =
      jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y) := by
    filter_upwards [hMult, ((hm (.multiplier i j false)).2.1).mem_nhds cM] with y h1 h2
    exact (hX (.multiplier i j false) y h2).symm.trans h1
  have htJ : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => Y ε (.hitTime i j) y) =
      jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y) := by
    filter_upwards [hTime, ((hm (.hitTime i j)).2.1).mem_nhds cT] with y h1 h2
    exact (hX (.hitTime i j) y h2).symm.trans h1
  have hjets := (tp4_optical_jets_of_sides tp_convex_inter_isPreconnected tp_fundamental_eqOn_of_frame_change tp_tangent_graph_native_frame_change_core) uniq fc hit N hbuf hBbuf hevF hevB i j m n x hxS anF
    anB hNat hmJ htJ
  filter_upwards [hjets, ((hm (.optical i j false m n)).2.1).mem_nhds cO] with y h1 h2
  exact (hX (.optical i j false m n) y h2).trans h1

/-- The card `T_6_3_tp4_launch_optical_slices`. -/
theorem S_6_3_tp4_launch_optical_slices_v1
    (h1 : T_6_3_tp_convex_inter_is_preconnected)
    (h2 : T_6_3_tp_fundamental_eq_on_of_frame_change)
    (h3 : T_6_3_tp_tangent_graph_native_frame_change_core)
    (h4 : T_5_3_optical_fundamental_eq_on_same_potential)
    (h5 : T_5_3_optical_potential_constant_frame_change)
    (h6 : T_6_3_optical_hit_jets) :
    T_6_3_tp4_launch_optical_slices := by
  unfold T_6_3_tp4_launch_optical_slices
  intro k P a E F W B hF hB N p hp i j m n x hx hMult hTime hNative
  exact @tp4_launchOpticalSlices h1 (fun _ _ => h2) h3 k P a E F W B h4 h5 h6 hF hB N p hp i j m n x hx hMult hTime hNative

end ProjectiveTwistorEinsteinGerms.Cards
