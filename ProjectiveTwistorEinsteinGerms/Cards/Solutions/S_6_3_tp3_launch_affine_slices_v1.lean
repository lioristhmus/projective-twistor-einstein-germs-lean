module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp3_launch_affine_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tp3a_p57Adapt_apply_zero_one {R : Type} [CommRing R] {Zi Zj : Type} (φ : Zj → Zi)
    (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R) (z : Zj) :
    p57Adapt φ si sj B z 0 1 =
      B z 0 1 * (((sj z).1⁻¹ : Rˣ) : R) * (((si (φ z)).1⁻¹ : Rˣ) : R) := by
  have key : ∀ a b c d a' b' c' d' : R, a = a' → b = b' → c = c' → d = d' →
      !![a, b; c, d] = !![a', b'; c', d'] := by
    intro a b c d a' b' c' d' h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have e01 : ∀ a b c d : R, !![a, b; c, d] 0 1 = b := fun _ _ _ _ => rfl
  have hinv : ∀ s : P57State R,
      (p57Frame s)⁻¹ = !![((s.1⁻¹ : Rˣ) : R), 0; -s.2, (s.1 : R)] := by
    intro s
    apply Matrix.inv_eq_left_inv
    rw [p57Frame, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact key _ _ _ _ _ _ _ _ (by rw [Units.inv_mul]; ring) (by ring) (by ring)
      (by rw [Units.mul_inv]; ring)
  have h01 : ∀ (u v : Rˣ) (a b b00 b01 b10 b11 : R),
      (!![((u⁻¹ : Rˣ) : R), 0; -a, (u : R)] * !![b00, b01; b10, b11] *
        !![(v : R), 0; b, ((v⁻¹ : Rˣ) : R)]) 0 1 =
        b01 * ((v⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) := by
    intro u v a b b00 b01 b10 b11
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, e01]
    ring
  have h := h01 (si (φ z)).1 (sj z).1 (si (φ z)).2 (sj z).2 (B z 0 0) (B z 0 1) (B z 1 0)
    (B z 1 1)
  rw [← Matrix.eta_fin_two (B z)] at h
  unfold p57Adapt
  rw [hinv]
  exact h

/-- **Pointwise (successor fresh optics).** The stored affine components are the fixed formula of
Proposition 5.7, and both Cauchy values in it are nonzero. -/
private theorem tp3_storedAffine_formula {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField}
    (hG : IsStoredRayGeometry D Y S) (hFr : IsLaunchFreshStoredOptics P D Y S g)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ S.2.1 i j)
    (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) D.affineRadius) :
    (∀ q : Fin 5, Y (.affine i j q.castSucc) (z, t) = Y (.contact i j q) z) ∧
    Y (.affine i j (Fin.last 5)) (z, t) =
      (Y (.multiplier i j false) z)⁻¹ *
        (t - storedOptical Y i j false z 0 1 /
          (Y (.cauchy i 0) z * Y (.cauchy j 0) (storedPoint Y i j z))) ∧
    Y (.cauchy i 0) z ≠ 0 ∧ Y (.cauchy j 0) (storedPoint Y i j z) ≠ 0 := by
  obtain ⟨_, _, φ, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, -, -, hrel⟩ := hG
  obtain ⟨hφ, hc, -⟩ := hrel i j z hz
  obtain ⟨_, _, _, _, _, _, _, _, _, unit, si, sj, -, -, -, -, -, -, -, hunit, -, -, -,
    hsi, hsj, -, haff, -⟩ := hFr i j z hz
  obtain ⟨hpt, hlast⟩ := haff t ht
  have ha : ((si z).1 : ℂ) = Y (.cauchy i 0) z := by
    have h0 := congrFun hsi 0
    simpa [p57Column] using h0
  have hb : ((sj (φ i j z)).1 : ℂ) = Y (.cauchy j 0) (storedPoint Y i j z) := by
    have h0 := congrFun hsj 0
    rw [← hφ]
    simpa [p57Column] using h0
  have hu : (unit : ℂ) = Y (.multiplier i j false) z := hunit.trans hc
  refine ⟨fun q => ?_, ?_, ?_, ?_⟩
  · rw [hpt q]
    exact congrFun hφ q
  · rw [hlast]
    simp only [p57AffineMap, p57Translation]
    rw [tp3a_p57Adapt_apply_zero_one]
    simp only [Units.val_inv_eq_inv_val, ha, hb, hu]
    ring
  · rw [← ha]
    exact Units.ne_zero _
  · rw [← hb]
    exact Units.ne_zero _

private theorem tp3a_analyticAt_slice {k : ℕ} {E : Type} [NormedAddCommGroup E]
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

private theorem tp3a_jetTrunc_congr (N : ℕ) {f g : ℂ → ℂ}
    (h : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε = g ε) : jetTrunc N f = jetTrunc N g := by
  have hfg : f =ᶠ[𝓝 (0 : ℂ)] g := h
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold ampTaylorCoeff
  rw [hfg.iteratedDeriv_eq n]

private theorem tp3a_overlap_open {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hG : IsStoredRayGeometry D Y S) (i j : K5Chart) :
    IsOpen (S.2.1 i j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  exact (hAtlas.2.1 i j).1

private theorem tp3a_central {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hdr : 1 < D.directionRadius) (hG : IsStoredRayGeometry D Y S)
    (hC : IsActualCentralStorage D Y S) {i j : K5Chart} {x : P9Pt}
    (hx : CompactModelSkyOverlap i j x) :
    x ∈ S.2.1 i j ∧ storedPoint Y i j x = k5Transition i j x ∧
      Y (.multiplier i j false) x ≠ 0 := by
  have hmo : ModelSkyOverlap D i j x := by
    obtain ⟨⟨hs, h2, h4⟩, hov', ⟨hs', h2', h4'⟩⟩ := hx
    unfold ModelSkyOverlap ModelSkyIn
    exact ⟨⟨hs, h2.trans_lt hdr, h4.trans_lt hdr⟩, hov',
      ⟨hs', h2'.trans_lt hdr, h4'.trans_lt hdr⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, -, -, hrel⟩ := hG
  obtain ⟨-, -, -, -, -, -, hov⟩ := hC
  obtain ⟨hxO, hφ⟩ := hov i j x hmo
  obtain ⟨hφs, -, hmul, -⟩ := hrel i j x hxO
  refine ⟨hxO, hφs.symm.trans hφ, ?_⟩
  intro h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

private theorem tp3a_ev_swap {X : Type} [PseudoMetricSpace X] {Φ : ℂ × X → Prop} {x : X}
    (h : ∀ᶠ q in 𝓝 ((0 : ℂ), x), Φ q) : ∀ᶠ y in 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℂ), Φ (ε, y) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with ε hε
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hε) (Metric.mem_ball.mp hy)

private theorem tp3a_tendsto_of_eq {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} {x : X} {z : Z} (hf : ContinuousAt f x) (h : f x = z) :
    Tendsto f (𝓝 x) (𝓝 z) := by
  subst h
  exact hf.tendsto

private theorem tp3a_eventually_eq_slices {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f g : ℂ × X → ℂ} {x : X}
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
  have hslice : ∀ φ : ℂ × X → ℂ, (∀ z : ℂ × X, dist z (0, x) < r → AnalyticAt ℂ φ z) →
      AnalyticOnNhd ℂ (fun y' => φ (ε, y')) (Metric.ball x r) := by
    intro φ hφ y' hy'
    have hz : dist (ε, y') ((0 : ℂ), x) < r := by
      rw [Prod.dist_eq]
      exact max_lt hεr (Metric.mem_ball.mp hy')
    exact AnalyticAt.comp (g := φ) (f := fun y'' : X => (ε, y'')) (hφ _ hz)
      (analyticAt_const.prod analyticAt_id)
  have hEq := (hslice f (fun z hz => (hfg hz).1)).eqOn_of_preconnected_of_eventuallyEq
    (hslice g (fun z hz => (hfg hz).2)) (convex_ball x r).isPreconnected
    (Metric.mem_ball_self hr) (hh hεδ)
  exact hEq hy

private theorem tp3a_phi_analytic {t : ℂ} {v : Fin 4 → ℂ} (h0 : v 0 ≠ 0) (h2 : v 2 ≠ 0)
    (h3 : v 3 ≠ 0) :
    AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => tp3aPhi q.1 q.2) (t, v) := by
  have p : ∀ k : Fin 4, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => q.2 k) (t, v) := fun k =>
    AnalyticAt.comp (g := fun u : Fin 4 → ℂ => u k) (f := fun q : ℂ × (Fin 4 → ℂ) => q.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).analyticAt _)
      analyticAt_snd
  exact ((p 0).inv h0).mul (analyticAt_fst.sub ((p 1).div ((p 2).mul (p 3))
    (mul_ne_zero h2 h3)))

private theorem tp3a_vec_analytic {Yf : ℂ → StoredRayTuple ℂ} {i j : K5Chart} {x : P9Pt}
    (aM : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.multiplier i j false) e.2) ((0 : ℂ), x))
    (aO : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.optical i j false 0 1) e.2) ((0 : ℂ), x))
    (aI : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy i 0) e.2) ((0 : ℂ), x))
    (aJ : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy j 0) e.2)
      ((0 : ℂ), storedPoint (Yf 0) i j x))
    (aC : ∀ q, AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.contact i j q) e.2) ((0 : ℂ), x)) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => tp3aVec Yf i j e.1 e.2) ((0 : ℂ), x) := by
  have aSp : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedPoint (Yf e.1) i j e.2) ((0 : ℂ), x) :=
    AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => Yf e.1 (.contact i j s) e.2) aC
  have aB : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy j 0) (storedPoint (Yf e.1) i j e.2))
      ((0 : ℂ), x) :=
    AnalyticAt.comp (g := fun e : ℂ × P9Pt => Yf e.1 (.cauchy j 0) e.2)
      (f := fun e : ℂ × P9Pt => (e.1, storedPoint (Yf e.1) i j e.2)) aJ (analyticAt_fst.prod aSp)
  refine AnalyticAt.pi (f := fun k (e : ℂ × P9Pt) => tp3aVec Yf i j e.1 e.2 k) fun k => ?_
  fin_cases k
  · show AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.multiplier i j false) e.2) ((0 : ℂ), x)
    exact aM
  · show AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.optical i j false 0 1) e.2) ((0 : ℂ), x)
    exact aO
  · show AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy i 0) e.2) ((0 : ℂ), x)
    exact aI
  · show AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy j 0)
      (storedPoint (Yf e.1) i j e.2)) ((0 : ℂ), x)
    exact aB

/-- **One side.** Near a core point `(x, 0)`, the stored affine components are, slice by slice in
the amplitude, the contact coordinates and the formula `tp3aPhi t (tp3aVec …)`; the stored values
entering the formula are nonzero at amplitude zero near `x`. -/
private theorem tp3_affine_side_slices {P : GenerationPresentation} {D : GenerationDomains}
    {Yf : ℂ → StoredRayTuple ℂ} {Sf : ℂ → RayTuple K5Chart} {gf : ℂ → MetricField}
    (hdr : 1 < D.directionRadius) (har : 0 < D.affineRadius)
    (hev : ∀ᶠ ε in 𝓝 (0 : ℂ), IsStoredRayGeometry D (Yf ε) (Sf ε) ∧
      IsLaunchFreshStoredOptics P D (Yf ε) (Sf ε) (gf ε) ∧ IsActualCentralStorage D (Yf ε) (Sf ε))
    (i j : K5Chart) (x : P9Pt) (hx : CompactModelSkyOverlap i j x)
    (aA : ∀ s, AnalyticAt ℂ (fun e : ℂ × (P9Pt × ℂ) => Yf e.1 (.affine i j s) e.2)
      ((0 : ℂ), (x, (0 : ℂ))))
    (aM : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.multiplier i j false) e.2) ((0 : ℂ), x))
    (aO : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.optical i j false 0 1) e.2) ((0 : ℂ), x))
    (aI : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy i 0) e.2) ((0 : ℂ), x))
    (aJ : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy j 0) e.2)
      ((0 : ℂ), k5Transition i j x))
    (aC : ∀ q, AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.contact i j q) e.2) ((0 : ℂ), x)) :
    storedPoint (Yf 0) i j x = k5Transition i j x ∧
    (∀ᶠ y in 𝓝 x, tp3aVec Yf i j 0 y 0 ≠ 0 ∧ tp3aVec Yf i j 0 y 2 ≠ 0 ∧
      tp3aVec Yf i j 0 y 3 ≠ 0) ∧
    (∀ᶠ y in 𝓝 x, AnalyticAt ℂ (fun ε => tp3aVec Yf i j ε y) 0) ∧
    (∀ᶠ y in 𝓝 x, AnalyticAt ℂ (fun ε => storedPoint (Yf ε) i j y) 0) ∧
    (∀ᶠ w in 𝓝 (k5Transition i j x),
      AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy j 0) e.2) ((0 : ℂ), w)) ∧
    Tendsto (fun y => storedPoint (Yf 0) i j y) (𝓝 x) (𝓝 (k5Transition i j x)) ∧
    (∀ q : Fin 5, ∀ᶠ w in 𝓝 (x, (0 : ℂ)), ∀ᶠ ε in 𝓝 (0 : ℂ),
      Yf ε (.affine i j q.castSucc) w = Yf ε (.contact i j q) w.1) ∧
    ∀ᶠ w in 𝓝 (x, (0 : ℂ)), ∀ᶠ ε in 𝓝 (0 : ℂ),
      Yf ε (.affine i j (Fin.last 5)) w = tp3aPhi w.2 (tp3aVec Yf i j ε w.1) := by
  obtain ⟨hG0, hFr0, hC0⟩ := hev.self_of_nhds
  obtain ⟨hxO0, hsp0, hm0⟩ := tp3a_central hdr hG0 hC0 hx
  obtain ⟨-, -, hI0, hJ0⟩ := tp3_storedAffine_formula hG0 hFr0 i j x hxO0 0
    (Metric.mem_ball_self har)
  rw [hsp0] at hJ0
  have aJ' : AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy j 0) e.2)
      ((0 : ℂ), storedPoint (Yf 0) i j x) := by
    rw [hsp0]
    exact aJ
  have aV := tp3a_vec_analytic aM aO aI aJ' aC
  have hv0 : tp3aVec Yf i j 0 x 0 ≠ 0 ∧ tp3aVec Yf i j 0 x 2 ≠ 0 ∧ tp3aVec Yf i j 0 x 3 ≠ 0 := by
    refine ⟨hm0, hI0, ?_⟩
    show Yf 0 (.cauchy j 0) (storedPoint (Yf 0) i j x) ≠ 0
    rw [hsp0]
    exact hJ0
  have hnz : ∀ k : Fin 4, tp3aVec Yf i j 0 x k ≠ 0 →
      ∀ᶠ e in 𝓝 ((0 : ℂ), x), tp3aVec Yf i j e.1 e.2 k ≠ 0 := fun k hk =>
    ((continuous_apply k).continuousAt.comp aV.continuousAt).eventually_ne hk
  have hnzy : ∀ᶠ y in 𝓝 x, tp3aVec Yf i j 0 y 0 ≠ 0 ∧ tp3aVec Yf i j 0 y 2 ≠ 0 ∧
      tp3aVec Yf i j 0 y 3 ≠ 0 :=
    (tp3a_ev_swap ((hnz 0 hv0.1).and ((hnz 2 hv0.2.1).and (hnz 3 hv0.2.2)))).mono
      fun _ hy => hy.self_of_nhds
  have aSp : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedPoint (Yf e.1) i j e.2) ((0 : ℂ), x) :=
    AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => Yf e.1 (.contact i j s) e.2) aC
  have E1 : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (fun ε => tp3aVec Yf i j ε y) 0 :=
    (tp3a_ev_swap aV.eventually_analyticAt).mono fun y hy =>
      AnalyticAt.comp (g := fun e : ℂ × P9Pt => tp3aVec Yf i j e.1 e.2)
        (f := fun ε : ℂ => (ε, y)) hy.self_of_nhds (analyticAt_id.prod analyticAt_const)
  have E2 : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (fun ε => storedPoint (Yf ε) i j y) 0 :=
    (tp3a_ev_swap aSp.eventually_analyticAt).mono fun y hy =>
      AnalyticAt.comp (g := fun e : ℂ × P9Pt => storedPoint (Yf e.1) i j e.2)
        (f := fun ε : ℂ => (ε, y)) hy.self_of_nhds (analyticAt_id.prod analyticAt_const)
  have E3 : ∀ᶠ w in 𝓝 (k5Transition i j x),
      AnalyticAt ℂ (fun e : ℂ × P9Pt => Yf e.1 (.cauchy j 0) e.2) ((0 : ℂ), w) :=
    (tp3a_ev_swap aJ.eventually_analyticAt).mono fun _ hw => hw.self_of_nhds
  have E4 : Tendsto (fun y => storedPoint (Yf 0) i j y) (𝓝 x) (𝓝 (k5Transition i j x)) :=
    tp3a_tendsto_of_eq (aSp.continuousAt.comp (f := fun y : P9Pt => ((0 : ℂ), y))
      (continuous_const.prodMk continuous_id).continuousAt) hsp0
  -- the common neighbourhoods of the stored formula
  have hform : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ w in 𝓝 (x, (0 : ℂ)),
      (∀ q : Fin 5, Yf ε (.affine i j q.castSucc) w = Yf ε (.contact i j q) w.1) ∧
      Yf ε (.affine i j (Fin.last 5)) w = tp3aPhi w.2 (tp3aVec Yf i j ε w.1) := by
    filter_upwards [hev] with ε hε
    obtain ⟨hG, hFr, hC⟩ := hε
    have hO : ∀ᶠ w : P9Pt × ℂ in 𝓝 (x, (0 : ℂ)), w.1 ∈ (Sf ε).2.1 i j :=
      continuousAt_fst.preimage_mem_nhds
        ((tp3a_overlap_open hG i j).mem_nhds (tp3a_central hdr hG hC hx).1)
    have hT : ∀ᶠ w : P9Pt × ℂ in 𝓝 (x, (0 : ℂ)), w.2 ∈ Metric.ball (0 : ℂ) D.affineRadius :=
      continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) har)
    filter_upwards [hO, hT] with w hw ht
    obtain ⟨hpt, hlast, -, -⟩ := tp3_storedAffine_formula hG hFr i j w.1 hw w.2 ht
    exact ⟨hpt, hlast⟩
  have a21 : AnalyticAt ℂ (fun e : ℂ × (P9Pt × ℂ) => e.2.1) ((0 : ℂ), (x, (0 : ℂ))) :=
    AnalyticAt.comp (g := fun w : P9Pt × ℂ => w.1) (f := fun e : ℂ × (P9Pt × ℂ) => e.2)
      analyticAt_fst analyticAt_snd
  have a22 : AnalyticAt ℂ (fun e : ℂ × (P9Pt × ℂ) => e.2.2) ((0 : ℂ), (x, (0 : ℂ))) :=
    AnalyticAt.comp (g := fun w : P9Pt × ℂ => w.2) (f := fun e : ℂ × (P9Pt × ℂ) => e.2)
      analyticAt_snd analyticAt_snd
  have hcast : ∀ q : Fin 5, ∀ᶠ w in 𝓝 (x, (0 : ℂ)), ∀ᶠ ε in 𝓝 (0 : ℂ),
      Yf ε (.affine i j q.castSucc) w = Yf ε (.contact i j q) w.1 := by
    intro q
    have aCq : AnalyticAt ℂ (fun e : ℂ × (P9Pt × ℂ) => Yf e.1 (.contact i j q) e.2.1)
        ((0 : ℂ), (x, (0 : ℂ))) :=
      AnalyticAt.comp (g := fun e : ℂ × P9Pt => Yf e.1 (.contact i j q) e.2)
        (f := fun e : ℂ × (P9Pt × ℂ) => (e.1, e.2.1)) (aC q)
        (analyticAt_fst.prod a21)
    exact tp3a_eventually_eq_slices (aA q.castSucc) aCq
      (hform.mono fun _ h => h.mono fun _ hw => hw.1 q)
  have aG : AnalyticAt ℂ (fun e : ℂ × (P9Pt × ℂ) => tp3aPhi e.2.2 (tp3aVec Yf i j e.1 e.2.1))
      ((0 : ℂ), (x, (0 : ℂ))) :=
    AnalyticAt.comp (g := fun q : ℂ × (Fin 4 → ℂ) => tp3aPhi q.1 q.2)
      (f := fun e : ℂ × (P9Pt × ℂ) => (e.2.2, tp3aVec Yf i j e.1 e.2.1))
      (tp3a_phi_analytic hv0.1 hv0.2.1 hv0.2.2)
      (a22.prod (AnalyticAt.comp (g := fun e : ℂ × P9Pt => tp3aVec Yf i j e.1 e.2)
        (f := fun e : ℂ × (P9Pt × ℂ) => (e.1, e.2.1)) aV
        (analyticAt_fst.prod a21)))
  have hlast := tp3a_eventually_eq_slices (aA (Fin.last 5)) aG
    (hform.mono fun _ h => h.mono fun _ hw => hw.2)
  exact ⟨hsp0, hnzy, E1, E2, E3, E4, hcast, hlast⟩

/-- **Group 5, component `.affine i j s`.** For the successor normalizations, the germ comparisons
of the contact maps and the multiplier (group 2), of the entry `(0, 1)` of `.optical i j false`
(block TP3), and of the Cauchy values `.cauchy i 0`, `.cauchy j 0` (block TO) give the germ
comparison of the stored affine components at every point of their core. -/
private theorem tp3_launchAffineSlices {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (comp : T_6_jet_multivariate_comp_congruent)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (i j : K5Chart) (s : Fin 6) (x : P9Pt)
    (hx : ((x, (0 : ℂ)) : P9Pt × ℂ) ∈ StoredSkyCore (.affine i j s))
    (hContact : ∀ q : Fin 5, F.X N p (.contact i j q) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j q) y))
    (hMult : F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y))
    (hOpt : F.X N p (.optical i j false 0 1) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false 0 1) y))
    (hCi : F.X N p (.cauchy i 0) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 0) y))
    (hCj : F.X N p (.cauchy j 0) =ᶠ[𝓝 (k5Transition i j x)]
      fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy j 0) y)) :
    F.X N p (.affine i j s) =ᶠ[𝓝 (x, (0 : ℂ))]
      fun w => jetTrunc N (fun ε => B.Y p ε (.affine i j s) w) := by
  have hxS : CompactModelSkyOverlap i j x := hx.1
  have hx' := hxS
  obtain ⟨hx1, -, hx3⟩ := hx'
  have kA : ∀ s', ((x, (0 : ℂ)) : P9Pt × ℂ) ∈ StoredSkyCore (.affine i j s') := fun _ => ⟨hxS, rfl⟩
  have kM : x ∈ StoredSkyCore (.multiplier i j false) := hxS
  have kO : x ∈ StoredSkyCore (.optical i j false 0 1) := hxS
  have kI : x ∈ StoredSkyCore (.cauchy i 0) := hx1
  have kJ : k5Transition i j x ∈ StoredSkyCore (.cauchy j 0) := hx3
  have kC : ∀ q, x ∈ StoredSkyCore (.contact i j q) := fun _ => hxS
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  -- finite side
  obtain ⟨-, hJoint, hFp⟩ := hF
  obtain ⟨hbuf, -, L, _, normalized, Y, -, -, -, -, -, hanal, hev, -, hX⟩ := hFp N p hpF
  have cA : ∀ s', ((x, (0 : ℂ)) : P9Pt × ℂ) ∈ (F.domain N p).core (.affine i j s') := fun s' =>
    ((hJoint N (.affine i j s')).2.2 (p, (x, 0))
      ((hJoint N (.affine i j s')).2.1 (Set.mk_mem_prod hpF (kA s')))).2
  have cM : x ∈ (F.domain N p).core (.multiplier i j false) :=
    ((hJoint N (.multiplier i j false)).2.2 (p, x)
      ((hJoint N (.multiplier i j false)).2.1 (Set.mk_mem_prod hpF kM))).2
  have cO : x ∈ (F.domain N p).core (.optical i j false 0 1) :=
    ((hJoint N (.optical i j false 0 1)).2.2 (p, x)
      ((hJoint N (.optical i j false 0 1)).2.1 (Set.mk_mem_prod hpF kO))).2
  have cI : x ∈ (F.domain N p).core (.cauchy i 0) :=
    ((hJoint N (.cauchy i 0)).2.2 (p, x) ((hJoint N (.cauchy i 0)).2.1 (Set.mk_mem_prod hpF kI))).2
  have cJ : k5Transition i j x ∈ (F.domain N p).core (.cauchy j 0) :=
    ((hJoint N (.cauchy j 0)).2.2 (p, k5Transition i j x)
      ((hJoint N (.cauchy j 0)).2.1 (Set.mk_mem_prod hpF kJ))).2
  have cC : ∀ q, x ∈ (F.domain N p).core (.contact i j q) := fun q =>
    ((hJoint N (.contact i j q)).2.2 (p, x)
      ((hJoint N (.contact i j q)).2.1 (Set.mk_mem_prod hpF (kC q)))).2
  obtain ⟨-, hdr, har, -, -, -, -, -, _, -, hm⟩ := hbuf
  have sF := tp3_affine_side_slices (P := P) (gf := L.metric) (Sf := normalized) hdr har
    (by
      filter_upwards [hev] with ε hε
      obtain ⟨-, -, -, hG, hFr, hC, -⟩ := hε
      exact ⟨hG, hFr, hC⟩)
    i j x hxS
    (fun s' => tp3a_analyticAt_slice (E := P9Pt × ℂ) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.affine i j s')) (Yc := fun _ ε => Y ε (.affine i j s'))
      (hanal (.affine i j s')) (p := 0) (Set.mem_univ _) le_rfl
      ((hm (.affine i j s')).2.2.1 (cA s')))
    (tp3a_analyticAt_slice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.multiplier i j false))
      (Yc := fun _ ε => Y ε (.multiplier i j false)) (hanal (.multiplier i j false)) (p := 0)
      (Set.mem_univ _) le_rfl ((hm (.multiplier i j false)).2.2.1 cM))
    (tp3a_analyticAt_slice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.optical i j false 0 1))
      (Yc := fun _ ε => Y ε (.optical i j false 0 1)) (hanal (.optical i j false 0 1)) (p := 0)
      (Set.mem_univ _) le_rfl ((hm (.optical i j false 0 1)).2.2.1 cO))
    (tp3a_analyticAt_slice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.cauchy i 0))
      (Yc := fun _ ε => Y ε (.cauchy i 0)) (hanal (.cauchy i 0)) (p := 0)
      (Set.mem_univ _) le_rfl ((hm (.cauchy i 0)).2.2.1 cI))
    (tp3a_analyticAt_slice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.cauchy j 0))
      (Yc := fun _ ε => Y ε (.cauchy j 0)) (hanal (.cauchy j 0)) (p := 0)
      (Set.mem_univ _) le_rfl ((hm (.cauchy j 0)).2.2.1 cJ))
    (fun q => tp3a_analyticAt_slice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.contact i j q))
      (Yc := fun _ ε => Y ε (.contact i j q)) (hanal (.contact i j q)) (p := 0)
      (Set.mem_univ _) le_rfl ((hm (.contact i j q)).2.2.1 (cC q)))
  -- analytic side
  obtain ⟨-, hBbuf, hTc, -, hcoreB, hanB, -, -, hper⟩ := hB
  obtain ⟨-, hdrB, harB, -, -, -, -, -, _, -, hmB⟩ := hBbuf
  have hTcpos : 0 < B.Tc := lt_trans zero_lt_one hTc
  have sB := tp3_affine_side_slices (P := P) (gf := W.metric p) (Sf := B.ray p) hdrB harB
    (by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hTcpos] with ε hε
      obtain ⟨-, -, -, -, hG, -, hC, hFr, -⟩ := hper p hpB ε hε
      exact ⟨hG, hFr, hC⟩)
    i j x hxS
    (fun s' => tp3a_analyticAt_slice (E := P9Pt × ℂ) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.affine i j s')) (Yc := fun p' ε => B.Y p' ε (.affine i j s'))
      (hanB (.affine i j s')) hpB hTcpos.le
      ((hmB (.affine i j s')).2.2.1 (hcoreB (.affine i j s') (kA s'))))
    (tp3a_analyticAt_slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.multiplier i j false))
      (Yc := fun p' ε => B.Y p' ε (.multiplier i j false)) (hanB (.multiplier i j false)) hpB
      hTcpos.le ((hmB (.multiplier i j false)).2.2.1 (hcoreB (.multiplier i j false) kM)))
    (tp3a_analyticAt_slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.optical i j false 0 1))
      (Yc := fun p' ε => B.Y p' ε (.optical i j false 0 1)) (hanB (.optical i j false 0 1)) hpB
      hTcpos.le ((hmB (.optical i j false 0 1)).2.2.1 (hcoreB (.optical i j false 0 1) kO)))
    (tp3a_analyticAt_slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.cauchy i 0))
      (Yc := fun p' ε => B.Y p' ε (.cauchy i 0)) (hanB (.cauchy i 0)) hpB
      hTcpos.le ((hmB (.cauchy i 0)).2.2.1 (hcoreB (.cauchy i 0) kI)))
    (tp3a_analyticAt_slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.cauchy j 0))
      (Yc := fun p' ε => B.Y p' ε (.cauchy j 0)) (hanB (.cauchy j 0)) hpB
      hTcpos.le ((hmB (.cauchy j 0)).2.2.1 (hcoreB (.cauchy j 0) kJ)))
    (fun q => tp3a_analyticAt_slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.contact i j q))
      (Yc := fun p' ε => B.Y p' ε (.contact i j q)) (hanB (.contact i j q)) hpB
      hTcpos.le ((hmB (.contact i j q)).2.2.1 (hcoreB (.contact i j q) (kC q))))
  obtain ⟨-, hnzF, E1F, E2F, E3F, E4F, hcF, hlF⟩ := sF
  obtain ⟨-, -, E1B, E2B, E3B, -, hcB, hlB⟩ := sB
  -- the input jets near `x`
  have jC : ∀ q : Fin 5, ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => Y ε (.contact i j q) y) =
      jetTrunc N (fun ε => B.Y p ε (.contact i j q) y) := fun q => by
    filter_upwards [hContact q, ((hm (.contact i j q)).2.1).mem_nhds (cC q)] with y h1 h2
    exact (hX (.contact i j q) y h2).symm.trans h1
  have jM : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => Y ε (.multiplier i j false) y) =
      jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y) := by
    filter_upwards [hMult, ((hm (.multiplier i j false)).2.1).mem_nhds cM] with y h1 h2
    exact (hX (.multiplier i j false) y h2).symm.trans h1
  have jO : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => Y ε (.optical i j false 0 1) y) =
      jetTrunc N (fun ε => B.Y p ε (.optical i j false 0 1) y) := by
    filter_upwards [hOpt, ((hm (.optical i j false 0 1)).2.1).mem_nhds cO] with y h1 h2
    exact (hX (.optical i j false 0 1) y h2).symm.trans h1
  have jI : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => Y ε (.cauchy i 0) y) =
      jetTrunc N (fun ε => B.Y p ε (.cauchy i 0) y) := by
    filter_upwards [hCi, ((hm (.cauchy i 0)).2.1).mem_nhds cI] with y h1 h2
    exact (hX (.cauchy i 0) y h2).symm.trans h1
  have jJ : ∀ᶠ y in 𝓝 (k5Transition i j x), jetTrunc N (fun ε => Y ε (.cauchy j 0) y) =
      jetTrunc N (fun ε => B.Y p ε (.cauchy j 0) y) := by
    filter_upwards [hCj, ((hm (.cauchy j 0)).2.1).mem_nhds cJ] with y h1 h2
    exact (hX (.cauchy j 0) y h2).symm.trans h1
  have tfst : Tendsto (fun w : P9Pt × ℂ => w.1) (𝓝 (x, (0 : ℂ))) (𝓝 x) :=
    continuous_fst.continuousAt.tendsto
  clear hx
  induction s using Fin.lastCases with
  | last =>
    filter_upwards [hlF, hlB, tfst.eventually hnzF, tfst.eventually E1F, tfst.eventually E1B,
      tfst.eventually E2F, tfst.eventually E2B,
      tfst.eventually (E4F.eventually ((E3F.and (E3B.and jJ)).eventually_nhds)),
      tfst.eventually jM, tfst.eventually jO, tfst.eventually jI,
      tfst.eventually (Filter.eventually_all.2 jC),
      ((hm (.affine i j (Fin.last 5))).2.1).mem_nhds (cA _)]
      with w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    have hb := comp (Fin 5) N (fun e : ℂ × P9Pt => Y e.1 (.cauchy j 0) e.2)
      (fun e : ℂ × P9Pt => B.Y p e.1 (.cauchy j 0) e.2)
      (fun ε => storedPoint (Y ε) i j w.1) (fun ε => storedPoint (B.Y p ε) i j w.1) h6 h7
      h8.self_of_nhds.1 h8.self_of_nhds.2.1 (h8.mono fun _ h => h.2.2) (funext fun q => h12 q)
    have hvec : jetTruncVec N (fun ε => tp3aVec Y i j ε w.1) =
        jetTruncVec N (fun ε => tp3aVec (B.Y p) i j ε w.1) := by
      funext k
      fin_cases k
      · exact h9
      · exact h10
      · exact h11
      · exact hb
    have hPhi : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => tp3aPhi w.2 q.2)
        ((0 : ℂ), tp3aVec Y i j 0 w.1) :=
      AnalyticAt.comp (g := fun q : ℂ × (Fin 4 → ℂ) => tp3aPhi q.1 q.2)
        (f := fun q : ℂ × (Fin 4 → ℂ) => (w.2, q.2)) (tp3a_phi_analytic h3.1 h3.2.1 h3.2.2)
        (analyticAt_const.prod analyticAt_snd)
    have hcomp := comp (Fin 4) N (fun q : ℂ × (Fin 4 → ℂ) => tp3aPhi w.2 q.2)
      (fun q : ℂ × (Fin 4 → ℂ) => tp3aPhi w.2 q.2) (fun ε => tp3aVec Y i j ε w.1)
      (fun ε => tp3aVec (B.Y p) i j ε w.1) h4 h5 hPhi hPhi
      (Filter.Eventually.of_forall fun _ => rfl) hvec
    exact (hX (.affine i j (Fin.last 5)) w h13).trans ((tp3a_jetTrunc_congr N h1).trans
      (hcomp.trans (tp3a_jetTrunc_congr N h2).symm))
  | cast q =>
    filter_upwards [hcF q, hcB q, tfst.eventually (jC q),
      ((hm (.affine i j q.castSucc)).2.1).mem_nhds (cA _)] with w h1 h2 h3 h4
    exact (hX (.affine i j q.castSucc) w h4).trans ((tp3a_jetTrunc_congr N h1).trans
      (h3.trans (tp3a_jetTrunc_congr N h2).symm))

/-- The card `T_6_3_tp3_launch_affine_slices`. -/
theorem S_6_3_tp3_launch_affine_slices_v1
    (h1 : T_6_jet_multivariate_comp_congruent) :
    T_6_3_tp3_launch_affine_slices := by
  unfold T_6_3_tp3_launch_affine_slices
  intro k P a E F W B hF hB N p hp i j s x hx hContact hMult hOpt hCi hCj
  exact @tp3_launchAffineSlices k P a E F W B h1 hF hB N p hp i j s x hx hContact hMult hOpt hCi hCj

end ProjectiveTwistorEinsteinGerms.Cards
