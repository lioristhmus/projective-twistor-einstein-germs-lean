module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an12_readout_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_legendre
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_normalized_spinor_scale
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

/-!
# Solution card `S_6_2_an12_readout_v2_v1`
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology

private abbrev MaterialPhysicalAngleInputLocal (E : Type) := (E × MPt) × (ℂ × ℂ)

/-! ### Part 1: Compact analytic inverses -/

private theorem compactSkyAnalyticInverse {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (M : E → F) (K : Set E) (compact : IsCompact K) (embedded : InjOn M K)
    (analytic : ∀ x ∈ K, AnalyticAt ℂ M x)
    (regular : ∀ x ∈ K, ∃ L : E ≃L[ℂ] F, HasFDerivAt M (L : E →L[ℂ] F) x) :
    ∃ (U : Set E) (V : Set F) (G : F → E), IsOpen U ∧ K ⊆ U ∧
      IsOpen V ∧ M '' K ⊆ V ∧ V ⊆ M '' U ∧ MapsTo G V U ∧
      LeftInvOn G M U ∧ RightInvOn G M V ∧ AnalyticOnNhd ℂ G V := by
  classical
  have charts (x : E) (hx : x ∈ K) :
      ∃ e : OpenPartialHomeomorph E F, (∀ y, e y = M y) ∧
        x ∈ e.source ∧ AnalyticAt ℂ e.symm (M x) := by
    obtain ⟨L, hL⟩ := regular x hx
    have strict : HasStrictFDerivAt M (L : E →L[ℂ] F) x :=
      hL.fderiv ▸ (analytic x hx).hasStrictFDerivAt
    let e := strict.toOpenPartialHomeomorph M
    have mem : x ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
    exact ⟨e, fun _ => rfl, mem, e.analyticAt_symm' mem (analytic x hx) hL.fderiv⟩
  let good := {p : E × E | M p.1 = M p.2 → p.1 = p.2}
  have pairs : K ×ˢ K ⊆ interior good := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases same : x = y
    · subst y
      obtain ⟨e, he, hs, _⟩ := charts x hx
      have n := e.open_source.mem_nhds hs
      filter_upwards [prod_mem_nhds n n] with p hp
      intro eq
      apply e.injOn hp.1 hp.2
      simpa only [he] using eq
    · have ne : M x ≠ M y := fun h => same (embedded hx hy h)
      have h₁ : ContinuousAt (fun p : E × E => M p.1) (x, y) :=
        (analytic x hx).continuousAt.comp continuous_fst.continuousAt
      have h₂ : ContinuousAt (fun p : E × E => M p.2) (x, y) :=
        (analytic y hy).continuousAt.comp continuous_snd.continuousAt
      have diff : ∀ᶠ p : E × E in 𝓝 (x, y), M p.1 - M p.2 ≠ 0 :=
        (h₁.sub h₂).eventually_ne (sub_ne_zero.mpr ne)
      exact diff.mono fun p h e => False.elim (h (sub_eq_zero.mpr e))
  obtain ⟨S, T, hS, hT, KS, KT, sub⟩ :=
    generalized_tube_lemma compact compact isOpen_interior pairs
  let U := S ∩ T
  have hu : IsOpen U := hS.inter hT
  have ku : K ⊆ U := subset_inter KS KT
  have uj : InjOn M U := by
    intro x hx y hy eq
    have h : (x, y) ∈ interior good := sub (show (x, y) ∈ S ×ˢ T from ⟨hx.1, hy.2⟩)
    exact (show (x, y) ∈ good from interior_subset h) eq
  let G := Function.invFunOn M U
  have left : LeftInvOn G M U := uj.leftInvOn_invFunOn
  let V := interior (M '' U) ∩ {y | AnalyticAt ℂ G y}
  have imCore : M '' K ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, hs, back⟩ := charts x hx
    let O := e '' (e.source ∩ U)
    have ho : IsOpen O := e.isOpen_image_source_inter hu
    have mo : M x ∈ O := ⟨x, ⟨hs, ku hx⟩, he x⟩
    have inc : O ⊆ M '' U := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz.2, (he z).symm⟩
    refine ⟨(interior_maximal inc ho) mo, back.congr ?_⟩
    filter_upwards [ho.mem_nhds mo] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [e.left_inv hz.1, he, left hz.2]
  have subV : V ⊆ M '' U := fun _ h => interior_subset h.1
  exact ⟨U, V, G, hu, ku, isOpen_interior.inter (isOpen_analyticAt ℂ G), imCore, subV,
    fun y hy => Function.invFunOn_mem (subV hy), left,
    fun y hy => Function.invFunOn_eq (subV hy), fun y hy => hy.2⟩

private theorem compactParameterInverse {E X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [CompleteSpace X]
    (A : E × X → X) (C : Set (E × X)) (compact : IsCompact C)
    (embedded : InjOn (fun z => (z.1, A z)) C)
    (analytic : ∀ z ∈ C, AnalyticAt ℂ A z)
    (regular : ∀ z ∈ C, ∃ L : X ≃L[ℂ] X,
      HasFDerivAt (fun x => A (z.1, x)) (L : X →L[ℂ] X) z.2) :
    let H := fun z : E × X => (z.1, A z)
    ∃ (U V : Set (E × X)) (J : E × X → X),
      IsOpen U ∧ C ⊆ U ∧ IsOpen V ∧ H '' C ⊆ V ∧
      MapsTo (fun z => (z.1, J z)) V U ∧
      (∀ z ∈ U, J (H z) = z.2) ∧
      (∀ z ∈ V, A (z.1, J z) = z.2) ∧ AnalyticOnNhd ℂ J V := by
  let H := fun z : E × X => (z.1, A z)
  have hT (z : E × X) (hz : z ∈ C) : ∃ L : (E × X) ≃L[ℂ] (E × X),
      HasFDerivAt H (L : (E × X) →L[ℂ] (E × X)) z := by
    obtain ⟨L, hL⟩ := regular z hz
    let D := fderiv ℂ A z
    let d := (ContinuousLinearMap.fst ℂ E X).prod D
    have dA : HasFDerivAt A D z := (analytic z hz).differentiableAt.hasFDerivAt
    have vert := dA.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) z.1 z.2)
    have onX (v : X) : D (0, v) = L v :=
      congrArg (fun B : X →L[ℂ] X => B v) (vert.unique hL)
    have inj : Function.Injective d := by
      intro u v eq
      have h0 : d (u - v) = 0 := by rw [map_sub, eq, sub_self]
      have first : (d (u - v)).1 = ((0 : E × X)).1 := congrArg (fun q : E × X => q.1) h0
      have second : (d (u - v)).2 = ((0 : E × X)).2 := congrArg (fun q : E × X => q.2) h0
      change (u - v).1 = 0 at first
      change D (u - v) = 0 at second
      have pv : (0, (u - v).2) = u - v := Prod.ext first.symm rfl
      rw [← pv, onX, ← map_zero L] at second
      have sx := L.injective second
      exact sub_eq_zero.mp (Prod.ext first sx)
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := d.toLinearMap) rfl).mp inj
    let iso := ContinuousLinearEquiv.ofBijective d (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr surj)
    refine ⟨iso, ?_⟩
    rw [show (iso : (E × X) →L[ℂ] (E × X)) = d from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hasFDerivAt_fst.prodMk dA
  obtain ⟨U, V, B, ou, cu, ov, cv, _, maps, left, right, ana⟩ :=
    compactSkyAnalyticInverse H C compact embedded
      (fun z hz => analyticAt_fst.prod (analytic z hz)) hT
  refine ⟨U, V, fun z => (B z).2, ou, cu, ov, cv, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have e : H (B z) = z := right hz
    have ep : (H (B z)).1 = z.1 := congrArg (fun q : E × X => q.1) e
    have pair : (z.1, (B z).2) = (B z) := Prod.ext ep.symm rfl
    change (z.1, (B z).2) ∈ U
    rw [pair]
    exact maps hz
  · intro z hz
    exact congrArg (fun q : E × X => q.2) (left hz)
  · intro z hz
    have e : H (B z) = z := right hz
    have ep : (H (B z)).1 = z.1 := congrArg (fun q : E × X => q.1) e
    have ex : (H (B z)).2 = z.2 := congrArg (fun q : E × X => q.2) e
    have pair : (z.1, (B z).2) = (B z) := Prod.ext ep.symm rfl
    rw [pair]
    exact ex
  · exact fun z hz => analyticAt_snd.comp (ana z hz)

/-! ### Part 2: Inverting prepared physical labels (`InvertPreparedPhysicalLabels`) -/

private theorem analyticOnAngleCore_germ {f g : (ℂ × ℂ) → ℂ × ℂ} {u : ℂ × ℂ}
    (hu : u ∈ materialSkyAngleCore) (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u)
    (equal : EqOn f g materialSkyAngleCore) : f =ᶠ[𝓝 u] g := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hf.eventually_analyticAt hg.eventually_analyticAt)
  have cl : u ∈ closure (Metric.ball (0 : ℂ × ℂ) 1) := by
    rwa [closure_ball (0 : ℂ × ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
  obtain ⟨v, hv, inner⟩ := mem_closure_iff.mp cl (Metric.ball u r)
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  have start : f =ᶠ[𝓝 v] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds inner] with w hw
    exact equal (Metric.ball_subset_closedBall hw)
  have all := (show AnalyticOnNhd ℂ f (Metric.ball u r) from fun z hz => (sub hz).1).eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℂ g (Metric.ball u r) from fun z hz => (sub hz).2)
    (convex_ball u r).isPreconnected hv start
  filter_upwards [Metric.ball_mem_nhds u hr] with w hw
  exact all hw

private theorem invertPreparedPhysicalLabels {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {Ω C : Set E} {M : E × P9Pt → P9Pt}
    {O : Set (E × P9Pt)} {moser : JointMarkedMoserChart Ω C M O}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {c : Bool × Bool} (chart : JointPhysicalDirectionChart Ω C M O moser F Γ R T c)
    (compact : IsCompact C) :
    let K := (C ×ˢ ({0} : Set MPt)) ×ˢ materialSkyAngleCore
    let A := fun z : MaterialPhysicalAngleInputLocal E => chart.oldDirection (z.1.1, z.1.2, z.2)
    ∃ (U V : Set (MaterialPhysicalAngleInputLocal E)) (J : MaterialPhysicalAngleInputLocal E → ℂ × ℂ),
      IsOpen U ∧ K ⊆ U ∧ IsOpen V ∧ K ⊆ V ∧
      (∀ z ∈ U, J (z.1, A z) = z.2) ∧
      (∀ z ∈ V, A (z.1, J z) = z.2) ∧ AnalyticOnNhd ℂ J V := by
  intro K A
  have compactK : IsCompact K := (compact.prod isCompact_singleton).prod (isCompact_closedBall _ _)
  have shape (z : MaterialPhysicalAngleInputLocal E) (hz : z ∈ K) : A z = -z.2 := by
    rcases z with ⟨⟨p, x⟩, u⟩
    obtain rfl : x = 0 := mem_singleton_iff.mp hz.1.2
    exact chart.mark p (chart.containsParams hz.1.1) u hz.2
  have emb : InjOn (fun z : MaterialPhysicalAngleInputLocal E => (z.1, A z)) K := by
    intro v hv w hw same
    apply Prod.ext
    · exact (congrArg (fun t : MaterialPhysicalAngleInputLocal E => t.1) same :
        (v.1, A v).1 = (w.1, A w).1)
    · exact neg_injective ((shape v hv).symm.trans
        ((congrArg (fun t : MaterialPhysicalAngleInputLocal E => t.2) same).trans (shape w hw)))
  have regularA (z : MaterialPhysicalAngleInputLocal E) (hz : z ∈ K) : AnalyticAt ℂ A z := by
    have x : z.1.2 = 0 := mem_singleton_iff.mp hz.1.2
    have dom : (z.1.1, z.1.2, z.2) ∈ chart.base ×ˢ (chart.points ×ˢ chart.directions) :=
      ⟨chart.containsParams hz.1.1, x.symm ▸ chart.containsMark, chart.containsDirections hz.2⟩
    apply AnalyticAt.comp (g := chart.oldDirection)
      (f := fun v : MaterialPhysicalAngleInputLocal E => (v.1.1, v.1.2, v.2)) (chart.analytic _ dom)
    exact (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have derivative (z : MaterialPhysicalAngleInputLocal E) (hz : z ∈ K) :
      ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt (fun v => A (z.1, v)) (L : _ →L[ℂ] _) z.2 := by
    have an : AnalyticAt ℂ (fun v => A (z.1, v)) z.2 :=
      (regularA z hz).comp (f := fun v : ℂ × ℂ => (z.1, v)) (analyticAt_const.prod analyticAt_id)
    have same := analyticOnAngleCore_germ hz.2 an analyticAt_id.neg
      (fun u hu => shape (z.1, u) ⟨hz.1, hu⟩)
    exact ⟨ContinuousLinearEquiv.neg ℂ, (hasFDerivAt_id z.2).neg.congr_of_eventuallyEq same⟩
  obtain ⟨U, V, J, ou, cu, ov, cv, _, left, right, hol⟩ :=
    compactParameterInverse A K compactK emb regularA derivative
  refine ⟨U, V, J, ou, cu, ov, ?_, left, right, hol⟩
  intro z hz
  have negMem : -z.2 ∈ materialSkyAngleCore := mem_closedBall_zero_iff.mpr
    (by simpa using mem_closedBall_zero_iff.mp hz.2)
  have pre : (z.1, -z.2) ∈ K := ⟨hz.1, negMem⟩
  exact cv ⟨(z.1, -z.2), pre, Prod.ext rfl (by simpa using shape (z.1, -z.2) pre)⟩

/-! ### Part 3: Material graph readout and scalar jet (`MaterialScalarGraph`, `MaterialGraphReadout`) -/

private theorem normalizedSpinChart (a : Bool) (u : ℂ) :
    ‖(p1Normal a u).2‖ ≤ 1 ∧ P1Same (p1Normal a u).1 (p1Normal a u).2 a u := by
  by_cases h : ‖u‖ ≤ 1
  · simpa [p1Normal, h] using (show ‖u‖ ≤ 1 ∧ P1Same a u a u from ⟨h, Or.inl ⟨rfl, rfl⟩⟩)
  · have ne : u ≠ 0 := by intro eq; exact h (by simp [eq])
    simp only [p1Normal, h, ↓reduceIte, norm_inv]
    exact ⟨inv_le_one_of_one_le₀ (not_le.mp h).le,
      Or.inr ⟨by cases a <;> decide, inv_ne_zero ne, (inv_inv u).symm⟩⟩

private theorem localMaterialBranchAtlas (glue : T_4_2_sky_glue)
    (P : GenerationPresentation) (i : K5Chart) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (x : Point) (hx : ‖x‖ < R / 5) (u : ℂ × ℂ) (h₁ : ‖u.1‖ < 5 / 4) (h₂ : ‖u.2‖ < 5 / 4) :
    let e := P.physicalChart
    let c := e i
    let S := skyFamily F γ T R e x c.1 c.2 u
    AtlasInChart (fun j l => hitOverlap F γ T R (e j) (e l)) S i ∧
    atlasCoord (hitTransition F γ T R e) S i = (skyBranch F γ T R x c u).1 := by
  let e := P.physicalChart
  let c := e i
  obtain ⟨a, ha⟩ := normalizedSpinChart c.1 u.1
  obtain ⟨b, hb⟩ := normalizedSpinChart c.2 u.2
  have h := glue g F γ ρ R K T R T K5Chart e _ data data.1 le_rfl data.2.1 le_rfl tr x
    (skyChart c.1 c.2 u) c (skyCoord c.1 c.2 u) u hx
    (a.trans_lt (by norm_num)) (b.trans_lt (by norm_num)) h₁ h₂ ⟨ha, hb⟩
  dsimp only
  simpa only [AtlasSame, AtlasInChart, atlasCoord, skyFamily, c, e,
    Equiv.symm_apply_apply, Prod.fst, Prod.snd] using h

private theorem actualScalarGraphJet {Z : K5Dir → P9Pt} {q : K5Dir}
    (diff : DifferentiableAt ℂ Z q)
    (angles : ∀ᶠ v in 𝓝 q, Z v 2 = v 0 ∧ Z v 4 = v 1)
    (tangent : ∀ v : K5Dir, k5Alpha (Z q) (fderiv ℂ Z q v) = 0) :
    Z q = k5Jet1 (k5GraphU ∘ Z) q := by
  let d := fderiv ℂ Z q
  have coord (j : Fin 5) : HasFDerivAt (fun u => Z u j)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).comp d) q :=
    (hasFDerivAt_apply (𝕜 := ℂ) j (Z q)).comp q diff.hasFDerivAt
  have angular (v : K5Dir) : d v 2 = v 0 ∧ d v 4 = v 1 := by
    have h₀ := (coord 2).congr_of_eventuallyEq (angles.mono fun _ h => h.1.symm)
    have h₁ := (coord 4).congr_of_eventuallyEq (angles.mono fun _ h => h.2.symm)
    exact ⟨congrArg (fun L : K5Dir →L[ℂ] ℂ => L v) (h₀.unique (hasFDerivAt_apply (𝕜 := ℂ) 0 q)),
      congrArg (fun L : K5Dir →L[ℂ] ℂ => L v) (h₁.unique (hasFDerivAt_apply (𝕜 := ℂ) 1 q))⟩
  have dg (v : K5Dir) :
      fderiv ℂ (k5GraphU ∘ Z) q v = Z q 1 * v 0 - Z q 3 * v 1 := by
    have h := congrArg (fun L : K5Dir →L[ℂ] ℂ => L v)
      ((coord 0).fun_add ((coord 2).fun_mul (coord 1))).fderiv
    change fderiv ℂ (k5GraphU ∘ Z) q v =
      d v 0 + (Z q 2 * d v 1 + Z q 1 * d v 2) at h
    have a := tangent v
    change d v 0 + Z q 2 * d v 1 + Z q 3 * d v 4 = 0 at a
    rw [(angular v).1] at h
    rw [(angular v).2] at a
    linear_combination h + a
  have ⟨q0, q1⟩ := angles.self_of_nhds
  have g0 : fderiv ℂ (k5GraphU ∘ Z) q (Pi.single 0 1) = Z q 1 := by rw [dg]; simp
  have g1 : fderiv ℂ (k5GraphU ∘ Z) q (Pi.single 1 1) = -Z q 3 := by rw [dg]; simp
  funext j
  fin_cases j
  · change Z q 0 = k5GraphU (Z q) - q 0 * fderiv ℂ (k5GraphU ∘ Z) q (Pi.single 0 1)
    rw [g0]
    simp [k5GraphU, q0]
  · exact g0.symm
  · exact q0
  · change Z q 3 = -fderiv ℂ (k5GraphU ∘ Z) q (Pi.single 1 1)
    rw [g1, neg_neg]
  · exact q1

private theorem physicalHitGraphIsScalarJet
    (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue) (leg : T_4_2_sky_legendre)
    (P : GenerationPresentation) (i : K5Chart) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (x : Point) (hx : ‖x‖ < R / 5) (q : K5Dir) (G : K5Dir → ℂ × ℂ)
    (h₁ : ‖(G q).1‖ < 5 / 4) (h₂ : ‖(G q).2‖ < 5 / 4)
    (M : P9Pt → P9Pt) (Z : K5Dir → P9Pt)
    (dG : DifferentiableAt ℂ G q) (dM : DifferentiableAt ℂ M (Z q))
    (dZ : DifferentiableAt ℂ Z q)
    (angles : ∀ᶠ v in 𝓝 q, Z v 2 = v 0 ∧ Z v 4 = v 1)
    (point : ∀ᶠ v in 𝓝 q, M (Z v) = (skyBranch F γ T R x (P.physicalChart i) (G v)).1)
    (m : ℂ) (hm : m ≠ 0)
    (contact : ∀ v, generationHilbertFrameSign i *
        hilbertForm g F P.physicalChart i (M (Z q)) (fderiv ℂ M (Z q) v) =
      m * k5Alpha (Z q) v) :
    Z q = k5Jet1 (k5GraphU ∘ Z) q := by
  let e := P.physicalChart
  let c := e i
  let H := fun u : ℂ × ℂ => (skyBranch F γ T R x c u).1
  let A := fun u : ℂ × ℂ =>
    atlasCoord (hitTransition F γ T R e) (skyFamily F γ T R e x c.1 c.2 u) i
  have good : {u : ℂ × ℂ | ‖u.1‖ < 5 / 4 ∧ ‖u.2‖ < 5 / 4} ∈ 𝓝 (G q) :=
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds ⟨h₁, h₂⟩
  have eqAH : A =ᶠ[𝓝 (G q)] H := by
    filter_upwards [good] with u hu
    exact (localMaterialBranchAtlas glue P i g F γ ρ R K T data tr x hx u hu.1 hu.2).2
  have ho : IsOpen {p : Point × (ℂ × ℂ) | ‖p.1‖ < R / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hb := (branch g F γ ρ R K T R T data data.1 le_rfl data.2.1 le_rfl).2 c
  have dH : DifferentiableAt ℂ H (G q) :=
    ((hb (x, G q) ⟨hx, h₁, h₂⟩).differentiableAt (ho.mem_nhds ⟨hx, h₁, h₂⟩)).fst.comp (G q)
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have inChart := (localMaterialBranchAtlas glue P i g F γ ρ R K T data tr x hx (G q) h₁ h₂).1
  have zero (v : ℂ × ℂ) : hilbertForm g F e i (H (G q)) (fderiv ℂ H (G q) v) = 0 := by
    have h := leg g F γ ρ R K T R T K5Chart e _ data data.1 le_rfl data.2.1 le_rfl tr
      x hx c.1 c.2 (G q) i inChart v
    change hilbertForm g F e i (A (G q)) (fderiv ℂ A (G q) v) = 0 at h
    rwa [eqAH.self_of_nhds, eqAH.fderiv_eq] at h
  have ident : M ∘ Z =ᶠ[𝓝 q] H ∘ G := point
  have chain := ident.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp q dM dZ, fderiv_comp q dH dG] at chain
  apply actualScalarGraphJet dZ angles
  intro v
  have hv := congrArg (fun L : K5Dir →L[ℂ] P9Pt => L v) chain
  change fderiv ℂ M (Z q) (fderiv ℂ Z q v) = fderiv ℂ H (G q) (fderiv ℂ G q v) at hv
  have h := contact (fderiv ℂ Z q v)
  have value : M (Z q) = H (G q) := point.self_of_nhds
  rw [value, hv, zero, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hm

private theorem charts_angleCoordinates_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) :
    IsOpen charts.angleCoordinates :=
  charts.openAngles.preimage ((continuous_apply 0).prodMk (continuous_apply 1))

private theorem charts_rawReads {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (i : K5Chart)
    (z : MaterialGraphInput E) (hz : z ∈ charts.rawGraphDomain) :
    (z.1, z.2.1, charts.rawAngle i z) ∈ materialSkyDomain Ω R ∧
      (z.1, charts.rawPhysicalHit i z) ∈ (charts.moser i).target ∧
      (z.1, charts.rawNormalizedHit i z) ∈ O i ∧
      M i (z.1, charts.rawNormalizedHit i z) = charts.rawPhysicalHit i z ∧
      (charts.rawNormalizedHit i z 2, charts.rawNormalizedHit i z 4) = (z.2.2 0, z.2.2 1) :=
  (charts.chart i).readsHit z.1 (charts.baseWithin i hz.1) z.2.1
    (charts.pointsWithin i hz.2.1) (z.2.2 0, z.2.2 1) (charts.anglesWithin i hz.2.2)

private theorem charts_rawAngle_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (i : K5Chart) :
    AnalyticOnNhd ℂ (charts.rawAngle i) charts.rawGraphDomain := by
  intro z hz
  let r := fun w : MaterialGraphInput E => (w.1, w.2.1, (w.2.2 0, w.2.2 1))
  have ax : AnalyticAt ℂ (fun w : MaterialGraphInput E => w.2.1) z :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have aq : AnalyticAt ℂ (fun w : MaterialGraphInput E => w.2.2) z :=
    analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
  have c (j : Fin 2) : AnalyticAt ℂ (fun w : MaterialGraphInput E => w.2.2 j) z :=
    analyticAt_pi_iff.mp aq j
  exact ((charts.chart i).analytic (r z) ⟨charts.baseWithin i hz.1, charts.pointsWithin i hz.2.1,
    charts.anglesWithin i hz.2.2⟩).comp (f := r) (analyticAt_fst.prod (ax.prod ((c 0).prod (c 1))))

private theorem charts_rawNormalizedHit_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (i : K5Chart)
    (joint : AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i)) (materialSkyDomain Ω R)) :
    AnalyticOnNhd ℂ (charts.rawNormalizedHit i) charts.rawGraphDomain := by
  intro z hz
  let t := fun w : MaterialGraphInput E => (w.1, w.2.1, charts.rawAngle i w)
  let hit := materialSkyBranch F Γ T R (P.physicalChart i)
  have ax : AnalyticAt ℂ (fun w : MaterialGraphInput E => w.2.1) z :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have atT : AnalyticAt ℂ t z := analyticAt_fst.prod (ax.prod (charts_rawAngle_analytic charts i z hz))
  have raw := charts_rawReads charts i z hz
  have hitHol : AnalyticAt ℂ (charts.rawPhysicalHit i) z :=
    analyticAt_fst.comp (f := hit ∘ t) ((joint _ raw.1).comp (f := t) atT)
  exact ((charts.moser i).analytic _ raw.2.1).comp
    (f := fun w : MaterialGraphInput E => (w.1, charts.rawPhysicalHit i w)) (analyticAt_fst.prod hitHol)

private theorem rawMaterialGraph_isPhysicalJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R K T ρ : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue) (leg : T_4_2_sky_legendre)
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (g : E → MetricField)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (transition : ∀ p ∈ Ω, IsHitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R
      P.physicalChart (hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R P.physicalChart))
    (i : K5Chart) (joint : AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R))
    (analytic : AnalyticOnNhd ℂ (M i) (O i))
    (m : K5Chart → E × P9Pt → ℂ)
    (contact : IsJointPhysicalContactEndpoint (P := P) (F := F) (M := M) (O := O) g m)
    (z : MaterialGraphInput E) (hz : z ∈ charts.rawGraphDomain) :
    let p := z.1
    let x := z.2.1
    let q := z.2.2
    let f := fun y => F (p, y)
    let γ := fun x k t => Γ (p, x, k, t)
    let e := P.physicalChart
    let c := e i
    let u := charts.rawAngle i z
    let w := charts.rawPhysicalHit i z
    let Z := charts.rawNormalizedHit i z
    let old := skyFamily f γ T R e x c.1 c.2 u
    AtlasInChart (fun j l => hitOverlap f γ T R (e j) (e l)) old i ∧
    atlasCoord (hitTransition f γ T R e) old i = w ∧ w ∈ canonChart R c ∧
    Z = k5Jet1 (fun v => charts.rawScalar i (p, x, v)) q := by
  let p := z.1
  let x := z.2.1
  let q := z.2.2
  let s := fun v : K5Dir => (p, x, v)
  let f := fun y => F (p, y)
  let γ := fun x k t => Γ (p, x, k, t)
  let e := P.physicalChart
  let c := e i
  let U := charts.rawAngle i ∘ s
  let Z := charts.rawNormalizedHit i ∘ s
  have atS : AnalyticAt ℂ s q := analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hs : s q = z := rfl
  have near : ∀ᶠ v : K5Dir in 𝓝 q, s v ∈ charts.rawGraphDomain := by
    have hq : q ∈ charts.angleCoordinates := hz.2.2
    filter_upwards [(charts_angleCoordinates_open charts).mem_nhds hq] with v hv
    exact ⟨hz.1, hz.2.1, hv⟩
  have raw := charts_rawReads charts i (s q) (hs.symm ▸ hz)
  have hp : p ∈ Ω := raw.1.1
  have hx : ‖x‖ < R / 5 := raw.1.2.1
  have h₁ : ‖(U q).1‖ < 5 / 4 := raw.1.2.2.1
  have h₂ : ‖(U q).2‖ < 5 / 4 := raw.1.2.2.2
  have Gd : DifferentiableAt ℂ U q :=
    ((charts_rawAngle_analytic charts i (s q) (hs.symm ▸ hz)).comp (f := s) atS).differentiableAt
  have Zd : DifferentiableAt ℂ Z q :=
    ((charts_rawNormalizedHit_analytic charts i joint (s q) (hs.symm ▸ hz)).comp (f := s) atS).differentiableAt
  have Md : DifferentiableAt ℂ (fun y => M i (p, y)) (Z q) :=
    ((analytic _ raw.2.2.1).comp (f := fun y => (p, y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have directions : ∀ᶠ v in 𝓝 q, Z v 2 = v 0 ∧ Z v 4 = v 1 := by
    filter_upwards [near] with v hv
    have h := (charts_rawReads charts i (s v) hv).2.2.2.2
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have physical : ∀ᶠ v in 𝓝 q, M i (p, Z v) = (skyBranch f γ T R x c (U v)).1 := by
    filter_upwards [near] with v hv
    exact (charts_rawReads charts i (s v) hv).2.2.2.1
  obtain ⟨unit, pull⟩ := contact i (p, Z q) raw.2.2.1
  have identity := physicalHitGraphIsScalarJet branch glue leg P i (g p) f γ ρ R K T
    (data p hp) (transition p hp) x hx q U h₁ h₂ (fun y => M i (p, y)) Z
    Gd Md Zd directions physical (m i (p, Z q)) unit (by
      intro v
      simpa [k5AlphaCLM, k5Alpha] using pull v)
  have old := localMaterialBranchAtlas glue P i (g p) f γ ρ R K T (data p hp)
    (transition p hp) x hx (U q) h₁ h₂
  have hData := data p hp
  have hit := ((branch (g p) f γ ρ R K T R T hData hData.1 le_rfl hData.2.1 le_rfl).1
    x c (U q) hx h₁ h₂).1
  exact ⟨old.1, old.2, hit.1, identity⟩

/-! ### Part 4: Marked sky graph readout (`PhysicalLabelsOnCommonScalarGraphs`, `MarkedPhysicalSkyGraphReadout`, `AN12ReadoutProof`) -/

private theorem physicalLabelsOnCommonScalarGraphs
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {R T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (compact : IsCompact C) :
    ∃ (B : Set E) (X : Set MPt) (D : Set (ℂ × ℂ))
      (J : K5Chart → MaterialPhysicalAngleInputLocal E → ℂ × ℂ),
      IsOpen B ∧ C ⊆ B ∧ IsOpen X ∧ 0 ∈ X ∧ IsOpen D ∧ materialSkyAngleCore ⊆ D ∧
      ∀ i, AnalyticOnNhd ℂ (J i) ((B ×ˢ X) ×ˢ D) ∧
        ∀ p ∈ B, ∀ x ∈ X, ∀ u ∈ D,
          let v := J i ((p, x), u)
          let z : MaterialGraphInput E := (p, x, ![v.1, v.2])
          z ∈ charts.rawGraphDomain ∧ charts.rawAngle i z = u := by
  let K₀ := (C ×ˢ ({0} : Set MPt)) ×ˢ materialSkyAngleCore
  have one (i : K5Chart) :
      ∃ (H : Set (MaterialPhysicalAngleInputLocal E)) (J : MaterialPhysicalAngleInputLocal E → ℂ × ℂ),
        IsOpen H ∧ K₀ ⊆ H ∧ AnalyticOnNhd ℂ J H ∧
          ∀ z ∈ H, J z ∈ charts.angles ∧
            (charts.chart i).oldDirection (z.1.1, z.1.2, J z) = z.2 := by
    obtain ⟨U, V, J, _, cu, ov, cv, left, right, hol⟩ :=
      invertPreparedPhysicalLabels (charts.chart i) compact
    refine ⟨V ∩ interior (J ⁻¹' charts.angles), J, ov.inter isOpen_interior, ?_,
      hol.mono inter_subset_left, fun z hz =>
        ⟨interior_subset (s := J ⁻¹' charts.angles) hz.2, right z hz.1⟩⟩
    rintro ⟨⟨p, x⟩, u⟩ ⟨⟨hp, hx⟩, hu⟩
    obtain rfl : x = 0 := mem_singleton_iff.mp hx
    have negCore : -u ∈ materialSkyAngleCore := mem_closedBall_zero_iff.mpr
      (by simpa using mem_closedBall_zero_iff.mp hu)
    have read := left ((p, 0), -u) (cu ⟨⟨hp, rfl⟩, negCore⟩)
    change J ((p, 0), (charts.chart i).oldDirection (p, 0, -u)) = -u at read
    rw [(charts.chart i).mark p ((charts.chart i).containsParams hp) (-u) negCore, neg_neg] at read
    have vmem := cv (show ((p, 0), u) ∈ K₀ from ⟨⟨hp, rfl⟩, hu⟩)
    refine ⟨vmem, mem_interior_iff_mem_nhds.mpr ?_⟩
    have inAngles : J ((p, 0), u) ∈ charts.angles := by
      rw [read]
      exact charts.containsDirections negCore
    exact (hol _ vmem).continuousAt (charts.openAngles.mem_nhds inAngles)
  choose H J op contains analytic read using one
  have all : K₀ ⊆ ⋂ i, H i := fun z hz => mem_iInter.mpr fun i => contains i hz
  obtain ⟨A, D, oa, od, ca, cd, tube⟩ := generalized_tube_lemma
    (compact.prod (show IsCompact ({0} : Set MPt) from isCompact_singleton))
    (isCompact_closedBall (0 : ℂ × ℂ) 1) (isOpen_iInter_of_finite op) all
  obtain ⟨B, X, ob, ox, cb, cx, bx⟩ := generalized_tube_lemma compact isCompact_singleton oa ca
  refine ⟨B ∩ charts.base, X ∩ charts.points, D, J, ob.inter charts.openBase,
    fun p hp => ⟨cb hp, charts.containsParams hp⟩, ox.inter charts.openPoints,
    ⟨cx rfl, charts.containsMark⟩, od, cd, ?_⟩
  intro i
  have good : (((B ∩ charts.base) ×ˢ (X ∩ charts.points)) ×ˢ D) ⊆ H i :=
    fun z hz => mem_iInter.mp (tube ⟨bx ⟨hz.1.1.1, hz.1.2.1⟩, hz.2⟩) i
  refine ⟨(analytic i).mono good, ?_⟩
  intro p hp x hx u hu v z
  have r := read i ((p, x), u) (good ⟨⟨hp, hx⟩, hu⟩)
  exact ⟨⟨hp.2, hx.2, by simpa [JointFourSkyCharts.angleCoordinates, z] using r.1⟩,
    by simpa [JointFourSkyCharts.rawAngle, z, v] using r.2⟩

private def jointContactSourceLocal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {M : E × P9Pt → P9Pt} {O : Set (E × P9Pt)}
    (chart : JointMarkedMoserChart Ω C M O) (p : E) : Set P9Pt :=
  {x | (p, x) ∈ chart.source ∧ (p, M (p, x)) ∈ chart.target}

private def conjugateAtlasOverlapLocal {ι : Type} (V O : ι → Set P9Pt) (φ M : P9Pt → P9Pt)
    (i j : ι) (targetChart : P9Pt → P9Pt) : Set P9Pt :=
  {x | x ∈ V i ∧ M x ∈ O j ∧ φ (M x) ∈ targetChart '' V j}

private def markedMoserSkyLocal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {R T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (p : E) (x : MPt) (a b : Bool) (z : ℂ × ℂ) : K5Chart × P9Pt :=
  let s := skyFamily (fun y => F (p, y)) (fun y v t => Γ (p, y, v, t))
    T R P.physicalChart x (!a) (!b) (-z)
  (s.1, (charts.moser s.1).pull (p, s.2))

private def IsMarkedMoserSkyScalarReadoutLocal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {R T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (p : E) (x : MPt) (old : K5Chart → K5Chart → Set P9Pt)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (phase : Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) : Prop :=
  let V := fun i => jointContactSourceLocal (charts.moser i) p
  let S := fun i j => conjugateAtlasOverlapLocal V (old i) (φ i j)
    (fun y => M i (p, y)) i j (fun y => M j (p, y))
  let ψ := fun i j y => (charts.moser j).pull (p, φ i j (M i (p, y)))
  let Q := markedMoserSkyLocal charts p x
  (∀ a b z, (Q a b z).2 ∈ V (Q a b z).1 ∧
    ((Q a b z).1, M (Q a b z).1 (p, (Q a b z).2)) = phase (!a) (!b) (-z) ∧
    ∃ q : K5Dir, (p, x, q) ∈ charts.rawGraphDomain ∧
      charts.rawAngle (Q a b z).1 (p, x, q) = skyCoord (!a) (!b) (-z) ∧
      (Q a b z).2 = k5Jet1 (fun v => charts.rawScalar (Q a b z).1 (p, x, v)) q) ∧
  (∀ a b z a' b' z', AtlasSame S ψ (Q a b z) (Q a' b' z') ↔ P1P1Same a b z a' b' z') ∧
  ∀ i (q : K5Dir), (p, x, q) ∈ charts.rawGraphDomain →
    let native := k5Jet1 (fun v => charts.rawScalar i (p, x, v)) q
    let label := -charts.rawAngle i (p, x, q)
    AtlasSame S ψ (Q i.2 i.1 label) (i, native)

private theorem markedPhysicalSkyGraphReadout
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (leg : T_4_2_sky_legendre) (scale : T_4_3_normalized_spinor_scale)
    (basic : T_4_2_sky_basic) (charts : JointFourSkyCharts Ω C P F Γ R T M O) (compact : IsCompact C)
    (present : IsGenerationPresentation P) (g : E → MetricField)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun y v t => Γ (p, y, v, t)) ρ R K T)
    (tr : ∀ p ∈ Ω, IsHitTransition (fun y => F (p, y)) (fun y v t => Γ (p, y, v, t)) T R
      P.physicalChart (hitTransition (fun y => F (p, y)) (fun y v t => Γ (p, y, v, t)) T R P.physicalChart))
    (joint : ∀ i, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i)) (materialSkyDomain Ω R))
    (an : ∀ i, AnalyticOnNhd ℂ (M i) (O i)) (m : K5Chart → E × P9Pt → ℂ)
    (contact : IsJointPhysicalContactEndpoint (P := P) (F := F) (M := M) (O := O) g m) :
    ∃ (B : Set E) (X : Set MPt),
      IsOpen B ∧ C ⊆ B ∧ B ⊆ charts.base ∧ IsOpen X ∧ 0 ∈ X ∧
      ∀ p ∈ B, ∀ x ∈ X,
        let f := fun y => F (p, y)
        let γ := fun y v t => Γ (p, y, v, t)
        IsMarkedMoserSkyScalarReadoutLocal charts p x
          (fun i j => hitOverlap f γ T R (P.physicalChart i) (P.physicalChart j))
          (hitTransition f γ T R P.physicalChart) (skyFamily f γ T R P.physicalChart x) := by
  obtain ⟨B, X, D, J, ob, cb, ox, cx, _, cd, invert⟩ :=
    physicalLabelsOnCommonScalarGraphs charts compact
  have zeroDir : (0 : ℂ × ℂ) ∈ materialSkyAngleCore := mem_closedBall_zero_iff.mpr (by simp)
  have baseWithin : B ⊆ charts.base := fun p hp =>
    ((invert (false, false)).2 p hp 0 cx 0 (cd zeroDir)).1.1
  refine ⟨B, X, ob, cb, baseWithin, ox, cx, ?_⟩
  intro p hp x hx f γ
  unfold IsMarkedMoserSkyScalarReadoutLocal
  intro V S ψ Q
  let phase := skyFamily f γ T R P.physicalChart x
  let old := fun i j => hitOverlap f γ T R (P.physicalChart i) (P.physicalChart j)
  let φ := hitTransition f γ T R P.physicalChart
  have locate (a b : Bool) (z : ℂ × ℂ) :
      let s := phase a b z
      (p, s.2) ∈ (charts.moser s.1).target ∧
      ∃ q : K5Dir, (p, x, q) ∈ charts.rawGraphDomain ∧ charts.rawAngle s.1 (p, x, q) = skyCoord a b z ∧
        (charts.moser s.1).pull (p, s.2) = k5Jet1 (fun v => charts.rawScalar s.1 (p, x, v)) q := by
    intro s
    let u := skyCoord a b z
    obtain ⟨hu, hv, _⟩ := scale (a, b) z
    have core : u ∈ materialSkyAngleCore := mem_closedBall_zero_iff.mpr
      (by rw [Prod.norm_def, max_le_iff]; exact ⟨hu, hv⟩)
    let w := J s.1 ((p, x), u)
    let arg : MaterialGraphInput E := (p, x, ![w.1, w.2])
    obtain ⟨inside, angle⟩ := (invert s.1).2 p hp x hx u (cd core)
    have same : charts.rawPhysicalHit s.1 arg = s.2 := by
      change (skyBranch f γ T R x (P.physicalChart s.1) (charts.rawAngle s.1 arg)).1 = _
      rw [show charts.rawAngle s.1 arg = u from angle]
      change (skyBranch f γ T R x (P.physicalChart (P.physicalChart.symm (skyChart a b z))) u).1 = _
      simp only [Equiv.apply_symm_apply, s, phase, skyFamily, u]
    have native := rawMaterialGraph_isPhysicalJet branch glue leg charts g data tr s.1
      (joint s.1) (an s.1) m contact arg inside
    have target : (p, s.2) ∈ (charts.moser s.1).target :=
      same ▸ (charts_rawReads charts s.1 arg inside).2.1
    refine ⟨target, arg.2.2, inside, angle, ?_⟩
    rw [← same]
    exact native.2.2.2
  have lifted (a b : Bool) (z : ℂ × ℂ) :
      (Q a b z).2 ∈ V (Q a b z).1 ∧
      ((Q a b z).1, M (Q a b z).1 (p, (Q a b z).2)) = phase (!a) (!b) (-z) ∧
      ∃ q : K5Dir, (p, x, q) ∈ charts.rawGraphDomain ∧
        charts.rawAngle (Q a b z).1 (p, x, q) = skyCoord (!a) (!b) (-z) ∧
        (Q a b z).2 = k5Jet1 (fun v => charts.rawScalar (Q a b z).1 (p, x, v)) q := by
    let s := phase (!a) (!b) (-z)
    have target := locate (!a) (!b) (-z)
    have back := (charts.moser s.1).right (p, s.2) target.1
    exact ⟨⟨(charts.moser s.1).pullMaps target.1, back.symm ▸ target.1⟩, Prod.ext rfl back, target.2⟩
  obtain ⟨sample, _⟩ := (invert (false, false)).2 p hp x hx 0 (cd zeroDir)
  have near := (charts_rawReads charts (false, false) _ sample).1
  have flow := data p near.1
  have sky := (basic (g p) f γ ρ R K T R T K5Chart P.physicalChart φ flow flow.1 le_rfl
    flow.2.1 le_rfl (tr p near.1)).2 x near.2.1
  have flip (a b : Bool) (v w : ℂ) : P1Same (!a) (-v) (!b) (-w) ↔ P1Same a v b w := by
    cases a <;> cases b <;> simp [P1Same, inv_neg]
  have changeLabels (a b a' b' : Bool) (z z' : ℂ × ℂ) :
      P1P1Same (!a) (!b) (-z) (!a') (!b') (-z') ↔ P1P1Same a b z a' b' z' :=
    and_congr (flip a a' z.1 z'.1) (flip b b' z.2 z'.2)
  let forward := fun (v : K5Chart × P9Pt) => (v.1, M v.1 (p, v.2))
  have same (v w : K5Chart × P9Pt) (hv : v.2 ∈ V v.1) (hw : w.2 ∈ V w.1) :
      AtlasSame S ψ v w ↔ AtlasSame old φ (forward v) (forward w) := by
    constructor
    · rintro ⟨⟨_, inside, ⟨u, hu, read⟩⟩, image⟩
      refine ⟨inside, ?_⟩
      change M w.1 (p, u) = φ v.1 w.1 (M v.1 (p, v.2)) at read
      change (charts.moser w.1).pull (p, φ v.1 w.1 (M v.1 (p, v.2))) = w.2 at image
      change φ v.1 w.1 (M v.1 (p, v.2)) = M w.1 (p, w.2)
      have pointEq : u = w.2 :=
        ((charts.moser w.1).left (p, u) hu.1).symm.trans
          ((congrArg (fun y => (charts.moser w.1).pull (p, y)) read).trans image)
      exact read.symm.trans (congrArg (fun y => M w.1 (p, y)) pointEq)
    · rintro ⟨inside, image⟩
      change φ v.1 w.1 (M v.1 (p, v.2)) = M w.1 (p, w.2) at image
      refine ⟨⟨hv, inside, ⟨w.2, hw, image.symm⟩⟩, ?_⟩
      change (charts.moser w.1).pull (p, φ v.1 w.1 (M v.1 (p, v.2))) = w.2
      rw [image]
      exact (charts.moser w.1).left (p, w.2) hw.1
  refine ⟨lifted, ?_, ?_⟩
  · intro a b z a' b' z'
    rw [same _ _ (lifted a b z).1 (lifted a' b' z').1]
    change AtlasSame old φ ((Q a b z).1, M (Q a b z).1 (p, (Q a b z).2))
      ((Q a' b' z').1, M (Q a' b' z').1 (p, (Q a' b' z').2)) ↔ _
    rw [(lifted a b z).2.1, (lifted a' b' z').2.1, ← changeLabels a b a' b' z z']
    exact ⟨sky.2.2.2 _ _ _ _ _ _, sky.2.2.1 _ _ _ _ _ _⟩
  intro i q inside native label
  let u := charts.rawAngle i (p, x, q)
  let s := phase (P.physicalChart i).1 (P.physicalChart i).2 u
  let y := Q i.2 i.1 label
  have tag : phase (!i.2) (!i.1) (-label) = s := by
    simp only [s, present.2.2.2.1 i, label, u, neg_neg]
  have eq := (lifted i.2 i.1 label).2.1.trans tag
  have oldAt := rawMaterialGraph_isPhysicalJet branch glue leg charts g data tr i
    (joint i) (an i) m contact (p, x, q) inside
  have inGate : M y.1 (p, y.2) ∈ old y.1 i := by
    change AtlasInChart old (y.1, M y.1 (p, y.2)) i
    rw [eq]
    exact oldAt.1
  have atTarget : φ y.1 i (M y.1 (p, y.2)) = charts.rawPhysicalHit i (p, x, q) := by
    change atlasCoord φ (y.1, M y.1 (p, y.2)) i = _
    rw [eq]
    exact oldAt.2.1
  have read := charts_rawReads charts i (p, x, q) inside
  have good : charts.rawNormalizedHit i (p, x, q) ∈ V i :=
    ⟨(charts.moser i).pullMaps read.2.1, read.2.2.2.1.symm ▸ read.2.1⟩
  refine ⟨⟨(lifted i.2 i.1 label).1, inGate,
    ⟨_, good, read.2.2.2.1.trans atTarget.symm⟩⟩, ?_⟩
  change (charts.moser i).pull (p, φ y.1 i (M y.1 (p, y.2))) = native
  rw [atTarget]
  exact oldAt.2.2.2

private theorem an12_skyPoint {E : Type} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point} {R T : ℝ}
    (scale : T_4_3_normalized_spinor_scale) (p : E) (x : MPt)
    {a : K5Chart} {w : P9Pt} {c₁ c₂ : Bool} {z : ℂ × ℂ}
    (h : skyFamily (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R P.physicalChart x
      c₁ c₂ z = (a, w)) :
    ∃ u : ℂ × ℂ, ‖u.1‖ ≤ 1 ∧ ‖u.2‖ ≤ 1 ∧
      w = (materialSkyBranch F Γ T R (P.physicalChart a) (p, x, u)).1 := by
  have ha : P.physicalChart.symm (skyChart c₁ c₂ z) = a := congrArg Prod.fst h
  have hw : (skyBranch (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R x
      (skyChart c₁ c₂ z) (skyCoord c₁ c₂ z)).1 = w := congrArg Prod.snd h
  obtain ⟨h1, h2, -⟩ := scale (c₁, c₂) z
  refine ⟨skyCoord c₁ c₂ z, h1, h2, ?_⟩
  subst ha
  subst hw
  have hc : P.physicalChart (P.physicalChart.symm (skyChart c₁ c₂ z)) = skyChart c₁ c₂ z :=
    Equiv.apply_symm_apply _ _
  rw [hc]
  rfl

private theorem an12_pointReadout_of_marked {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ} {M : K5Chart → E × P9Pt → P9Pt}
    {O : K5Chart → Set (E × P9Pt)} (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (leg : T_4_2_sky_legendre) (scale : T_4_3_normalized_spinor_scale)
    (present : IsGenerationPresentation P) (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (g : E → MetricField)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t))
      ρ R K T)
    (tr : ∀ p ∈ Ω, IsHitTransition (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R
      P.physicalChart
      (hitTransition (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R P.physicalChart))
    (joint : ∀ i, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R))
    (an : ∀ i, AnalyticOnNhd ℂ (M i) (O i)) (m : K5Chart → E × P9Pt → ℂ)
    (contact : IsJointPhysicalContactEndpoint (P := P) (F := F) (M := M) (O := O) g m)
    (p : E) (x : MPt)
    (read : IsMarkedMoserSkyScalarReadoutLocal charts p x
      (fun i j => hitOverlap (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R
        (P.physicalChart i) (P.physicalChart j))
      (hitTransition (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R P.physicalChart)
      (skyFamily (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R P.physicalChart x)) :
    AN12PointReadout charts p x := by
  intro i q hq
  have jet := rawMaterialGraph_isPhysicalJet branch glue leg charts g data tr i (joint i) (an i)
    m contact (p, x, q) hq
  obtain ⟨lifted, -, graph⟩ := read
  obtain ⟨hV, hphase, -⟩ := lifted i.2 i.1 (-charts.rawAngle i (p, x, q))
  obtain ⟨⟨-, hmid, u, hu, hue⟩, hs2⟩ := graph i q hq
  have key : skyFamily (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R P.physicalChart x
      (P.physicalChart i).1 (P.physicalChart i).2 (charts.rawAngle i (p, x, q)) =
      skyFamily (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R P.physicalChart x
      (!i.2) (!i.1) (-(-charts.rawAngle i (p, x, q))) := by
    rw [present.2.2.2.1 i, neg_neg]
  have hs := key.trans hphase.symm
  exact ⟨jet.2.2.2, _, _, u, hs, an12_skyPoint scale p x hs, hV.1, hV.2, hmid, hu.1, hu.2,
    hue, hs2⟩

/-- Proof of `T_6_2_an12_readout_v2` (`AN12ReadoutSupply`) from the registered sky cards. -/
theorem S_6_2_an12_readout_v2_v1 (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (leg : T_4_2_sky_legendre) (scale : T_4_3_normalized_spinor_scale)
    (basic : T_4_2_sky_basic) : T_6_2_an12_readout_v2 := by
  intro E _ _ _ _ Ω C P F Γ ρ R K T M O charts compact present g data tr joint an m contact
  obtain ⟨B, X, hB, hCB, hBb, hX, h0, hread⟩ :=
    markedPhysicalSkyGraphReadout branch glue leg scale basic charts compact present g data tr
      joint an m contact
  exact ⟨B, X, hB, hCB, hBb, hX, h0, fun p hp x hx =>
    an12_pointReadout_of_marked branch glue leg scale present charts g data tr joint an m contact
      p x (hread p hp x hx)⟩

end ProjectiveTwistorEinsteinGerms.Cards
