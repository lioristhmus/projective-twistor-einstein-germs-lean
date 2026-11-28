module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an30_selection_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Ring

/-!
# Solution card `S_6_2_an30_selection_v2_v1`
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology BigOperators Matrix

private abbrev MaterialPhysicalAngleInputLocal (E : Type) := (E × MPt) × (ℂ × ℂ)

/-! ### Part 1: Fixed flat presentation helpers & compactness -/

private def fixedFlatPhysicalChart : K5Chart ≃ Bool × Bool where
  toFun i := (!i.2, !i.1)
  invFun c := (!c.2, !c.1)
  left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  right_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

private theorem flatInverseCharts (z : P9Pt) :
    generationFlatFromPhysical (generationFlatToPhysical z) = z ∧
    generationFlatToPhysical (generationFlatFromPhysical z) = z := by
  constructor <;> funext q <;> fin_cases q <;>
    simp [generationFlatFromPhysical, generationFlatToPhysical]

private theorem flatForwardAnalytic (z : P9Pt) : AnalyticAt ℂ generationFlatToPhysical z := by
  have proj (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) z :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 3).fun_neg
  · exact proj 1
  · exact (proj 0).fun_add ((proj 4).fun_mul (proj 3))
  · exact (proj 2).fun_neg
  · exact (proj 4).fun_neg

private theorem flatInverseAnalytic (z : P9Pt) : AnalyticAt ℂ generationFlatFromPhysical z := by
  have proj (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) z :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 2).fun_sub ((proj 4).fun_mul (proj 0))
  · exact proj 1
  · exact (proj 3).fun_neg
  · exact (proj 0).fun_neg
  · exact (proj 4).fun_neg

private theorem flatHilbertInFixedCoordinates (i : K5Chart) (z v : P9Pt) :
    hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) fixedFlatPhysicalChart i
      (generationFlatToPhysical z) v =
    generationHilbertFrameSign i * (z 4 * v 0 + z 2 * v 1 + v 2) := by
  obtain ⟨a, b⟩ := i
  cases a <;> cases b <;>
    norm_num [hilbertForm, hilbertCovec, hitCoordCLM, canonDir, fixedFlatPhysicalChart,
      generationHilbertFrameSign, generationFlatToPhysical, nullDir, hitDir, p1Spinor, p1Hat,
      p1Other, FixedTangent.metric, epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem compactModelSky_isCompact_local : IsCompact {z : P9Pt | CompactModelSky z} := by
  let K := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  let j := fun q : ℂ × ℂ => (![0, 0, q.1, 0, q.2] : P9Pt)
  have hj : Continuous j := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [j] <;> fun_prop
  have eq : {z : P9Pt | CompactModelSky z} = j '' K := by
    ext z
    constructor
    · rintro ⟨⟨z0, z1, z3⟩, z2, z4⟩
      refine ⟨(z 2, z 4), ⟨?_, ?_⟩, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using z2
      · simpa [Metric.mem_closedBall, dist_zero_right] using z4
      · funext k
        fin_cases k <;> simp [j, z0, z1, z3]
    · rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
      exact ⟨⟨rfl, rfl, rfl⟩,
        by change ‖r‖ ≤ 1; simpa [Metric.mem_closedBall, dist_zero_right] using hr,
        by change ‖s‖ ≤ 1; simpa [Metric.mem_closedBall, dist_zero_right] using hs⟩
  rw [eq]
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hj

private theorem isOpen_materialSkyDomain_local {E : Type} [TopologicalSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) (r : ℝ) : IsOpen (materialSkyDomain Ω r) :=
  (hΩ.preimage continuous_fst).inter
    ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.snd.fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.snd.snd.norm continuous_const)))

private theorem launchTubeOpen (δ D : ℝ) : IsOpen (k5Tube δ D) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem launchPhysicalTubeOpen (δ₁ R₁ : ℝ) : IsOpen (launchPhysicalTube δ₁ R₁) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

/-! ### Part 2: Compact analytic inverses & joint Moser chart (`CompactSkyInverse`..`JointMarkedMoserChart`) -/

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

private theorem jointMarkedMoserInverse {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (M : E × P9Pt → P9Pt) (C : Set E) (compact : IsCompact C)
    (analytic : ∀ p ∈ C, ∀ z, CompactModelSky z → AnalyticAt ℂ M (p, z))
    (central : ∀ p ∈ C, ∀ z, CompactModelSky z →
      M (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun y => M (p, y)) z = fderiv ℂ generationFlatToPhysical z) :
    let H := fun z : E × P9Pt => (z.1, M z)
    let K := C ×ˢ {z | CompactModelSky z}
    ∃ (U V : Set (E × P9Pt)) (J : E × P9Pt → P9Pt),
      IsOpen U ∧ K ⊆ U ∧ IsOpen V ∧ H '' K ⊆ V ∧
      MapsTo (fun z => (z.1, J z)) V U ∧
      (∀ z ∈ U, J (H z) = z.2) ∧
      (∀ z ∈ V, M (z.1, J z) = z.2) ∧ AnalyticOnNhd ℂ J V := by
  let H := fun z : E × P9Pt => (z.1, M z)
  let K := C ×ˢ {z | CompactModelSky z}
  have embedded : InjOn H K := by
    intro a ha b hb e
    have pairP : (H a).1 = (H b).1 := congrArg (fun q : E × P9Pt => q.1) e
    have pairZ : (H a).2 = (H b).2 := congrArg (fun q : E × P9Pt => q.2) e
    change M a = M b at pairZ
    have ea : M a = generationFlatToPhysical a.2 := (central _ ha.1 _ ha.2).1
    have eb : M b = generationFlatToPhysical b.2 := (central _ hb.1 _ hb.2).1
    have eqFlat := ea.symm.trans (pairZ.trans eb)
    have second := (flatInverseCharts a.2).1.symm.trans
      ((congrArg generationFlatFromPhysical eqFlat).trans (flatInverseCharts b.2).1)
    exact Prod.ext pairP second
  have reg (a : E × P9Pt) (ha : a ∈ K) :
      ∃ L : P9Pt ≃L[ℂ] P9Pt, HasFDerivAt (fun z => M (a.1, z)) (L : P9Pt →L[ℂ] P9Pt) a.2 := by
    let F := generationFlatToPhysical
    let J := generationFlatFromPhysical
    let L := fderiv ℂ F a.2
    have haF := (flatForwardAnalytic a.2).differentiableAt.hasFDerivAt
    have haJ := (flatInverseAnalytic (F a.2)).differentiableAt.hasFDerivAt
    have dI : HasFDerivAt (id : P9Pt → P9Pt) ((fderiv ℂ J (F a.2)).comp L) a.2 := by
      rw [← show J ∘ F = id from funext fun z => (flatInverseCharts z).1]
      exact haJ.comp a.2 haF
    have de := dI.unique (hasFDerivAt_id a.2)
    have inj : Function.Injective L := by
      intro u v eq
      have back (w : P9Pt) : fderiv ℂ J (F a.2) (L w) = w :=
        congrArg (fun A : P9Pt →L[ℂ] P9Pt => A w) de
      exact (back u).symm.trans ((congrArg (fderiv ℂ J (F a.2)) eq).trans (back v))
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp inj
    let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr surj)
    refine ⟨iso, ?_⟩
    rw [show (iso : P9Pt →L[ℂ] P9Pt) = L from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    change HasFDerivAt (fun z => M (a.1, z)) (fderiv ℂ generationFlatToPhysical a.2) a.2
    rw [← (central a.1 ha.1 a.2 ha.2).2]
    exact ((analytic _ ha.1 _ ha.2).comp (f := fun z => (a.1, z))
      (analyticAt_const.prod analyticAt_id)).differentiableAt.hasFDerivAt
  exact compactParameterInverse M K (compact.prod compactModelSky_isCompact_local) embedded
    (fun z hz => analytic z.1 hz.1 z.2 hz.2) reg

private theorem prepareJointMarkedMoserChart {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (Ω C : Set E) (openΩ : IsOpen Ω) (compact : IsCompact C) (retained : C ⊆ Ω)
    (M : E × P9Pt → P9Pt) (O : Set (E × P9Pt)) (openO : IsOpen O)
    (coreO : Ω ×ˢ {z | CompactModelSky z} ⊆ O)
    (analytic : AnalyticOnNhd ℂ M O)
    (central : ∀ p ∈ Ω, ∀ z, CompactModelSky z →
      M (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun y => M (p, y)) z = fderiv ℂ generationFlatToPhysical z) :
    Nonempty (JointMarkedMoserChart Ω C M O) := by
  let H := fun z : E × P9Pt => (z.1, M z)
  let K := C ×ˢ {z | CompactModelSky z}
  obtain ⟨U₀, V₀, J, ou₀, cu₀, ov₀, cv₀, _, left, right, hol⟩ :=
    jointMarkedMoserInverse M C compact
      (fun p hp z hz => analytic (p, z) (coreO ⟨retained hp, hz⟩))
      (fun p hp => central p (retained hp))
  let U := U₀ ∩ O
  let P := fun z : E × P9Pt => (z.1, J z)
  let V := interior (V₀ ∩ P ⁻¹' U)
  have ou : IsOpen U := ou₀.inter openO
  have cu : K ⊆ U := fun _ hz => ⟨cu₀ hz, coreO ⟨retained hz.1, hz.2⟩⟩
  have cv (z : E × P9Pt) (hz : z ∈ K) : H z ∈ V := by
    have hv : H z ∈ V₀ := cv₀ ⟨z, hz, rfl⟩
    have atP : ContinuousAt P (H z) := continuous_fst.continuousAt.prodMk (hol _ hv).continuousAt
    have eq : P (H z) = z := Prod.ext (show (P (H z)).1 = z.1 from rfl) (left z (cu₀ hz))
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (ov₀.mem_nhds hv) (atP.preimage_mem_nhds (ou.mem_nhds (eq.symm ▸ cu hz)))
  let S := interior (U ∩ H ⁻¹' V)
  have subsetS : S ⊆ U ∩ H ⁻¹' V := interior_subset
  have centralS : K ⊆ S := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    have d : ContinuousAt H z := continuous_fst.continuousAt.prodMk (analytic z (cu hz).2).continuousAt
    exact inter_mem (ou.mem_nhds (cu hz)) (d.preimage_mem_nhds (isOpen_interior.mem_nhds (cv z hz)))
  obtain ⟨B, Z, ob, _, contains, around, inside⟩ :=
    generalized_tube_lemma compact compactModelSky_isCompact_local isOpen_interior centralS
  have common (p : E) (hp : p ∈ B ∩ Ω) (z : P9Pt) (hz : CompactModelSky z) :
      (p, z) ∈ U ∩ H ⁻¹' V := subsetS (inside ⟨hp.1, around hz⟩)
  have subV : V ⊆ V₀ ∩ P ⁻¹' U := interior_subset
  exact ⟨
    { base := B ∩ Ω
      source := U
      target := V
      pull := J
      openBase := ob.inter openΩ
      openSource := ou
      openTarget := isOpen_interior
      containsParams := subset_inter contains retained
      baseWithin := inter_subset_right
      sourceWithin := inter_subset_right
      markedSource := fun p hp z hz => (common p hp z hz).1
      markedTarget := fun p hp z hz => (common p hp z hz).2
      pullMaps := fun _ hz => (subV hz).2
      left := fun z hz => left z hz.1
      right := fun z hz => right z (subV hz).1
      analytic := fun z hz => hol z (subV hz).1 }⟩

/-! ### Part 3: Central sky branch gradient (`CentralHitGradient`) -/

private theorem centralBaseZero (c : Bool × Bool) (z : ℂ × ℂ) :
    hitBase c ![0, 0, 0, z.1, z.2] = 0 := by
  funext j
  unfold hitBase
  split_ifs <;> rfl

private theorem centralSkyBranchValue (branch : T_4_2_sky_branch)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T) (c : Bool × Bool) (q : ℂ × ℂ)
    (hq₁ : ‖q.1‖ < 5 / 4) (hq₂ : ‖q.2‖ < 5 / 4) :
    skyBranch F γ T R 0 c q = (![0, 0, 0, q.1, q.2], 1, 0) := by
  have data' := data
  obtain ⟨hR, hRT, _, _, _, _, hγ, hdir, _, _, _, _, _⟩ := data'
  have hzero : ‖(0 : Point)‖ < R := by simpa using hR
  have hT : 0 < T := by linarith
  let w : Fin 5 → ℂ := ![0, 0, 0, q.1, q.2]
  let k := (F 0).mulVec (nullDir c q)
  have hbase : hitBase c w = 0 := centralBaseZero c q
  have hk : ‖k‖ < K := hdir c 0 q hzero (by linarith) (by linarith)
  have hc : canonDir F c w = k := by simp [canonDir, hbase, hitDir, w, k]
  have hw : w ∈ canonChart R c := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [hbase] using hR
    · change ‖q.1‖ < 2
      linarith
    · change ‖q.2‖ < 2
      linarith
  obtain ⟨hΓ0, hΓt, _⟩ := hγ.2 0 k hzero hk
  have hh : skyHits F γ T R 0 c q w 1 0 := by
    exact ⟨hw, one_ne_zero, by simpa using hT, hΓ0.trans hbase.symm, by simpa [hc] using hΓt⟩
  have hx : ‖(0 : Point)‖ < R / 5 := by simp; linarith
  obtain ⟨e₁, e₂, e₃⟩ := ((branch g F γ ρ R K T R T data hR le_rfl hRT le_rfl).1
    0 c q hx hq₁ hq₂).2 w 1 0 hh
  exact Prod.ext e₁.symm (Prod.ext e₂.symm e₃.symm)

private theorem centralDirectionDiff (c : Bool × Bool) : Differentiable ℂ (nullDir c) := by
  intro z
  rw [differentiableAt_pi]
  intro i
  unfold nullDir p1Spinor
  split_ifs <;> fun_prop

private theorem centralInitializedFlowDerivative (γ : Point → Point → ℂ → Point)
    (ρ K : ℝ) (k : Point) (hρ : 0 < ρ) (hK : ‖k‖ < K)
    (flow : ∀ x k' : Point, ‖x‖ < ρ → ‖k'‖ < K → γ x k' 0 = x ∧ deriv (γ x k') 0 = k')
    (joint : DifferentiableAt ℂ (fun p : Point × Point × ℂ => γ p.1 p.2.1 p.2.2) (0, k, 0))
    (v dk : Point) (dt : ℂ) :
    fderiv ℂ (fun p : Point × Point × ℂ => γ p.1 p.2.1 p.2.2) (0, k, 0) (v, dk, dt)
      = v + dt • k := by
  let Γ := fun p : Point × Point × ℂ => γ p.1 p.2.1 p.2.2
  have hk0 := (flow 0 k (by simpa using hρ) hK).2
  have lineX : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have lineK : HasDerivAt (fun t : ℂ => k + t • dk) dk 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const dk).const_add k
  have line : HasDerivAt (fun t : ℂ => (t • v, k + t • dk, (0 : ℂ)))
      (v, dk, 0) 0 := by
    have htail := lineK.hasFDerivAt.prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ)).hasFDerivAt
    simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
      using (lineX.hasFDerivAt.prodMk htail).hasDerivAt
  have hbase : fderiv ℂ Γ (0, k, 0) (v, dk, 0) = v := by
    have h := joint.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
    apply (h.congr_of_eventuallyEq ?_).unique lineX
    have ex : ∀ᶠ t : ℂ in 𝓝 0, ‖t • v‖ < ρ := by
      apply lineX.continuousAt.norm.eventually_lt continuousAt_const
      simpa using hρ
    have ek : ∀ᶠ t : ℂ in 𝓝 0, ‖k + t • dk‖ < K := by
      apply lineK.continuousAt.norm.eventually_lt continuousAt_const
      simpa using hK
    filter_upwards [ex, ek] with t hx ht
    exact (flow (t • v) (k + t • dk) hx ht).1.symm
  have htime : fderiv ℂ Γ (0, k, 0) (0, 0, 1) = k := by
    have htail : HasDerivAt (fun t : ℂ => (k, t)) (0, 1) 0 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) k (0 : ℂ)).hasDerivAt
    have hl : HasDerivAt (fun t : ℂ => ((0 : Point), k, t)) (0, 0, 1) 0 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : Point) (k, (0 : ℂ))).comp_hasDerivAt 0 htail
    have h := joint.hasFDerivAt.comp_hasDerivAt 0 hl
    exact h.deriv.symm.trans hk0
  have sum : ((v, dk, dt) : Point × Point × ℂ) = (v, dk, 0) + dt • (0, 0, 1) := by
    ext <;> simp
  show fderiv ℂ Γ (0, k, 0) (v, dk, dt) = _
  rw [sum, map_add, map_smul, hbase, htime]

private theorem centralSkyBranchReadout (branch : T_4_2_sky_branch)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T) (c : Bool × Bool)
    (X : MPt → MPt) (U : MPt → ℂ × ℂ) (X0 : X 0 = 0)
    (dX : HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0)
    (dU : DifferentiableAt ℂ U 0) (hq₁ : ‖(U 0).1‖ < 5 / 4) (hq₂ : ‖(U 0).2‖ < 5 / 4)
    (L : MPt →L[ℂ] ℂ) (kills : L (nullDir c (U 0)) = 0) (v : MPt) :
    fderiv ℂ (fun x => L (hitBase c (skyBranch F γ T R (X x) c (U x)).1)) 0 v = L v := by
  let B := fun x : MPt => skyBranch F γ T R (X x) c (U x)
  let I := fun x : MPt => (F (X x)).mulVec (nullDir c (U x))
  let Γ := fun p : Point × Point × ℂ => γ p.1 p.2.1 p.2.2
  let k := nullDir c (U 0)
  have data' := data
  obtain ⟨hR, hRT, _, _, _, frame, geodesic, hdir, _, ga, _, _, _⟩ := data'
  obtain ⟨branchProp, branchDiff⟩ := branch g F γ ρ R K T R T data hR le_rfl hRT le_rfl
  have hRx : ‖X 0‖ < R / 5 := by rw [X0, norm_zero]; linarith
  have hK : ‖k‖ < K := by
    have h := hdir c 0 (U 0) (by simpa using hR) (by linarith) (by linarith)
    simpa [k, frame.1] using h
  have hI0 : I 0 = k := by simp [I, k, X0, frame.1]
  have hB0 := centralSkyBranchValue branch g F γ ρ R K T data c (U 0) hq₁ hq₂
  have hτ0 : (B 0).2.2 = 0 := by simp [B, X0, hB0]
  have hopen : IsOpen {p : MPt × (ℂ × ℂ) | ‖p.1‖ < R / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hmem : (X 0, U 0) ∈ {p : MPt × (ℂ × ℂ) |
      ‖p.1‖ < R / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} := ⟨hRx, hq₁, hq₂⟩
  have atBranch : DifferentiableAt ℂ
      (fun y : MPt × (ℂ × ℂ) => skyBranch F γ T R y.1 c y.2) (X 0, U 0) :=
    (branchDiff c _ hmem).differentiableAt (hopen.mem_nhds hmem)
  have hdB : DifferentiableAt ℂ B 0 :=
    DifferentiableAt.comp (g := fun y : MPt × (ℂ × ℂ) => skyBranch F γ T R y.1 c y.2)
      (f := fun x : MPt => (X x, U x)) (0 : MPt) atBranch (dX.differentiableAt.prodMk dU)
  have hdI : DifferentiableAt ℂ I 0 := by
    rw [differentiableAt_pi]
    intro a
    simp only [I, Matrix.mulVec, dotProduct]
    apply DifferentiableAt.fun_sum
    intro b _
    have hf := (frame.2 (X 0) (mem_ball_zero_iff.mpr (by rw [X0, norm_zero]; exact hR))).1 a b
    exact (hf.differentiableAt.comp _ dX.differentiableAt).mul
      (differentiableAt_pi.mp ((centralDirectionDiff c (U 0)).comp _ dU) b)
  have hj : DifferentiableAt ℂ Γ (0, k, 0) :=
    (ga _ ⟨by simpa using hR, hK, by rw [norm_zero]; linarith⟩).differentiableAt
  let par := fun x : MPt => (X x, I x, (B x).2.2)
  have p0 : par 0 = (0, k, 0) := by simp [par, X0, hI0, hτ0]
  have parDiff : HasFDerivAt par
      ((ContinuousLinearMap.id ℂ MPt).prod ((fderiv ℂ I 0).prod (fderiv ℂ (fun x => (B x).2.2) 0))) 0 :=
    dX.prodMk (hdI.hasFDerivAt.prodMk hdB.snd.snd.hasFDerivAt)
  have hj' : DifferentiableAt ℂ Γ (par 0) := by rwa [p0]
  have derivChain := hj'.hasFDerivAt.comp 0 parDiff
  have heq : (fun x => hitBase c (B x).1) =ᶠ[𝓝 0] Γ ∘ par := by
    have near := (dX.continuousAt.prodMk dU.continuousAt).tendsto.eventually (hopen.mem_nhds hmem)
    filter_upwards [near] with x hx
    exact ((branchProp (X x) c (U x) hx.1 hx.2.1 hx.2.2).1.2.2.2.1).symm
  have hD := (L.hasFDerivAt.comp 0 (derivChain.congr_of_eventuallyEq heq)).fderiv
  change fderiv ℂ (L ∘ fun x => hitBase c (B x).1) 0 v = L v
  rw [hD, p0]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  rw [centralInitializedFlowDerivative γ R K k hR hK
    (fun x k' hx hk' => ⟨(geodesic.2 x k' hx hk').1, (geodesic.2 x k' hx hk').2.1⟩) hj]
  have hn : L k = 0 := kills
  rw [map_add, map_smul, hn, smul_zero, add_zero]

/-! ### Part 4: Joint physical direction chart & four-evaluation (`JointPhysicalDirectionChart`..`JointFourSkyCharts`) -/

private theorem materialSkyAngleCore_bounds {u : ℂ × ℂ} (hu : u ∈ materialSkyAngleCore) :
    ‖u.1‖ ≤ 1 ∧ ‖u.2‖ ≤ 1 := by
  simpa [Prod.norm_def] using (mem_closedBall_zero_iff.mp hu)

private theorem materialSkyAngleCore_neg {u : ℂ × ℂ} (hu : u ∈ materialSkyAngleCore) :
    -u ∈ materialSkyAngleCore :=
  mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp hu)

private theorem materialSkyAngleCore_compact : IsCompact materialSkyAngleCore :=
  isCompact_closedBall _ _

private def modelSkyCenter (u : ℂ × ℂ) : P9Pt := ![0, 0, u.1, 0, u.2]

private theorem modelSkyCenter_marked {u : ℂ × ℂ} (hu : u ∈ materialSkyAngleCore) :
    CompactModelSky (modelSkyCenter u) := by
  obtain ⟨h₁, h₂⟩ := materialSkyAngleCore_bounds hu
  exact ⟨⟨rfl, rfl, rfl⟩, h₁, h₂⟩

private theorem flatModelSkyCenter (u : ℂ × ℂ) :
    generationFlatToPhysical (modelSkyCenter (-u)) = ![0, 0, 0, u.1, u.2] := by
  funext j
  fin_cases j <;> simp [generationFlatToPhysical, modelSkyCenter]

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

private def jointPhysicalDirectionProjection {E : Type} (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point) (R T : ℝ) (c : Bool × Bool)
    (J : E × P9Pt → P9Pt) (z : MaterialPhysicalAngleInputLocal E) : ℂ × ℂ :=
  let w := (materialSkyBranch F Γ T R c (z.1.1, z.1.2, z.2)).1
  let y := J (z.1.1, w)
  (y 2, y 4)

private theorem prepareJointPhysicalDirectionChart {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω C : Set E} (openΩ : IsOpen Ω) (compact : IsCompact C)
    {M : E × P9Pt → P9Pt} {O : Set (E × P9Pt)}
    (moser : JointMarkedMoserChart Ω C M O)
    (first : ∀ p ∈ Ω, ∀ z, CompactModelSky z → M (p, z) = generationFlatToPhysical z)
    (branch : T_4_2_sky_branch)
    (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point) (ρ R K T : ℝ) (c : Bool × Bool)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (jointHit : AnalyticOnNhd ℂ (materialSkyBranch F Γ T R c) (materialSkyDomain Ω R)) :
    Nonempty (JointPhysicalDirectionChart Ω C M O moser F Γ R T c) := by
  let Hit := materialSkyBranch F Γ T R c
  let A := jointPhysicalDirectionProjection F Γ R T c moser.pull
  let Core := (C ×ˢ ({0} : Set MPt)) ×ˢ materialSkyAngleCore
  have coreCompact : IsCompact Core :=
    (compact.prod isCompact_singleton).prod materialSkyAngleCore_compact
  have atCenter (p : E) (hp : p ∈ moser.base) (u : ℂ × ℂ) (hu : u ∈ materialSkyAngleCore) :
      (p, 0, u) ∈ materialSkyDomain Ω R ∧ (p, (Hit (p, 0, u)).1) ∈ moser.target ∧
        moser.pull (p, (Hit (p, 0, u)).1) = modelSkyCenter (-u) := by
    have hP := moser.baseWithin hp
    obtain ⟨u₁, u₂⟩ := materialSkyAngleCore_bounds hu
    have h₁ := u₁.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
    have h₂ := u₂.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
    have hR := (data p hP).1
    have zero : ‖(0 : MPt)‖ < R / 5 := by simp; linarith
    have hz : CompactModelSky (modelSkyCenter (-u)) :=
      modelSkyCenter_marked (materialSkyAngleCore_neg hu)
    have hit := congrArg Prod.fst (centralSkyBranchValue branch (g p) (fun y => F (p, y))
      (fun x k t => Γ (p, x, k, t)) ρ R K T (data p hP) c u h₁ h₂)
    have eh : (Hit (p, 0, u)).1 = M (p, modelSkyCenter (-u)) :=
      hit.trans ((first p hP _ hz).trans (flatModelSkyCenter u)).symm
    refine ⟨⟨hP, zero, h₁, h₂⟩, ?_, ?_⟩
    · rw [eh]
      exact moser.markedTarget p hp _ hz
    · rw [eh]
      exact moser.left (p, modelSkyCenter (-u)) (moser.markedSource p hp _ hz)
  have centerAngle (p : E) (hp : p ∈ moser.base) (u : ℂ × ℂ) (hu : u ∈ materialSkyAngleCore) :
      A ((p, 0), u) = -u := by
    change (moser.pull (p, (Hit (p, 0, u)).1) 2, moser.pull (p, (Hit (p, 0, u)).1) 4) = -u
    rw [(atCenter p hp u hu).2.2]
    rfl
  have aA (z : MaterialPhysicalAngleInputLocal E)
      (hz : (z.1.1, z.1.2, z.2) ∈ materialSkyDomain Ω R)
      (hw : (z.1.1, (Hit (z.1.1, z.1.2, z.2)).1) ∈ moser.target) : AnalyticAt ℂ A z := by
    let rebracket := fun v : MaterialPhysicalAngleInputLocal E => (v.1.1, v.1.2, v.2)
    have ap : AnalyticAt ℂ (fun v : MaterialPhysicalAngleInputLocal E => v.1.1) z :=
      analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
    have ax : AnalyticAt ℂ (fun v : MaterialPhysicalAngleInputLocal E => v.1.2) z :=
      analyticAt_snd.comp (f := Prod.fst) analyticAt_fst
    have ab : AnalyticAt ℂ rebracket z := ap.prod (ax.prod analyticAt_snd)
    have ah : AnalyticAt ℂ (fun v => (Hit (rebracket v)).1) z :=
      analyticAt_fst.comp (f := Hit ∘ rebracket) ((jointHit _ hz).comp (f := rebracket) ab)
    have aj : AnalyticAt ℂ (fun v => moser.pull (v.1.1, (Hit (rebracket v)).1)) z :=
      (moser.analytic _ hw).comp (f := fun v => (v.1.1, (Hit (rebracket v)).1)) (ap.prod ah)
    exact ((analyticAt_pi_iff.mp aj) 2).prod ((analyticAt_pi_iff.mp aj) 4)
  have coreA (z : MaterialPhysicalAngleInputLocal E) (hz : z ∈ Core) : AnalyticAt ℂ A z := by
    rcases z with ⟨⟨p, x⟩, u⟩
    have x₀ : x = 0 := mem_singleton_iff.mp hz.1.2
    subst x
    obtain ⟨hd, hj, _⟩ := atCenter p (moser.containsParams hz.1.1) u hz.2
    exact aA _ hd hj
  have shape (z : MaterialPhysicalAngleInputLocal E) (hz : z ∈ Core) : A z = -z.2 := by
    rcases z with ⟨⟨p, x⟩, u⟩
    have x₀ : x = 0 := mem_singleton_iff.mp hz.1.2
    subst x
    exact centerAngle p (moser.containsParams hz.1.1) u hz.2
  have embedded : InjOn (fun z : MaterialPhysicalAngleInputLocal E => (z.1, A z)) Core := by
    intro a ha b hb e
    apply Prod.ext
    · have h : (a.1, A a).1 = (b.1, A b).1 :=
        congrArg (fun q : MaterialPhysicalAngleInputLocal E => q.1) e
      exact h
    · have h : (a.1, A a).2 = (b.1, A b).2 :=
        congrArg (fun q : MaterialPhysicalAngleInputLocal E => q.2) e
      change A a = A b at h
      rw [shape a ha, shape b hb] at h
      exact neg_injective h
  have reg (z : MaterialPhysicalAngleInputLocal E) (hz : z ∈ Core) :
      ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
        HasFDerivAt (fun v => A (z.1, v)) (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z.2 := by
    rcases z with ⟨⟨p, x⟩, u⟩
    have x₀ : x = 0 := mem_singleton_iff.mp hz.1.2
    subst x
    have a : AnalyticAt ℂ (fun v : ℂ × ℂ => A ((p, 0), v)) u :=
      (coreA ((p, 0), u) hz).comp (f := fun v : ℂ × ℂ => ((p, 0), v))
        (analyticAt_const.prod analyticAt_id)
    have e := analyticOnAngleCore_germ hz.2 a analyticAt_id.neg
      (fun v hv => centerAngle p (moser.containsParams hz.1.1) v hv)
    refine ⟨ContinuousLinearEquiv.neg ℂ, ?_⟩
    exact (hasFDerivAt_id u).neg.congr_of_eventuallyEq e
  obtain ⟨U, V, G, ou, cu, ov, cv, _, left, right, hol⟩ :=
    compactParameterInverse A Core coreCompact embedded coreA reg
  let moved := fun z : MaterialPhysicalAngleInputLocal E => (z.1.1, z.1.2, G z)
  let hitAtMoved := fun z : MaterialPhysicalAngleInputLocal E => (z.1.1, (Hit (moved z)).1)
  let negated := fun z : MaterialPhysicalAngleInputLocal E => (z.1, -z.2)
  let S := (V ∩ negated ⁻¹' U) ∩
    (moved ⁻¹' materialSkyDomain Ω R ∩ hitAtMoved ⁻¹' moser.target)
  have centerS : Core ⊆ interior S := by
    rintro ⟨⟨p, x⟩, u⟩ hz
    have x₀ : x = 0 := mem_singleton_iff.mp hz.1.2
    subst x
    let z : MaterialPhysicalAngleInputLocal E := ((p, 0), u)
    have hull : ((p, 0), -u) ∈ Core := ⟨hz.1, materialSkyAngleCore_neg hz.2⟩
    have ea : A ((p, 0), -u) = u := (shape _ hull).trans (neg_neg u)
    have ep : ((p, 0), A ((p, 0), -u)) = z := Prod.ext (show (p, 0) = z.1 from rfl) ea
    have zv : z ∈ V := cv ⟨((p, 0), -u), hull, ep⟩
    have G0 : G z = -u := ep ▸ left _ (cu hull)
    have pm : moved z = (p, 0, -u) := by dsimp [moved, z]; exact congrArg (fun u => (p, 0, u)) G0
    obtain ⟨hm, hw, _⟩ := atCenter p (moser.containsParams hz.1.1) (-u) (materialSkyAngleCore_neg hz.2)
    have nz : ContinuousAt negated z := continuous_fst.continuousAt.prodMk continuous_snd.continuousAt.neg
    have mz : ContinuousAt moved z :=
      continuous_fst.continuousAt.fst.prodMk
        (continuous_fst.continuousAt.snd.prodMk (hol z zv).continuousAt)
    have mDom : moved z ∈ materialSkyDomain Ω R := pm.symm ▸ hm
    have wz : ContinuousAt hitAtMoved z :=
      continuous_fst.continuousAt.fst.prodMk
        (((jointHit _ mDom).continuousAt.comp mz).fst)
    have target : hitAtMoved z ∈ moser.target := by
      change (p, (Hit (moved z)).1) ∈ moser.target
      rw [pm]
      exact hw
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem
      (inter_mem (ov.mem_nhds zv) (nz.preimage_mem_nhds (ou.mem_nhds (cu hull))))
      (inter_mem (mz.preimage_mem_nhds ((isOpen_materialSkyDomain_local openΩ R).mem_nhds mDom))
        (wz.preimage_mem_nhds (moser.openTarget.mem_nhds target)))
  let rot := fun z : MaterialSkyParameter E => ((z.1, z.2.1), z.2.2)
  have rotContinuous : Continuous rot :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have coreRot : C ×ˢ (({0} : Set MPt) ×ˢ materialSkyAngleCore) ⊆ rot ⁻¹' interior S :=
    fun _ h => centerS ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  obtain ⟨B, V', ob, ov', cb, cv', inside⟩ := generalized_tube_lemma compact
    (isCompact_singleton.prod materialSkyAngleCore_compact) (isOpen_interior.preimage rotContinuous) coreRot
  obtain ⟨X, Q, ox, oq, zero, qcore, sub⟩ :=
    generalized_tube_lemma isCompact_singleton materialSkyAngleCore_compact ov' cv'
  have common (p : E) (hp : p ∈ B ∩ moser.base) (x : MPt) (hx : x ∈ X)
      (q : ℂ × ℂ) (hq : q ∈ Q) : rot (p, x, q) ∈ S :=
    interior_subset (inside ⟨hp.1, sub ⟨hx, hq⟩⟩)
  refine ⟨
    { base := B ∩ moser.base
      points := X
      directions := Q
      oldDirection := G ∘ rot
      openBase := ob.inter moser.openBase
      openPoints := ox
      openDirections := oq
      containsParams := subset_inter cb moser.containsParams
      baseWithin := inter_subset_right
      containsMark := zero rfl
      containsDirections := qcore
      analytic := ?_
      mark := ?_
      readsHit := ?_ }⟩
  · intro z hz
    have x : AnalyticAt ℂ (fun z : MaterialSkyParameter E => z.2.1) z :=
      analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
    have u : AnalyticAt ℂ (fun z : MaterialSkyParameter E => z.2.2) z :=
      analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
    exact (hol _ (common z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2).1.1).comp
      (f := rot) ((analyticAt_fst.prod x).prod u)
  · intro p hp q hq
    have near := (common p hp 0 (zero rfl) q (qcore hq)).1.2
    have ng : A ((p, 0), -q) = q :=
      (centerAngle p hp.2 (-q) (materialSkyAngleCore_neg hq)).trans (neg_neg q)
    have val : G ((p, 0), A ((p, 0), -q)) = -q := left ((p, 0), -q) near
    rw [ng] at val
    exact val
  · intro p hp x hx q hq
    have dom := common p hp x hx q hq
    have phys := dom.2.2
    exact ⟨dom.2.1, phys, moser.sourceWithin (moser.pullMaps phys),
      moser.right _ phys, right _ dom.1.1⟩

private def northGraphCovector (q : K5Dir) : MPt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (0, 0)) +
    q 0 • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (1, 0)) +
    q 1 • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (0, 1)) +
    (q 0 * q 1) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (1, 1))

private theorem northGraphCovector_apply (q : K5Dir) (v : MPt) :
    northGraphCovector q v = v (0, 0) + q 0 * v (1, 0) + q 1 * v (0, 1) + q 0 * q 1 * v (1, 1) :=
  rfl

private def northModelCenter (q : K5Dir) : P9Pt := ![0, 0, q 0, 0, q 1]

private def actualNorthGraphPoint (P : GenerationPresentation) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (R T : ℝ) (J : P9Pt → P9Pt)
    (u : MPt → ℂ × ℂ) (x : MPt) : P9Pt :=
  J (skyBranch F γ T R x (P.physicalChart (false, false)) (u x)).1

private theorem actualNorthGraphFirstJet
    (branch : T_4_2_sky_branch) (localBranch : T_4_2_sky_local)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (q : K5Dir) (hq : ‖q‖ ≤ 1) (M J : P9Pt → P9Pt) (u : MPt → ℂ × ℂ)
    (dU : DifferentiableAt ℂ u 0) (u₀ : u 0 = (-q 0, -q 1))
    (anaM : AnalyticAt ℂ M (northModelCenter q))
    (anaJ : AnalyticAt ℂ J (M (northModelCenter q)))
    (markM : M (northModelCenter q) = generationFlatToPhysical (northModelCenter q))
    (dMarkM : fderiv ℂ M (northModelCenter q) = fderiv ℂ generationFlatToPhysical (northModelCenter q))
    (left : J (M (northModelCenter q)) = northModelCenter q)
    (right : ∀ᶠ x in 𝓝 (0 : MPt), M (actualNorthGraphPoint P F γ R T J u x) =
      (skyBranch F γ T R x (P.physicalChart (false, false)) (u x)).1)
    (angle : ∀ᶠ x in 𝓝 (0 : MPt), actualNorthGraphPoint P F γ R T J u x 2 = q 0 ∧
      actualNorthGraphPoint P F γ R T J u x 4 = q 1) :
    let f := k5GraphU ∘ actualNorthGraphPoint P F γ R T J u
    f 0 = 0 ∧ HasFDerivAt f (northGraphCovector q) 0 := by
  let i : K5Chart := (false, false)
  let e := P.physicalChart
  let c := e i
  let z := northModelCenter q
  let W := fun x : MPt => (skyBranch F γ T R x c (u x)).1
  let Z := actualNorthGraphPoint P F γ R T J u
  let A := hilbertForm g F e i (generationFlatToPhysical z)
  let L := northGraphCovector q
  let atlas := fun x : MPt => atlasCoord (hitTransition F γ T R e)
    (skyFamily F γ T R e x c.1 c.2 (u x)) i
  have hR := data.1
  have ht := data.2.1
  have c₀ : c = (true, true) := present.2.2.2.1 i
  have hq₀ (j : Fin 2) : ‖q j‖ ≤ 1 := (norm_le_pi_norm _ _).trans hq
  have hu₁ : ‖(u 0).1‖ ≤ 1 := by simpa [u₀] using hq₀ 0
  have hu₂ : ‖(u 0).2‖ ≤ 1 := by simpa [u₀] using hq₀ 1
  have hh₁ := hu₁.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
  have hh₂ := hu₂.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
  have hx : ‖(0 : MPt)‖ < R / 5 := by simp; linarith
  have flatValue : generationFlatToPhysical z = ![0, 0, 0, -q 0, -q 1] := by
    funext j
    fin_cases j <;> simp [generationFlatToPhysical, z, northModelCenter]
  have W0 : W 0 = M z := by
    have hit := congrArg Prod.fst (centralSkyBranchValue branch g F γ ρ R K T data c (u 0) hh₁ hh₂)
    change W 0 = ![0, 0, 0, (u 0).1, (u 0).2] at hit
    calc
      W 0 = ![0, 0, 0, -q 0, -q 1] := by simpa only [u₀] using hit
      _ = generationFlatToPhysical z := flatValue.symm
      _ = M z := markM.symm
  have Z0 : Z 0 = z := by
    change J (W 0) = z
    rw [W0]
    exact left
  have localEq : atlas =ᶠ[𝓝 (0 : MPt)] W := by
    have near := (localBranch g F γ ρ R K T R T K5Chart e (hitTransition F γ T R e)
      data hR le_rfl ht le_rfl tr 0 c.1 c.2 (u 0) hx).2
    have paired := (continuousAt_id.prodMk dU.continuousAt).tendsto
    have chart : skyChart c.1 c.2 (u 0) = c := by simp [skyChart, p1Normal, hu₁, hu₂]
    filter_upwards [paired.eventually near] with x h
    simpa [atlas, W, AtlasSame, atlasCoord, chart, c, e] using h.2.2.2.2
  have hBox : IsOpen {p : MPt × (ℂ × ℂ) | ‖p.1‖ < R / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have mem : (0, u 0) ∈ {p : MPt × (ℂ × ℂ) | ‖p.1‖ < R / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} :=
    ⟨hx, hh₁, hh₂⟩
  have dW : DifferentiableAt ℂ W 0 := by
    have hb := (branch g F γ ρ R K T R T data hR le_rfl ht le_rfl).2 c (0, u 0) mem
    exact DifferentiableAt.comp (g := fun p : MPt × (ℂ × ℂ) => (skyBranch F γ T R p.1 c p.2).1)
      (f := fun x : MPt => (x, u x)) (0 : MPt)
      (hb.differentiableAt (hBox.mem_nhds mem)).fst (differentiableAt_id.prodMk dU)
  have dJ : DifferentiableAt ℂ J (W 0) := W0.symm ▸ anaJ.differentiableAt
  have dZ : DifferentiableAt ℂ Z 0 := dJ.comp (f := W) 0 dW
  have dM : DifferentiableAt ℂ M (Z 0) := Z0.symm ▸ anaM.differentiableAt
  have dFlat : DifferentiableAt ℂ generationFlatToPhysical (Z 0) :=
    (flatForwardAnalytic (Z 0)).differentiableAt
  have base0 : hitBase (true, true) (generationFlatToPhysical z) = 0 := by
    rw [flatValue]
    funext j
    simp [hitBase]
  have frameData := data
  obtain ⟨_, _, _, _, _, frame, _⟩ := frameData
  have metric0 : g 0 = FixedTangent.metric := by
    simpa [frame.1] using (frame.2 0 (Metric.mem_ball_self hR)).2.1
  have flatHilbert : A = hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1)
      fixedFlatPhysicalChart i (generationFlatToPhysical z) := by
    have cF : fixedFlatPhysicalChart i = (true, true) := rfl
    change hilbertForm g F e i (generationFlatToPhysical z) = _
    unfold hilbertForm hilbertCovec canonDir
    rw [show e i = (true, true) from c₀, cF, base0, metric0, frame.1]
  have Aread (w : P9Pt) : A w = q 1 * w 0 + q 0 * w 1 + w 2 := by
    rw [flatHilbert, flatHilbertInFixedCoordinates]
    simp [z, northModelCenter, i, generationHilbertFrameSign]
  have contact (w : P9Pt) : A w = L (hitBase c w) := by
    rw [Aread, show L = northGraphCovector q from rfl, northGraphCovector_apply, c₀]
    simp [hitBase, p1Hat, p1Other]
    ring
  have annihilates : L (nullDir c (u 0)) = 0 := by
    rw [show L = northGraphCovector q from rfl, c₀, u₀, northGraphCovector_apply]
    simp [nullDir, p1Spinor, p1Hat]
    ring
  have pullback : (A ∘ atlas) =ᶠ[𝓝 0] (fun x => L (hitBase c (W x))) := by
    filter_upwards [localEq] with x he
    exact (congrArg A he).trans (contact (W x))
  have physicalDerivative : fderiv ℂ (A ∘ atlas) 0 = L := by
    rw [pullback.fderiv_eq]
    ext v
    exact centralSkyBranchReadout branch g F γ ρ R K T data c id u rfl (hasFDerivAt_id 0)
      dU hh₁ hh₂ L annihilates v
  have physicalMoser : (A ∘ atlas) =ᶠ[𝓝 0] (A ∘ M ∘ Z) := by
    filter_upwards [localEq, right] with x h₁ h₂
    exact congrArg A (h₁.trans h₂.symm)
  have chain (Q : P9Pt → P9Pt) (dQ : DifferentiableAt ℂ Q (Z 0)) :
      fderiv ℂ (A ∘ Q ∘ Z) 0 = A.comp ((fderiv ℂ Q (Z 0)).comp (fderiv ℂ Z 0)) :=
    (A.hasFDerivAt.comp 0 (dQ.hasFDerivAt.comp 0 dZ.hasFDerivAt)).fderiv
  have sameDeriv : fderiv ℂ (A ∘ M ∘ Z) 0 = fderiv ℂ (A ∘ generationFlatToPhysical ∘ Z) 0 := by
    rw [chain M dM, chain generationFlatToPhysical dFlat, Z0, dMarkM]
  have scalar : (A ∘ generationFlatToPhysical ∘ Z) =ᶠ[𝓝 0] k5GraphU ∘ Z := by
    filter_upwards [angle] with x he
    change A (generationFlatToPhysical (Z x)) = k5GraphU (Z x)
    have e₂ : Z x 2 = q 0 := he.1
    have e₄ : Z x 4 = q 1 := he.2
    rw [Aread]
    simp [generationFlatToPhysical, k5GraphU, e₂, e₄]
    ring
  rw [physicalMoser.fderiv_eq, sameDeriv, scalar.fderiv_eq] at physicalDerivative
  have dif (j : Fin 5) : DifferentiableAt ℂ (fun x => Z x j) 0 := differentiableAt_pi.mp dZ j
  have dg : DifferentiableAt ℂ (k5GraphU ∘ Z) 0 := (dif 0).add ((dif 2).mul (dif 1))
  have zer : k5GraphU (Z 0) = 0 := by rw [Z0]; simp [z, northModelCenter, k5GraphU]
  refine ⟨zer, ?_⟩
  change HasFDerivAt (k5GraphU ∘ Z) L 0
  rw [← physicalDerivative]
  exact dg.hasFDerivAt

private theorem evaluationDirectionBound (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(![a, b] : K5Dir)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  fin_cases j
  · exact ha
  · exact hb

private theorem generationEvaluation_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → K5Dir → ℂ) (p : E)
    (h : ∀ q : K5Dir, ‖q‖ ≤ 1 → AnalyticAt ℂ (fun y => f y q) p) :
    AnalyticAt ℂ (fun y => generationEvaluation (f y)) p := by
  have a := h ![0, 0] (evaluationDirectionBound 0 0 (by norm_num) (by norm_num))
  have b := h ![1, 0] (evaluationDirectionBound 1 0 (by norm_num) (by norm_num))
  have c := h ![0, 1] (evaluationDirectionBound 0 1 (by norm_num) (by norm_num))
  have d := h ![1, 1] (evaluationDirectionBound 1 1 (by norm_num) (by norm_num))
  apply analyticAt_pi_iff.mpr
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · simpa [generationEvaluation] using a
  · simpa [generationEvaluation] using c.fun_sub a
  · simpa [generationEvaluation] using b.fun_sub a
  · simpa [generationEvaluation] using ((d.fun_sub b).fun_sub c).fun_add a

private theorem fourGraphEvaluationsAtMark (f : MPt → K5Dir → ℂ)
    (jet : ∀ q : K5Dir, ‖q‖ ≤ 1 → f 0 q = 0 ∧
      HasFDerivAt (fun x => f x q) (northGraphCovector q) 0) :
    let E := fun x => generationEvaluation (f x)
    E 0 = 0 ∧ HasFDerivAt E (ContinuousLinearMap.id ℂ MPt) 0 := by
  have a := jet ![0, 0] (evaluationDirectionBound 0 0 (by norm_num) (by norm_num))
  have b := jet ![1, 0] (evaluationDirectionBound 1 0 (by norm_num) (by norm_num))
  have c := jet ![0, 1] (evaluationDirectionBound 0 1 (by norm_num) (by norm_num))
  have d := jet ![1, 1] (evaluationDirectionBound 1 1 (by norm_num) (by norm_num))
  constructor
  · funext j
    simp [generationEvaluation, a.1, b.1, c.1, d.1]
  · let L (j : Index) : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have aa : northGraphCovector ![0, 0] = L (0, 0) := by
      ext v
      simp [northGraphCovector_apply, L]
    have cc : northGraphCovector ![0, 1] - northGraphCovector ![0, 0] = L (0, 1) := by
      ext v
      simp [northGraphCovector_apply, L]
    have bb : northGraphCovector ![1, 0] - northGraphCovector ![0, 0] = L (1, 0) := by
      ext v
      simp [northGraphCovector_apply, L]
    have dd : northGraphCovector ![1, 1] - northGraphCovector ![1, 0] - northGraphCovector ![0, 1] +
        northGraphCovector ![0, 0] = L (1, 1) := by
      ext v
      simp [northGraphCovector_apply, L]
      ring
    apply hasFDerivAt_pi''
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · simpa [generationEvaluation, aa, L, ContinuousLinearMap.comp_id] using a.2
    · simpa [generationEvaluation, cc, L, ContinuousLinearMap.comp_id] using c.2.fun_sub a.2
    · simpa [generationEvaluation, bb, L, ContinuousLinearMap.comp_id] using b.2.fun_sub a.2
    · simpa [generationEvaluation, dd, L, ContinuousLinearMap.comp_id] using
        ((d.2.fun_sub b.2).fun_sub c.2).fun_add a.2

private theorem actualNorthFourPointEvaluationAtMark
    (branch : T_4_2_sky_branch) (localBranch : T_4_2_sky_local)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (M J : P9Pt → P9Pt) (G : MPt × K5Dir → ℂ × ℂ)
    (centralAngle : ∀ q : K5Dir, ‖q‖ ≤ 1 → G (0, q) = (-q 0, -q 1))
    (analyticAngle : ∀ q : K5Dir, ‖q‖ ≤ 1 → AnalyticAt ℂ G (0, q))
    (centralM : ∀ q : K5Dir, ‖q‖ ≤ 1 → let z := northModelCenter q
      M z = generationFlatToPhysical z ∧
      fderiv ℂ M z = fderiv ℂ generationFlatToPhysical z ∧ J (M z) = z ∧
      AnalyticAt ℂ M z ∧ AnalyticAt ℂ J (M z))
    (right : ∀ q : K5Dir, ‖q‖ ≤ 1 → ∀ᶠ x in 𝓝 (0 : MPt),
      M (actualNorthGraphPoint P F γ R T J (fun x => G (x, q)) x) =
        (skyBranch F γ T R x (P.physicalChart (false, false)) (G (x, q))).1)
    (angles : ∀ q : K5Dir, ‖q‖ ≤ 1 → ∀ᶠ x in 𝓝 (0 : MPt),
      let z := actualNorthGraphPoint P F γ R T J (fun x => G (x, q)) x
      z 2 = q 0 ∧ z 4 = q 1) :
    let E (x : MPt) := generationEvaluation (fun q =>
      k5GraphU (actualNorthGraphPoint P F γ R T J (fun x => G (x, q)) x))
    E 0 = 0 ∧ HasFDerivAt E (ContinuousLinearMap.id ℂ MPt) 0 := by
  refine fourGraphEvaluationsAtMark (fun x q => k5GraphU
    (actualNorthGraphPoint P F γ R T J (fun y => G (y, q)) x)) ?_
  intro q hq
  have dG : DifferentiableAt ℂ (fun x : MPt => G (x, q)) 0 :=
    (analyticAngle q hq).differentiableAt.comp (g := G) (f := fun x => (x, q)) (0 : MPt)
      ((differentiableAt_id (x := (0 : MPt))).prodMk (differentiableAt_const q))
  obtain ⟨value, derivative, left, anaM, anaJ⟩ := centralM q hq
  exact actualNorthGraphFirstJet branch localBranch P present g F γ ρ R K T data tr q hq M J
    (fun x => G (x, q)) dG (centralAngle q hq) anaM anaJ value derivative left (right q hq) (angles q hq)

private theorem jointActualFourPointEvaluation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : GenerationPresentation) (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point) (R T : ℝ)
    (J : E × P9Pt → P9Pt) (G : E × (MPt × K5Dir) → ℂ × ℂ)
    (Ω : Set E) (B : Set MPt) (V : Set K5Dir) (U : Set (E × P9Pt))
    (retained : ∀ q : K5Dir, ‖q‖ ≤ 1 → q ∈ V)
    (hG : AnalyticOnNhd ℂ G (Ω ×ˢ (B ×ˢ V)))
    (hJ : AnalyticOnNhd ℂ J U)
    (hH : AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart (false, false)))
      (materialSkyDomain Ω R))
    (buffer : ∀ p ∈ Ω ×ˢ B, ∀ q ∈ V,
      let t : MaterialSkyParameter E := (p.1, p.2, G (p.1, p.2, q))
      t ∈ materialSkyDomain Ω R ∧
        (p.1, (materialSkyBranch F Γ T R (P.physicalChart (false, false)) t).1) ∈ U) :
    AnalyticOnNhd ℂ (familyFourPointEvaluation P F Γ R T J G) (Ω ×ˢ B) := by
  intro p hp
  apply generationEvaluation_analyticAt
  intro q hq
  let ins := fun v : E × MPt => (v.1, v.2, q)
  have dIns : AnalyticAt ℂ ins p := analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have dG : AnalyticAt ℂ (G ∘ ins) p :=
    (hG _ ⟨hp.1, hp.2, retained q hq⟩).comp (f := ins) dIns
  let t := fun v : E × MPt => (v.1, v.2, G (ins v))
  have dt : AnalyticAt ℂ t p := analyticAt_fst.prod (analyticAt_snd.prod dG)
  obtain ⟨ma, mb⟩ := buffer p hp q (retained q hq)
  let H := materialSkyBranch F Γ T R (P.physicalChart (false, false))
  have ha : AnalyticAt ℂ (fun v => (H (t v)).1) p :=
    analyticAt_fst.comp (f := H ∘ t) ((hH _ ma).comp (f := t) dt)
  have hz : AnalyticAt ℂ (fun v => familyNorthGraphPoint P F Γ R T J G v q) p :=
    (hJ _ mb).comp (f := fun v => (v.1, (H (t v)).1)) (analyticAt_fst.prod ha)
  have h := analyticAt_pi_iff.mp hz
  exact (h 0).fun_add ((h 2).fun_mul (h 1))

private theorem familyFourPointEvaluationAtMark {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (branch : T_4_2_sky_branch) (localBranch : T_4_2_sky_local)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (F : E × Point → Matrix Index Index ℂ) (Γ : E × (Point × Point × ℂ) → Point)
    (ρ R K T : ℝ) (p : E) (g : MetricField)
    (data : IsHitFlowData g (fun y => F (p, y)) (fun x v t => Γ (p, x, v, t)) ρ R K T)
    (tr : IsHitTransition (fun y => F (p, y)) (fun x v t => Γ (p, x, v, t)) T R P.physicalChart
      (hitTransition (fun y => F (p, y)) (fun x v t => Γ (p, x, v, t)) T R P.physicalChart))
    (M J : E × P9Pt → P9Pt) (G : E × (MPt × K5Dir) → ℂ × ℂ)
    (centralAngle : ∀ q : K5Dir, ‖q‖ ≤ 1 → G (p, 0, q) = (-q 0, -q 1))
    (analyticAngle : ∀ q : K5Dir, ‖q‖ ≤ 1 → AnalyticAt ℂ G (p, 0, q))
    (centralM : ∀ q : K5Dir, ‖q‖ ≤ 1 → let z := northModelCenter q
      M (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun y => M (p, y)) z = fderiv ℂ generationFlatToPhysical z ∧ J (p, M (p, z)) = z ∧
      AnalyticAt ℂ (fun y => M (p, y)) z ∧ AnalyticAt ℂ (fun y => J (p, y)) (M (p, z)))
    (right : ∀ q : K5Dir, ‖q‖ ≤ 1 → ∀ᶠ x in 𝓝 (0 : MPt),
      M (p, familyNorthGraphPoint P F Γ R T J G (p, x) q) =
        (materialSkyBranch F Γ T R (P.physicalChart (false, false)) (p, x, G (p, x, q))).1)
    (angles : ∀ q : K5Dir, ‖q‖ ≤ 1 → ∀ᶠ x in 𝓝 (0 : MPt),
      let z := familyNorthGraphPoint P F Γ R T J G (p, x) q
      z 2 = q 0 ∧ z 4 = q 1) :
    familyFourPointEvaluation P F Γ R T J G (p, 0) = 0 ∧
    HasFDerivAt (fun x => familyFourPointEvaluation P F Γ R T J G (p, x))
      (ContinuousLinearMap.id ℂ MPt) 0 := by
  have slice (q : K5Dir) (hq : ‖q‖ ≤ 1) :
      AnalyticAt ℂ (fun v : MPt × K5Dir => G (p, v)) (0, q) :=
    (analyticAngle q hq).comp (f := fun v : MPt × K5Dir => (p, v)) (analyticAt_const.prod analyticAt_id)
  exact actualNorthFourPointEvaluationAtMark branch localBranch P present g (fun y => F (p, y))
    (fun x v t => Γ (p, x, v, t)) ρ R K T data tr (fun y => M (p, y)) (fun y => J (p, y))
    (fun v => G (p, v)) centralAngle slice centralM right angles

private theorem parameterFixedEvaluationInverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    (E4 : E × MPt → MPt) (Ω C : Set E) (B : Set MPt)
    (hΩ : IsOpen Ω) (hB : IsOpen B) (b₀ : 0 ∈ B)
    (compact : IsCompact C) (retained : C ⊆ Ω)
    (analytic : AnalyticOnNhd ℂ E4 (Ω ×ˢ B))
    (mark : ∀ p ∈ Ω, E4 (p, 0) = 0 ∧
      HasFDerivAt (fun x => E4 (p, x)) (ContinuousLinearMap.id ℂ MPt) 0) :
    ∃ (U V : Set (E × MPt)) (inverse : E × MPt → MPt),
      IsOpen U ∧ IsOpen V ∧ C ×ˢ ({0} : Set MPt) ⊆ U ∧ C ×ˢ ({0} : Set MPt) ⊆ V ∧
      U ⊆ Ω ×ˢ B ∧ AnalyticOnNhd ℂ inverse V ∧
      (∀ p ∈ C, inverse (p, 0) = 0) ∧
      (∀ z ∈ U, inverse (z.1, E4 z) = z.2) ∧
      ∀ z ∈ V, (z.1, inverse z) ∈ U ∧ E4 (z.1, inverse z) = z.2 := by
  let H := fun z : E × MPt => (z.1, E4 z)
  let K := C ×ˢ ({0} : Set MPt)
  have hfix (z : E × MPt) (hz : z ∈ K) : H z = z := by
    have z₀ : z.2 = 0 := mem_singleton_iff.mp hz.2
    have second : (H z).2 = z.2 := by
      change E4 (z.1, z.2) = z.2
      rw [z₀]
      exact (mark z.1 (retained hz.1)).1
    exact Prod.ext (show (H z).1 = z.1 from rfl) second
  have embedded : InjOn H K := by
    intro a ha b hb eq
    rwa [hfix a ha, hfix b hb] at eq
  have hKa : K ⊆ Ω ×ˢ B := by
    intro z hz
    exact ⟨retained hz.1, (mem_singleton_iff.mp hz.2).symm ▸ b₀⟩
  have hA (z : E × MPt) (hz : z ∈ K) : AnalyticAt ℂ H z :=
    analyticAt_fst.prod (analytic z (hKa hz))
  have regular (z : E × MPt) (hz : z ∈ K) : ∃ L : (E × MPt) ≃L[ℂ] (E × MPt),
      HasFDerivAt H (L : (E × MPt) →L[ℂ] (E × MPt)) z := by
    rcases z with ⟨p, x⟩
    have x₀ : x = 0 := mem_singleton_iff.mp hz.2
    subst x
    have hp := retained hz.1
    let D := fderiv ℂ E4 (p, 0)
    have dE : HasFDerivAt E4 D (p, 0) := (analytic _ ⟨hp, b₀⟩).differentiableAt.hasFDerivAt
    have hor := dE.comp p (hasFDerivAt_prodMk_left (𝕜 := ℂ) p (0 : MPt))
    have eqHor : (fun _ : E => (0 : MPt)) =ᶠ[𝓝 p] (fun y : E => E4 (y, 0)) := by
      filter_upwards [hΩ.mem_nhds hp] with y hy
      exact (mark y hy).1.symm
    have dH (v : E) : D (v, 0) = 0 :=
      congrArg (fun L : E →L[ℂ] MPt => L v)
        ((hor.congr_of_eventuallyEq eqHor).unique (hasFDerivAt_const (0 : MPt) p))
    have vert := dE.comp (0 : MPt) (hasFDerivAt_prodMk_right (𝕜 := ℂ) p (0 : MPt))
    have dV (v : MPt) : D (0, v) = v :=
      congrArg (fun L : MPt →L[ℂ] MPt => L v) (vert.unique (mark p hp).2)
    have snd (v : E × MPt) : D v = v.2 := by
      have split : v = (v.1, 0) + (0, v.2) := by apply Prod.ext <;> simp
      calc
        D v = D ((v.1, 0) + (0, v.2)) := congrArg D split
        _ = v.2 := by rw [map_add, dH, dV, zero_add]
    have idD : (ContinuousLinearMap.fst ℂ E MPt).prod D = ContinuousLinearMap.id ℂ (E × MPt) := by
      apply ContinuousLinearMap.ext
      intro v
      exact Prod.ext rfl (snd v)
    refine ⟨ContinuousLinearEquiv.refl ℂ (E × MPt), ?_⟩
    rw [ContinuousLinearEquiv.coe_refl, ← idD]
    exact hasFDerivAt_fst.prodMk dE
  obtain ⟨U₀, V₀, G, hU₀, kU₀, hV₀, kV₀, _, _, left, right, hol⟩ :=
    compactSkyAnalyticInverse H K (compact.prod isCompact_singleton) embedded hA regular
  let U := U₀ ∩ (Ω ×ˢ B)
  let V := interior (V₀ ∩ G ⁻¹' U)
  have openU : IsOpen U := hU₀.inter (hΩ.prod hB)
  have kU : K ⊆ U := subset_inter kU₀ hKa
  have centerG (z : E × MPt) (hz : z ∈ K) : G z = z := by
    have inv := left (kU₀ hz)
    change G (H z) = z at inv
    rwa [hfix z hz] at inv
  have kV : K ⊆ V := by
    intro z hz
    have zV : z ∈ V₀ := kV₀ ⟨z, hz, hfix z hz⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply inter_mem (hV₀.mem_nhds zV)
    apply (hol z zV).continuousAt.preimage_mem_nhds
    exact openU.mem_nhds ((centerG z hz).symm ▸ kU hz)
  have vsub : V ⊆ V₀ ∩ G ⁻¹' U := interior_subset
  refine ⟨U, V, fun z => (G z).2, openU, isOpen_interior, kU, kV, inter_subset_right, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => analyticAt_snd.comp (hol z (vsub hz).1)
  · intro p hp
    exact congrArg Prod.snd (centerG (p, 0) ⟨hp, rfl⟩)
  · intro z hz
    exact congrArg Prod.snd (left hz.1)
  · intro z hz
    have equality : H (G z) = z := right (vsub hz).1
    have eqParam : (H (G z)).1 = z.1 := congrArg (fun p : E × MPt => p.1) equality
    have eqPoint : (H (G z)).2 = z.2 := congrArg (fun p : E × MPt => p.2) equality
    have first : (G z).1 = z.1 := eqParam
    have pair : (z.1, (G z).2) = G z := Prod.ext first.symm rfl
    rw [pair]
    exact ⟨(vsub hz).2, eqPoint⟩

private theorem prepareJointFourSkyCharts {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (Ω C : Set E) (openΩ : IsOpen Ω) (compact : IsCompact C) (retained : C ⊆ Ω)
    (P : GenerationPresentation) (branch : T_4_2_sky_branch)
    (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point) (ρ R K T : ℝ)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (joint : ∀ i, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i)) (materialSkyDomain Ω R))
    (M : K5Chart → E × P9Pt → P9Pt) (O : K5Chart → Set (E × P9Pt))
    (openO : ∀ i, IsOpen (O i)) (coreO : ∀ i, Ω ×ˢ {z | CompactModelSky z} ⊆ O i)
    (analytic : ∀ i, AnalyticOnNhd ℂ (M i) (O i))
    (central : ∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z →
      M i (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun y => M i (p, y)) z = fderiv ℂ generationFlatToPhysical z) :
    Nonempty (JointFourSkyCharts Ω C P F Γ R T M O) := by
  let moser (i : K5Chart) := Classical.choice
    (prepareJointMarkedMoserChart Ω C openΩ compact retained (M i) (O i)
      (openO i) (coreO i) (analytic i) (central i))
  let chart (i : K5Chart) := Classical.choice
    (prepareJointPhysicalDirectionChart openΩ compact (moser i)
      (fun p hp z hz => (central i p hp z hz).1) branch g F Γ ρ R K T (P.physicalChart i) data (joint i))
  exact ⟨
    { moser := moser
      chart := chart
      base := ⋂ i, (chart i).base
      points := ⋂ i, (chart i).points
      angles := ⋂ i, (chart i).directions
      openBase := isOpen_iInter_of_finite (fun i => (chart i).openBase)
      openPoints := isOpen_iInter_of_finite (fun i => (chart i).openPoints)
      openAngles := isOpen_iInter_of_finite (fun i => (chart i).openDirections)
      containsParams := fun _ h => mem_iInter.mpr fun i => (chart i).containsParams h
      containsMark := mem_iInter.mpr fun i => (chart i).containsMark
      containsDirections := fun _ h => mem_iInter.mpr fun i => (chart i).containsDirections h
      baseWithin := fun i _ h => mem_iInter.mp h i
      pointsWithin := fun i _ h => mem_iInter.mp h i
      anglesWithin := fun i _ h => mem_iInter.mp h i }⟩

private theorem anglePairInCore {q : K5Dir} (hq : ‖q‖ ≤ 1) : (q 0, q 1) ∈ materialSkyAngleCore :=
  mem_closedBall_zero_iff.mpr (by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(norm_le_pi_norm q 0).trans hq, (norm_le_pi_norm q 1).trans hq⟩)

private theorem evaluationFromJointFourSkyCharts {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω C : Set E} (compact : IsCompact C)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (branch : T_4_2_sky_branch) (localBranch : T_4_2_sky_local)
    (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point) (ρ R K T : ℝ)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (transition : ∀ p ∈ Ω, IsHitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R
      P.physicalChart (hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R P.physicalChart))
    (joint : AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart (false, false)))
      (materialSkyDomain Ω R))
    (M : K5Chart → E × P9Pt → P9Pt) (O : K5Chart → Set (E × P9Pt))
    (analytic : AnalyticOnNhd ℂ (M (false, false)) (O (false, false)))
    (central : ∀ p ∈ Ω, ∀ z, CompactModelSky z →
      M (false, false) (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun y => M (false, false) (p, y)) z = fderiv ℂ generationFlatToPhysical z)
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) : HasJointFourSkyEvaluation charts := by
  let i : K5Chart := (false, false)
  let moser := charts.moser i
  let d := charts.chart i
  let J := moser.pull
  let rebracket := fun w : E × (MPt × K5Dir) => (w.1, w.2.1, (w.2.2 0, w.2.2 1))
  let G := d.oldDirection ∘ rebracket
  let E4 := familyFourPointEvaluation P F Γ R T J G
  let Q := {q : K5Dir | (q 0, q 1) ∈ charts.angles}
  have retainedQ (q : K5Dir) (hq : ‖q‖ ≤ 1) : q ∈ Q := charts.containsDirections (anglePairInCore hq)
  have aG : AnalyticOnNhd ℂ G (charts.base ×ˢ (charts.points ×ˢ Q)) := by
    intro w hw
    have hsource : rebracket w ∈ d.base ×ˢ (d.points ×ˢ d.directions) :=
      ⟨charts.baseWithin i hw.1, charts.pointsWithin i hw.2.1, charts.anglesWithin i hw.2.2⟩
    have x : AnalyticAt ℂ (fun w : E × (MPt × K5Dir) => w.2.1) w :=
      analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
    have q : AnalyticAt ℂ (fun w : E × (MPt × K5Dir) => w.2.2) w :=
      analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
    have pp (j : Fin 2) : AnalyticAt ℂ (fun w : E × (MPt × K5Dir) => w.2.2 j) w :=
      analyticAt_pi_iff.mp q j
    exact (d.analytic _ hsource).comp (f := rebracket) (analyticAt_fst.prod (x.prod ((pp 0).prod (pp 1))))
  have read (p : E) (hp : p ∈ charts.base) (x : MPt) (hx : x ∈ charts.points) (q : K5Dir) (hq : q ∈ Q) :=
    d.readsHit p (charts.baseWithin i hp) x (charts.pointsWithin i hx) (q 0, q 1) (charts.anglesWithin i hq)
  have aE : AnalyticOnNhd ℂ E4 (charts.base ×ˢ charts.points) := by
    have restrict {z : MaterialSkyParameter E} (hz : z ∈ materialSkyDomain charts.base R) :
        z ∈ materialSkyDomain Ω R :=
      ⟨moser.baseWithin (d.baseWithin (charts.baseWithin i hz.1)), hz.2⟩
    apply jointActualFourPointEvaluation P F Γ R T J G charts.base charts.points Q moser.target
      retainedQ aG moser.analytic (joint.mono (fun _ hz => restrict hz))
    intro z hz q hq
    have h := read z.1 hz.1 z.2 hz.2 q hq
    exact ⟨⟨hz.1, h.1.2⟩, h.2.1⟩
  have mark (p : E) (hp : p ∈ charts.base) : E4 (p, 0) = 0 ∧
      HasFDerivAt (fun x => E4 (p, x)) (ContinuousLinearMap.id ℂ MPt) 0 := by
    have pm := d.baseWithin (charts.baseWithin i hp)
    have po := moser.baseWithin pm
    refine familyFourPointEvaluationAtMark branch localBranch P present F Γ ρ R K T p (g p)
      (data p po) (transition p po) (M i) J G ?_ ?_ ?_ ?_ ?_
    · intro q hq
      exact d.mark p (charts.baseWithin i hp) (q 0, q 1) (anglePairInCore hq)
    · intro q hq
      exact aG (p, 0, q) ⟨hp, charts.containsMark, retainedQ q hq⟩
    · intro q hq
      let z := northModelCenter q
      have hz : CompactModelSky z :=
        ⟨⟨rfl, rfl, rfl⟩, (norm_le_pi_norm q 0).trans hq, (norm_le_pi_norm q 1).trans hq⟩
      have ms := moser.markedSource p pm z hz
      have mt := moser.markedTarget p pm z hz
      have hs := central p po z hz
      exact ⟨hs.1, hs.2, moser.left _ ms,
        (analytic _ (moser.sourceWithin ms)).comp (f := fun y => (p, y)) (analyticAt_const.prod analyticAt_id),
        (moser.analytic _ mt).comp (f := fun y => (p, y)) (analyticAt_const.prod analyticAt_id)⟩
    · intro q hq
      filter_upwards [charts.openPoints.mem_nhds charts.containsMark] with x hx
      exact (read p hp x hx q (retainedQ q hq)).2.2.2.1
    · intro q hq
      filter_upwards [charts.openPoints.mem_nhds charts.containsMark] with x hx
      have e := (read p hp x hx q (retainedQ q hq)).2.2.2.2
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  exact ⟨aE, mark, parameterFixedEvaluationInverse E4 charts.base C charts.points
    charts.openBase charts.openPoints charts.containsMark compact charts.containsParams aE mark⟩

/-! ### Part 5: Selection helpers & tube lemmas (`LaunchUniformMoserTube`..`AN30ChartsSelection`) -/

private theorem charts_angleCoordinates_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) :
    IsOpen charts.angleCoordinates :=
  charts.openAngles.preimage ((continuous_apply 0).prodMk (continuous_apply 1))

private theorem charts_angleCoordinates_contains {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) {q : K5Dir} (hq : ‖q‖ ≤ 1) :
    q ∈ charts.angleCoordinates := by
  apply charts.containsDirections
  apply mem_closedBall_zero_iff.mpr
  rw [Prod.norm_def, max_le_iff]
  exact ⟨(norm_le_pi_norm q 0).trans hq, (norm_le_pi_norm q 1).trans hq⟩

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

private theorem launchShrinkCoordinate {ε : ℝ} (hε : 0 < ε) (w : ℂ) (hw : ‖w‖ < 1 + ε / 2) :
    ‖w * (((1 + ε / 2)⁻¹ : ℝ) : ℂ)‖ ≤ 1 ∧ ‖w - w * (((1 + ε / 2)⁻¹ : ℝ) : ℂ)‖ < ε := by
  have hR : 0 < 1 + ε / 2 := by linarith
  have hinv : 0 ≤ (1 + ε / 2)⁻¹ := inv_nonneg.mpr hR.le
  have hle : (1 + ε / 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  constructor
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv, ← div_eq_mul_inv]
    exact (div_le_one hR).mpr hw.le
  · have hsub : w - w * (((1 + ε / 2)⁻¹ : ℝ) : ℂ) = w * (((1 - (1 + ε / 2)⁻¹ : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hkey : (1 + ε / 2) * (1 - (1 + ε / 2)⁻¹) = ε / 2 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ hR.ne']
      ring
    calc ‖w‖ * (1 - (1 + ε / 2)⁻¹) ≤ (1 + ε / 2) * (1 - (1 + ε / 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hw.le (by linarith)
      _ = ε / 2 := hkey
      _ < ε := by linarith

private theorem k5Tube_subset_thickening_compactModelSky {ε : ℝ} (hε : 0 < ε) :
    k5Tube (ε / 2) (1 + ε / 2) ⊆ thickening ε {z : P9Pt | CompactModelSky z} := by
  rintro z ⟨h0, h1, h3, h2, h4⟩
  obtain ⟨c2, d2⟩ := launchShrinkCoordinate hε (z 2) h2
  obtain ⟨c4, d4⟩ := launchShrinkCoordinate hε (z 4) h4
  let c : ℂ := (((1 + ε / 2)⁻¹ : ℝ) : ℂ)
  let z' : P9Pt := ![0, 0, z 2 * c, 0, z 4 * c]
  rw [mem_thickening_iff]
  refine ⟨z', ⟨⟨rfl, rfl, rfl⟩, c2, c4⟩, ?_⟩
  rw [dist_eq_norm, pi_norm_lt_iff hε]
  intro j
  fin_cases j
  · change ‖z 0 - 0‖ < ε
    rw [sub_zero]
    linarith
  · change ‖z 1 - 0‖ < ε
    rw [sub_zero]
    linarith
  · exact d2
  · change ‖z 3 - 0‖ < ε
    rw [sub_zero]
    linarith
  · exact d4

private theorem uniformJointMoserTube {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : ∀ i, JointMarkedMoserChart Ω C (M i) (O i)) (compact : IsCompact C)
    (cont : ∀ i, ContinuousOn (M i) (charts i).source) :
    ∃ (B : Set E) (δ R : ℝ), IsOpen B ∧ C ⊆ B ∧ 0 < δ ∧ 1 < R ∧
      ∀ i, ∀ p ∈ B, ∀ z ∈ k5Tube δ R,
        (p, z) ∈ (charts i).source ∧ (p, M i (p, z)) ∈ (charts i).target := by
  let G : K5Chart → Set (E × P9Pt) := fun i =>
    (charts i).source ∩ (fun w : E × P9Pt => (w.1, M i w)) ⁻¹' (charts i).target
  have openG : ∀ i, IsOpen (G i) := fun i =>
    (continuous_fst.continuousOn.prodMk (cont i)).isOpen_inter_preimage
      (charts i).openSource (charts i).openTarget
  have openAll : IsOpen (⋂ i, G i) := isOpen_iInter_of_finite openG
  have contains : C ×ˢ {z : P9Pt | CompactModelSky z} ⊆ ⋂ i, G i := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    refine mem_iInter.mpr fun i => ⟨?_, ?_⟩
    · exact (charts i).markedSource p ((charts i).containsParams hp) z hz
    · exact (charts i).markedTarget p ((charts i).containsParams hp) z hz
  obtain ⟨B, W, oB, oW, CB, KW, BW⟩ :=
    generalized_tube_lemma compact compactModelSky_isCompact_local openAll contains
  obtain ⟨ε, hε, hthick⟩ := compactModelSky_isCompact_local.exists_thickening_subset_open oW KW
  refine ⟨B, ε / 2, 1 + ε / 2, oB, CB, by linarith, by linarith, ?_⟩
  intro i p hp z hz
  have hzW : z ∈ W := hthick (k5Tube_subset_thickening_compactModelSky hε hz)
  have hG : (p, z) ∈ G i := mem_iInter.mp (BW ⟨hp, hzW⟩) i
  exact ⟨hG.1, hG.2⟩

private theorem launchRawNormalizedHit_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (branch : T_4_2_sky_branch)
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (g : E → MetricField)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (first : ∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z → M i (p, z) = generationFlatToPhysical z)
    (i : K5Chart) {p : E} (hp : p ∈ charts.base) {q : K5Dir} (hq : ‖q‖ ≤ 1) :
    charts.rawNormalizedHit i (p, 0, q) = ![0, 0, q 0, 0, q 1] := by
  have hc : p ∈ (charts.chart i).base := charts.baseWithin i hp
  have hm : p ∈ (charts.moser i).base := (charts.chart i).baseWithin hc
  have hΩ : p ∈ Ω := (charts.moser i).baseWithin hm
  have h0 : ‖q 0‖ ≤ 1 := (norm_le_pi_norm q 0).trans hq
  have h1 : ‖q 1‖ ≤ 1 := (norm_le_pi_norm q 1).trans hq
  have core : (q 0, q 1) ∈ materialSkyAngleCore := mem_closedBall_zero_iff.mpr
    (by rw [Prod.norm_def, max_le_iff]; exact ⟨h0, h1⟩)
  have angle : charts.rawAngle i (p, 0, q) = -(q 0, q 1) :=
    (charts.chart i).mark p hc (q 0, q 1) core
  have n1 : ‖(-(q 0, q 1)).1‖ < 5 / 4 := by
    rw [Prod.fst_neg, norm_neg]
    linarith
  have n2 : ‖(-(q 0, q 1)).2‖ < 5 / 4 := by
    rw [Prod.snd_neg, norm_neg]
    linarith
  have hit : charts.rawPhysicalHit i (p, 0, q) = ![0, 0, 0, -q 0, -q 1] := by
    have v := congrArg Prod.fst (centralSkyBranchValue branch (g p) (fun y => F (p, y))
      (fun x k t => Γ (p, x, k, t)) ρ R K T (data p hΩ) (P.physicalChart i) (-(q 0, q 1)) n1 n2)
    unfold JointFourSkyCharts.rawPhysicalHit
    rw [angle]
    exact v.trans (by simp)
  have z0 : CompactModelSky (![0, 0, q 0, 0, q 1] : P9Pt) := ⟨⟨rfl, rfl, rfl⟩, h0, h1⟩
  have flat : generationFlatToPhysical (![0, 0, q 0, 0, q 1] : P9Pt) = ![0, 0, 0, -q 0, -q 1] := by
    funext j
    fin_cases j <;> simp [generationFlatToPhysical]
  have hM : M i (p, ![0, 0, q 0, 0, q 1]) = charts.rawPhysicalHit i (p, 0, q) := by
    rw [first i p hΩ _ z0, flat, hit]
  unfold JointFourSkyCharts.rawNormalizedHit
  rw [← hM]
  exact (charts.moser i).left (p, ![0, 0, q 0, 0, q 1]) ((charts.moser i).markedSource p hm _ z0)

private theorem launchPulledBranch_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (branch : T_4_2_sky_branch)
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (g : E → MetricField)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (first : ∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z → M i (p, z) = generationFlatToPhysical z)
    (i : K5Chart) {p : E} (hm : p ∈ (charts.moser i).base)
    {u : ℂ × ℂ} (h1 : ‖u.1‖ ≤ 1) (h2 : ‖u.2‖ ≤ 1) :
    (p, (0 : Point), u) ∈ materialSkyDomain Ω R ∧
    (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, 0, u)).1) ∈ (charts.moser i).target ∧
    (charts.moser i).pull (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, 0, u)).1) =
      ![0, 0, -u.1, 0, -u.2] := by
  have hΩ : p ∈ Ω := (charts.moser i).baseWithin hm
  have hR := (data p hΩ).1
  have zero : ‖(0 : Point)‖ < R / 5 := by simp; linarith
  have n1 : ‖u.1‖ < 5 / 4 := by linarith
  have n2 : ‖u.2‖ < 5 / 4 := by linarith
  have z1 : CompactModelSky (![0, 0, -u.1, 0, -u.2] : P9Pt) :=
    ⟨⟨rfl, rfl, rfl⟩, (norm_neg u.1).trans_le h1, (norm_neg u.2).trans_le h2⟩
  have flat : generationFlatToPhysical (![0, 0, -u.1, 0, -u.2] : P9Pt) = ![0, 0, 0, u.1, u.2] := by
    funext j
    fin_cases j <;> simp [generationFlatToPhysical]
  have hit : (materialSkyBranch F Γ T R (P.physicalChart i) (p, 0, u)).1 =
      M i (p, ![0, 0, -u.1, 0, -u.2]) := by
    rw [first i p hΩ _ z1, flat]
    exact congrArg Prod.fst (centralSkyBranchValue branch (g p) (fun y => F (p, y))
      (fun x k t => Γ (p, x, k, t)) ρ R K T (data p hΩ) (P.physicalChart i) u n1 n2)
  rw [hit]
  exact ⟨⟨hΩ, zero, n1, n2⟩, (charts.moser i).markedTarget p hm _ z1,
    (charts.moser i).left (p, _) ((charts.moser i).markedSource p hm _ z1)⟩

private theorem launchUniformGraphChartTubes {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (branch : T_4_2_sky_branch)
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (compact : IsCompact C) (g : E → MetricField)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (first : ∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z → M i (p, z) = generationFlatToPhysical z)
    (joint : ∀ i, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R))
    {δ R₀ : ℝ} (hδ : 0 < δ) (hR₀ : 1 < R₀) :
    ∃ (B : Set E) (X : Set MPt) (Rd : ℝ), IsOpen B ∧ C ⊆ B ∧ IsOpen X ∧ (0 : MPt) ∈ X ∧
      1 < Rd ∧ Rd ≤ R₀ ∧ ∀ p ∈ B, ∀ x ∈ X,
        (∀ i (q : K5Dir), ‖q‖ < Rd → (p, x, q) ∈ charts.rawGraphDomain ∧
          charts.rawNormalizedHit i (p, x, q) ∈ k5Tube δ Rd) ∧
        ∀ i (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
          (charts.moser i).pull (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, x, u)).1) ∈
            k5Tube δ Rd := by
  have openSmall : IsOpen {z : P9Pt | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 3‖ < δ} :=
    (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
        (isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const))
  have openDom : IsOpen charts.rawGraphDomain :=
    charts.openBase.prod (charts.openPoints.prod (charts_angleCoordinates_open charts))
  have openG : ∀ i, IsOpen (charts.rawGraphDomain ∩ charts.rawNormalizedHit i ⁻¹'
      {z : P9Pt | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 3‖ < δ}) := fun i =>
    (charts_rawNormalizedHit_analytic charts i (joint i)).continuousOn.isOpen_inter_preimage
      openDom openSmall
  have coreG : C ×ˢ (({0} : Set MPt) ×ˢ closedBall (0 : K5Dir) 1) ⊆
      ⋂ i, (charts.rawGraphDomain ∩ charts.rawNormalizedHit i ⁻¹'
        {z : P9Pt | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 3‖ < δ}) := by
    rintro ⟨p, x, q⟩ ⟨hp, hx, hq⟩
    obtain rfl : x = 0 := mem_singleton_iff.mp hx
    have hq' : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hq
    have hb : p ∈ charts.base := charts.containsParams hp
    refine mem_iInter.mpr fun i =>
      ⟨⟨hb, charts.containsMark, charts_angleCoordinates_contains charts hq'⟩, ?_⟩
    show ‖charts.rawNormalizedHit i (p, 0, q) 0‖ < δ ∧ ‖charts.rawNormalizedHit i (p, 0, q) 1‖ < δ ∧
      ‖charts.rawNormalizedHit i (p, 0, q) 3‖ < δ
    rw [launchRawNormalizedHit_center branch charts g data first i hb hq']
    refine ⟨?_, ?_, ?_⟩ <;> simpa using hδ
  obtain ⟨B₁, W₁, oB₁, oW₁, CB₁, KW₁, BW₁⟩ := generalized_tube_lemma compact
    ((isCompact_singleton (x := (0 : MPt))).prod (isCompact_closedBall (0 : K5Dir) 1))
    (isOpen_iInter_of_finite openG) coreG
  obtain ⟨X₁, Q₁, oX₁, oQ₁, X₁0, Q₁K, XQW₁⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : MPt))) (isCompact_closedBall (0 : K5Dir) 1) oW₁ KW₁
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_closedBall (0 : K5Dir) 1).exists_thickening_subset_open oQ₁ Q₁K
  obtain ⟨Rd, hRd, hRdR₀, hRdε⟩ : ∃ Rd : ℝ, 1 < Rd ∧ Rd ≤ R₀ ∧ Rd < ε + 1 :=
    ⟨min (1 + ε / 2) R₀, lt_min (by linarith) hR₀, min_le_right _ _,
      (min_le_left _ _).trans_lt (by linarith)⟩
  have dirIn : ∀ q : K5Dir, ‖q‖ < Rd → q ∈ Q₁ := fun q hq => hthick (by
    rw [thickening_closedBall hε zero_le_one]
    exact mem_ball_zero_iff.mpr (hq.trans hRdε))
  have openH : ∀ i, IsOpen ((materialSkyDomain (charts.moser i).base R ∩
      (fun w : MaterialSkyParameter E =>
        (w.1, (materialSkyBranch F Γ T R (P.physicalChart i) w).1)) ⁻¹' (charts.moser i).target) ∩
      (fun w : MaterialSkyParameter E => (charts.moser i).pull
        (w.1, (materialSkyBranch F Γ T R (P.physicalChart i) w).1)) ⁻¹' k5Tube δ Rd) := by
    intro i
    have sub : materialSkyDomain (charts.moser i).base R ⊆ materialSkyDomain Ω R :=
      fun w hw => ⟨(charts.moser i).baseWithin hw.1, hw.2⟩
    have cHit : ContinuousOn (fun w : MaterialSkyParameter E =>
        (w.1, (materialSkyBranch F Γ T R (P.physicalChart i) w).1))
        (materialSkyDomain (charts.moser i).base R) :=
      continuous_fst.continuousOn.prodMk
        (continuous_fst.comp_continuousOn ((joint i).continuousOn.mono sub))
    have oA := cHit.isOpen_inter_preimage
      (isOpen_materialSkyDomain_local (charts.moser i).openBase R) (charts.moser i).openTarget
    have cPull := (charts.moser i).analytic.continuousOn.comp (cHit.mono inter_subset_left)
      (fun w hw => hw.2)
    exact cPull.isOpen_inter_preimage oA (launchTubeOpen δ Rd)
  have coreH : C ×ˢ (({0} : Set Point) ×ˢ closedBall (0 : ℂ × ℂ) 1) ⊆
      ⋂ i, ((materialSkyDomain (charts.moser i).base R ∩
        (fun w : MaterialSkyParameter E =>
          (w.1, (materialSkyBranch F Γ T R (P.physicalChart i) w).1)) ⁻¹' (charts.moser i).target) ∩
        (fun w : MaterialSkyParameter E => (charts.moser i).pull
          (w.1, (materialSkyBranch F Γ T R (P.physicalChart i) w).1)) ⁻¹' k5Tube δ Rd) := by
    rintro ⟨p, x, u⟩ ⟨hp, hx, hu⟩
    obtain rfl : x = 0 := mem_singleton_iff.mp hx
    have hu' := mem_closedBall_zero_iff.mp hu
    rw [Prod.norm_def, max_le_iff] at hu'
    refine mem_iInter.mpr fun i => ?_
    have hm : p ∈ (charts.moser i).base := (charts.moser i).containsParams hp
    obtain ⟨dom, tgt, val⟩ := launchPulledBranch_center branch charts g data first i hm hu'.1 hu'.2
    refine ⟨⟨⟨hm, dom.2⟩, tgt⟩, ?_⟩
    show (charts.moser i).pull (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, 0, u)).1) ∈
      k5Tube δ Rd
    rw [val]
    exact ⟨by simpa using hδ, by simpa using hδ, by simpa using hδ,
      by simpa using hu'.1.trans_lt hRd, by simpa using hu'.2.trans_lt hRd⟩
  obtain ⟨B₂, W₂, oB₂, oW₂, CB₂, KW₂, BW₂⟩ := generalized_tube_lemma compact
    ((isCompact_singleton (x := (0 : Point))).prod (isCompact_closedBall (0 : ℂ × ℂ) 1))
    (isOpen_iInter_of_finite openH) coreH
  obtain ⟨X₂, U₂, oX₂, _, X₂0, U₂K, XUW₂⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Point))) (isCompact_closedBall (0 : ℂ × ℂ) 1) oW₂ KW₂
  refine ⟨B₁ ∩ B₂, X₁ ∩ X₂, Rd, oB₁.inter oB₂, subset_inter CB₁ CB₂, oX₁.inter oX₂,
    ⟨X₁0 (mem_singleton 0), X₂0 (mem_singleton 0)⟩, hRd, hRdR₀, ?_⟩
  intro p hp x hx
  constructor
  · intro i q hq
    have hW : (x, q) ∈ W₁ := XQW₁ (mk_mem_prod hx.1 (dirIn q hq))
    have hG := mem_iInter.mp (BW₁ (mk_mem_prod hp.1 hW)) i
    have read := charts_rawReads charts i (p, x, q) hG.1
    have e2 : charts.rawNormalizedHit i (p, x, q) 2 = q 0 := congrArg Prod.fst read.2.2.2.2
    have e4 : charts.rawNormalizedHit i (p, x, q) 4 = q 1 := congrArg Prod.snd read.2.2.2.2
    refine ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2, ?_, ?_⟩
    · rw [e2]
      exact (norm_le_pi_norm q 0).trans_lt hq
    · rw [e4]
      exact (norm_le_pi_norm q 1).trans_lt hq
  · intro i u h1 h2
    have hu : u ∈ closedBall (0 : ℂ × ℂ) 1 := mem_closedBall_zero_iff.mpr
      (by rw [Prod.norm_def, max_le_iff]; exact ⟨h1, h2⟩)
    have hW : ((x : Point), u) ∈ W₂ := XUW₂ (mk_mem_prod hx.2 (U₂K hu))
    exact (mem_iInter.mp (BW₂ (mk_mem_prod hp.2 hW)) i).2

private theorem launchThickening_coord {S : Set P9Pt} {m : ℝ} {z : P9Pt} (hz : z ∈ thickening m S) :
    ∃ w ∈ S, ∀ k, ‖z k‖ < ‖w k‖ + m := by
  obtain ⟨w, hw, d⟩ := mem_thickening_iff.mp hz
  refine ⟨w, hw, fun k => ?_⟩
  rw [dist_eq_norm] at d
  have e : ‖z k‖ = ‖w k + (z - w) k‖ := by simp
  have t := norm_add_le (w k) ((z - w) k)
  have c := norm_le_pi_norm (z - w) k
  linarith

private theorem launchThickening_k5Tube {δ R m : ℝ} :
    thickening m (k5Tube δ R) ⊆ k5Tube (δ + m) (R + m) := by
  intro z hz
  obtain ⟨w, ⟨h0, h1, h3, h2, h4⟩, hc⟩ := launchThickening_coord hz
  exact ⟨by linarith [hc 0], by linarith [hc 1], by linarith [hc 3], by linarith [hc 2],
    by linarith [hc 4]⟩

private theorem launchThickening_physicalTube {δ R m : ℝ} :
    thickening m (launchPhysicalTube δ R) ⊆ launchPhysicalTube (δ + m) (R + m) := by
  intro z hz
  obtain ⟨w, ⟨h0, h1, h2, h3, h4⟩, hc⟩ := launchThickening_coord hz
  exact ⟨by linarith [hc 0], by linarith [hc 1], by linarith [hc 2], by linarith [hc 3],
    by linarith [hc 4]⟩

private def launchPhysicalCenter : Set P9Pt :=
  {w | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1}

private theorem launchPhysicalCenter_isCompact : IsCompact launchPhysicalCenter := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_eq (continuous_apply (0 : Fin 5)) continuous_const).inter
      ((isClosed_eq (continuous_apply (1 : Fin 5)) continuous_const).inter
        ((isClosed_eq (continuous_apply (2 : Fin 5)) continuous_const).inter
          ((isClosed_le (continuous_apply (3 : Fin 5)).norm continuous_const).inter
            (isClosed_le (continuous_apply (4 : Fin 5)).norm continuous_const))))
  · refine (isBounded_closedBall (x := (0 : P9Pt)) (r := 1)).subset ?_
    rintro w ⟨h0, h1, h2, h3, h4⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    fin_cases k
    · show ‖w 0‖ ≤ 1
      rw [h0, norm_zero]
      exact zero_le_one
    · show ‖w 1‖ ≤ 1
      rw [h1, norm_zero]
      exact zero_le_one
    · show ‖w 2‖ ≤ 1
      rw [h2, norm_zero]
      exact zero_le_one
    · exact h3
    · exact h4

private theorem launchPhysicalShrink {ε : ℝ} (hε : 0 < ε) (w : ℂ) (hw : ‖w‖ < 1 + ε / 2) :
    ‖w * (((1 + ε / 2)⁻¹ : ℝ) : ℂ)‖ ≤ 1 ∧ ‖w - w * (((1 + ε / 2)⁻¹ : ℝ) : ℂ)‖ < ε := by
  have hR : 0 < 1 + ε / 2 := by linarith
  have hinv : 0 ≤ (1 + ε / 2)⁻¹ := inv_nonneg.mpr hR.le
  constructor
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv, ← div_eq_mul_inv]
    exact (div_le_one hR).mpr hw.le
  · have hsub : w - w * (((1 + ε / 2)⁻¹ : ℝ) : ℂ) = w * (((1 - (1 + ε / 2)⁻¹ : ℝ)) : ℂ) := by
      push_cast
      ring
    have hle : (1 + ε / 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hkey : (1 + ε / 2) * (1 - (1 + ε / 2)⁻¹) = ε / 2 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ hR.ne']
      ring
    calc ‖w‖ * (1 - (1 + ε / 2)⁻¹) ≤ (1 + ε / 2) * (1 - (1 + ε / 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hw.le (by linarith)
      _ = ε / 2 := hkey
      _ < ε := by linarith

private theorem launchPhysicalTube_subset_thickening {ε : ℝ} (hε : 0 < ε) :
    launchPhysicalTube (ε / 2) (1 + ε / 2) ⊆ thickening ε launchPhysicalCenter := by
  rintro z ⟨h0, h1, h2, h3, h4⟩
  obtain ⟨c3, d3⟩ := launchPhysicalShrink hε (z 3) h3
  obtain ⟨c4, d4⟩ := launchPhysicalShrink hε (z 4) h4
  let c : ℂ := (((1 + ε / 2)⁻¹ : ℝ) : ℂ)
  let z' : P9Pt := ![0, 0, 0, z 3 * c, z 4 * c]
  rw [mem_thickening_iff]
  refine ⟨z', ⟨rfl, rfl, rfl, c3, c4⟩, ?_⟩
  rw [dist_eq_norm, pi_norm_lt_iff hε]
  intro j
  fin_cases j
  · change ‖z 0 - 0‖ < ε
    rw [sub_zero]
    linarith
  · change ‖z 1 - 0‖ < ε
    rw [sub_zero]
    linarith
  · change ‖z 2 - 0‖ < ε
    rw [sub_zero]
    linarith
  · exact d3
  · exact d4

private theorem launchSelInvLower {x : ℝ} (hx : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (x - 1)]

private theorem launchSelFlatPhysical {δ₁ R₁ : ℝ} (hδ₁ : 0 < δ₁) (hR₁ : 1 < R₁) {z : P9Pt}
    (hz : CompactModelSky z) : generationFlatToPhysical z ∈ launchPhysicalTube δ₁ R₁ := by
  obtain ⟨⟨z0, z1, z3⟩, z2, z4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [generationFlatToPhysical, z3] using hδ₁
  · simpa [generationFlatToPhysical, z1] using hδ₁
  · simpa [generationFlatToPhysical, z0, z3] using hδ₁
  · simpa [generationFlatToPhysical] using z2.trans_lt hR₁
  · simpa [generationFlatToPhysical] using z4.trans_lt hR₁

private theorem launchParameterSelectionAN9 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (branch : T_4_2_sky_branch)
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (compact : IsCompact C) (g : E → MetricField)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (first : ∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z → M i (p, z) = generationFlatToPhysical z)
    (joint : ∀ i, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R))
    (cont : ∀ i, ContinuousOn (M i) (charts.moser i).source)
    {Ω' : Set E} {nR dR ρc ρg : ℝ} (openΩ' : IsOpen Ω') (CΩ' : C ⊆ Ω')
    (hO : ∀ i, O i = Ω' ×ˢ k5Tube nR dR) (hn : 0 < nR) (hd : 1 < dR) (hρc : 0 < ρc)
    (hρc1 : ρc ≤ 1) (hρg : 0 < ρg) {δcap : ℝ} (hcap : 0 < δcap) {δ₁cap : ℝ}
    (hcap₁ : 0 < δ₁cap) :
    ∃ (A : Set E) (X : Set MPt) (δ Rd δ₁ R₁ η m : ℝ),
      δ ≤ δcap ∧ δ₁ ≤ δ₁cap ∧ R₁ ≤ 1 + δ₁cap ∧ η = 1 - ρc / 2 ∧ Rd ≤ 1 + ρc / 4 ∧
      IsOpen A ∧ C ⊆ A ∧ IsOpen X ∧ (0 : MPt) ∈ X ∧
      0 < δ ∧ 1 < Rd ∧ Rd ≤ 2 ∧ 0 < δ₁ ∧ 1 < R₁ ∧ 0 < m ∧
      η < 1 ∧ 1 - η + m < ρc ∧ δ + m < ρc ∧ Rd - 1 + m < ρc ∧ η + ρc / 4 ≤ 1 / Rd ∧
      0 < η ∧ m < ρg ∧
      (∀ i, ∀ p ∈ A, ∀ z ∈ k5Tube δ Rd,
        (p, z) ∈ (charts.moser i).source ∧ (p, M i (p, z)) ∈ (charts.moser i).target) ∧
      (∀ p ∈ A, ∀ x ∈ X,
        (∀ i (q : K5Dir), ‖q‖ < Rd → (p, x, q) ∈ charts.rawGraphDomain ∧
          charts.rawNormalizedHit i (p, x, q) ∈ k5Tube δ Rd) ∧
        ∀ i (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
          (charts.moser i).pull (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, x, u)).1) ∈
            k5Tube δ Rd) ∧
      (∀ i, ∀ p ∈ A, ∀ z ∈ thickening m (k5Tube δ Rd), (p, z) ∈ O i) ∧
      (∀ i, ∀ p ∈ A, ∀ w ∈ thickening m (launchPhysicalTube δ₁ R₁),
        (p, w) ∈ (charts.moser i).target) ∧
      (∀ i, ∀ p ∈ A, ∀ z ∈ thickening m (k5Tube δ Rd),
        M i (p, z) ∈ launchPhysicalTube δ₁ R₁) ∧
      (∀ p ∈ A, ∀ x ∈ charts.points, ∀ q : K5Dir, ‖q‖ < Rd + m →
        (p, x, q) ∈ charts.rawGraphDomain) := by
  obtain ⟨Ba, δa, Ra, oBa, CBa, hδa, hRa, tubeA⟩ :=
    uniformJointMoserTube charts.moser compact cont
  have openTgt : IsOpen (⋂ i, (charts.moser i).target) :=
    isOpen_iInter_of_finite fun i => (charts.moser i).openTarget
  have coreTgt : C ×ˢ launchPhysicalCenter ⊆ ⋂ i, (charts.moser i).target := by
    rintro ⟨p, w⟩ ⟨hp, h0, h1, h2, h3, h4⟩
    refine mem_iInter.mpr fun i => ?_
    have hm : p ∈ (charts.moser i).base := (charts.moser i).containsParams hp
    have z1 : CompactModelSky (![0, 0, -w 3, 0, -w 4] : P9Pt) :=
      ⟨⟨rfl, rfl, rfl⟩, (norm_neg _).trans_le h3, (norm_neg _).trans_le h4⟩
    have hw : w = ![0, 0, 0, w 3, w 4] := by
      funext k
      fin_cases k
      exacts [h0, h1, h2, rfl, rfl]
    have flat : generationFlatToPhysical (![0, 0, -w 3, 0, -w 4] : P9Pt) = w := by
      conv_rhs => rw [hw]
      funext k
      fin_cases k <;> simp [generationFlatToPhysical]
    have t := (charts.moser i).markedTarget p hm _ z1
    rw [first i p ((charts.moser i).baseWithin hm) _ z1, flat] at t
    exact t
  obtain ⟨At, Wt, oAt, oWt, CAt, KWt, AWt⟩ :=
    generalized_tube_lemma compact launchPhysicalCenter_isCompact openTgt coreTgt
  obtain ⟨ε₀, hε₀, hthick₀⟩ :=
    launchPhysicalCenter_isCompact.exists_thickening_subset_open oWt KWt
  obtain ⟨ε, hε, hεcap, hthick⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 4 * δ₁cap ∧
      thickening ε launchPhysicalCenter ⊆ Wt :=
    ⟨min ε₀ (4 * δ₁cap), lt_min hε₀ (by linarith), min_le_right _ _,
      (thickening_mono (min_le_left _ _) _).trans hthick₀⟩
  let GM : Set (E × P9Pt) := ⋂ i, ((charts.moser i).source ∩
    M i ⁻¹' launchPhysicalTube (ε / 4) (1 + ε / 4))
  have openGM : IsOpen GM := isOpen_iInter_of_finite fun i =>
    (cont i).isOpen_inter_preimage (charts.moser i).openSource (launchPhysicalTubeOpen _ _)
  have coreGM : C ×ˢ {z : P9Pt | CompactModelSky z} ⊆ GM := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    refine mem_iInter.mpr fun i => ⟨?_, ?_⟩
    · exact (charts.moser i).markedSource p ((charts.moser i).containsParams hp) z hz
    · change M i (p, z) ∈ launchPhysicalTube (ε / 4) (1 + ε / 4)
      rw [first i p ((charts.moser i).baseWithin ((charts.moser i).containsParams hp)) z hz]
      exact launchSelFlatPhysical (by linarith) (by linarith) hz
  obtain ⟨Am, Wm, oAm, oWm, CAm, KWm, AWm⟩ :=
    generalized_tube_lemma compact compactModelSky_isCompact_local openGM coreGM
  obtain ⟨ε₂, hε₂, hthick₂⟩ := compactModelSky_isCompact_local.exists_thickening_subset_open oWm KWm
  have angleCore : closedBall (0 : K5Dir) 1 ⊆ charts.angleCoordinates := fun q hq =>
    charts_angleCoordinates_contains charts (mem_closedBall_zero_iff.mp hq)
  obtain ⟨εa, hεa, hthickA⟩ := (isCompact_closedBall (0 : K5Dir) 1).exists_thickening_subset_open
    (charts_angleCoordinates_open charts) angleCore
  obtain ⟨δ, hδ, hδa', hδn, hδρ, hδ₂, hδcap⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δa ∧ δ ≤ nR / 2 ∧ δ ≤ ρc / 4 ∧ δ ≤ ε₂ / 4 ∧ δ ≤ δcap :=
    ⟨min (min (min δa (nR / 2)) (min (ρc / 4) (ε₂ / 4))) δcap,
      lt_min (lt_min (lt_min hδa (by linarith)) (lt_min (by linarith) (by linarith))) hcap,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      min_le_right _ _⟩
  obtain ⟨R₀, hR₀, hR₀a, hR₀2, hR₀d, hR₀ρ, hR₀₂, hR₀A⟩ :
      ∃ R₀ : ℝ, 1 < R₀ ∧ R₀ ≤ Ra ∧ R₀ ≤ 2 ∧ R₀ < dR ∧ R₀ ≤ 1 + ρc / 4 ∧ R₀ ≤ 1 + ε₂ / 4 ∧
        R₀ ≤ 1 + εa / 2 :=
    ⟨min (min (min Ra 2) (min ((1 + dR) / 2) (1 + ρc / 4))) (min (1 + ε₂ / 4) (1 + εa / 2)),
      lt_min (lt_min (lt_min hRa (by norm_num)) (lt_min (by linarith) (by linarith)))
        (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
        (by linarith),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨Bg, X, Rd, oBg, CBg, oX, hX, hRd, hRdR₀, tubes⟩ :=
    launchUniformGraphChartTubes branch charts compact g data first joint hδ hR₀
  obtain ⟨m, hm, hmn, hmd, hmε, hmρ, hm₂, hmA, hmg⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ nR / 2 ∧
      m ≤ (dR - Rd) / 2 ∧ m ≤ ε / 4 ∧ m ≤ ρc / 4 ∧ m ≤ ε₂ / 4 ∧ m ≤ εa / 4 ∧ m ≤ ρg / 2 :=
    ⟨min (min (min (nR / 2) ((dR - Rd) / 2)) (min (ε / 4) (ρc / 4)))
        (min (min (ε₂ / 4) (εa / 4)) (ρg / 2)),
      lt_min (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
        (lt_min (lt_min (by linarith) (by linarith)) (by linarith)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hRdpos : 0 < Rd := by linarith
  have hinv := launchSelInvLower hRdpos
  refine ⟨Ba ∩ At ∩ Bg ∩ Ω' ∩ Am, X, δ, Rd, ε / 4, 1 + ε / 4, 1 - ρc / 2, m,
    hδcap, by linarith, by linarith, rfl, hRdR₀.trans hR₀ρ,
    (((oBa.inter oAt).inter oBg).inter openΩ').inter oAm,
    fun p hp => ⟨⟨⟨⟨CBa hp, CAt hp⟩, CBg hp⟩, CΩ' hp⟩, CAm hp⟩,
    oX, hX, hδ, hRd, hRdR₀.trans hR₀2, by linarith, by linarith, hm,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p hp z hz
    obtain ⟨h0, h1, h3, h2, h4⟩ := hz
    exact tubeA i p hp.1.1.1.1 z ⟨h0.trans_le hδa', h1.trans_le hδa', h3.trans_le hδa',
      h2.trans_le (hRdR₀.trans hR₀a), h4.trans_le (hRdR₀.trans hR₀a)⟩
  · intro p hp x hx
    exact tubes p hp.1.1.2 x hx
  · intro i p hp z hz
    rw [hO i]
    obtain ⟨h0, h1, h3, h2, h4⟩ := launchThickening_k5Tube hz
    exact ⟨hp.1.2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro i p hp w hw
    obtain ⟨h0, h1, h2, h3, h4⟩ := launchThickening_physicalTube hw
    have hw2 : w ∈ launchPhysicalTube (ε / 2) (1 + ε / 2) :=
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    exact mem_iInter.mp
      (AWt (mk_mem_prod hp.1.1.1.2 (hthick (launchPhysicalTube_subset_thickening hε hw2)))) i
  · intro i p hp z hz
    obtain ⟨h0, h1, h3, h2, h4⟩ := launchThickening_k5Tube hz
    have hz2 : z ∈ k5Tube (ε₂ / 2) (1 + ε₂ / 2) :=
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    exact (mem_iInter.mp
      (AWm (mk_mem_prod hp.2 (hthick₂ (k5Tube_subset_thickening_compactModelSky hε₂ hz2)))) i).2
  · intro p hp x hx q hq
    have h0 : ‖(0 : K5Dir)‖ < Rd := by
      rw [norm_zero]
      exact hRdpos
    have hbase := ((tubes p hp.1.1.2 0 hX).1 (false, false) 0 h0).1.1
    have hqA : q ∈ charts.angleCoordinates := by
      apply hthickA
      rw [thickening_closedBall hεa zero_le_one]
      exact mem_ball_zero_iff.mpr (by linarith)
    exact ⟨hbase, hx, hqA⟩

private theorem an14_physicalTube_subset_canonChart {δ₁ R₁ R : ℝ} (hδ₁ : 0 < δ₁) (hδR : δ₁ ≤ R)
    (hR₁ : R₁ ≤ 2) (c : Bool × Bool) : launchPhysicalTube δ₁ R₁ ⊆ canonChart R c := by
  rintro w ⟨h0, h1, h2, h3, h4⟩
  refine ⟨lt_of_lt_of_le ((pi_norm_lt_iff hδ₁).2 fun p => ?_) hδR, h3.trans_le hR₁,
    h4.trans_le hR₁⟩
  simp only [hitBase]
  split_ifs
  · simpa using hδ₁
  · exact h0
  · exact h1
  · exact h2

private theorem an14_compactModelSky_mem {nR dR : ℝ} (hn : 0 < nR) (hd : 1 < dR) {z : P9Pt}
    (hz : CompactModelSky z) : z ∈ k5Tube nR dR ∩ k5Sky := by
  obtain ⟨⟨z0, z1, z3⟩, z2, z4⟩ := hz
  exact ⟨⟨by simpa [z0] using hn, by simpa [z1] using hn, by simpa [z3] using hn,
    z2.trans_lt hd, z4.trans_lt hd⟩, z0, z1, z3⟩

/-- Proof of `T_6_2_an30_selection_v2` (`AN30SelectionProp`) from `T_4_2_sky_branch` and
`T_4_2_sky_local`. -/
theorem S_6_2_an30_selection_v2_v1 (branch : T_4_2_sky_branch) (localBranch : T_4_2_sky_local) :
    T_6_2_an30_selection_v2 := by
  intro E _ _ _ _ Ω C openΩ compact CΩ P present g F Γ ρ R K T data transition joint M nR dR
    hn hd analytic flat hR
  have openO : ∀ _ : K5Chart, IsOpen (Ω ×ˢ k5Tube nR dR) := fun _ =>
    openΩ.prod (launchTubeOpen nR dR)
  have coreO : ∀ _ : K5Chart, Ω ×ˢ {z | CompactModelSky z} ⊆ Ω ×ˢ k5Tube nR dR :=
    fun _ w hw => ⟨hw.1, (an14_compactModelSky_mem hn hd hw.2).1⟩
  have central : ∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z →
      M i (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun y => M i (p, y)) z = fderiv ℂ generationFlatToPhysical z :=
    fun i p hp z hz => flat i p hp z (an14_compactModelSky_mem hn hd hz)
  obtain ⟨charts⟩ := prepareJointFourSkyCharts Ω C openΩ compact CΩ P branch g F Γ ρ R K T
    data joint M (fun _ => Ω ×ˢ k5Tube nR dR) openO coreO analytic central
  have eval : HasJointFourSkyEvaluation charts :=
    evaluationFromJointFourSkyCharts compact P present branch localBranch g F Γ ρ R K T data
      transition (joint (false, false)) M (fun _ => Ω ×ˢ k5Tube nR dR)
      (analytic (false, false)) (central (false, false)) charts
  have cont : ∀ i, ContinuousOn (M i) (charts.moser i).source := fun i =>
    (analytic i).continuousOn.mono (charts.moser i).sourceWithin
  refine ⟨charts, eval, ?_⟩
  intro ρc ρg δcap δ₁cap hρc hρc1 hρg hcap hcap₁
  have hcap' : 0 < min δ₁cap (min R 1) := lt_min hcap₁ (lt_min hR one_pos)
  obtain ⟨A, X, δ, Rd, δ₁, R₁, η, m, hδc, hδ₁c, hR₁c, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hδ₁, rest⟩ :=
    launchParameterSelectionAN9 branch charts compact g data
      (fun i p hp z hz => (central i p hp z hz).1) joint cont openΩ CΩ (fun _ => rfl) hn hd
      hρc hρc1 hρg hcap hcap'
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ := rest
  have hR₁2 : R₁ ≤ 2 := hR₁c.trans (by linarith [min_le_right δ₁cap (min R 1), min_le_right R 1])
  have hδ₁R : δ₁ ≤ R := hδ₁c.trans ((min_le_right _ _).trans (min_le_left _ _))
  exact ⟨A, X, δ, Rd, δ₁, R₁, η, m,
    fun c => an14_physicalTube_subset_canonChart hδ₁ hδ₁R hR₁2 c,
    hδc, hδ₁c.trans (min_le_left _ _), h1, h2, h3, h4, h5, h6, h7, h8, h9, hδ₁, r1, r2, r3, r4,
    r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    hR₁c.trans (by linarith [min_le_left δ₁cap (min R 1)])⟩

end ProjectiveTwistorEinsteinGerms.Cards
