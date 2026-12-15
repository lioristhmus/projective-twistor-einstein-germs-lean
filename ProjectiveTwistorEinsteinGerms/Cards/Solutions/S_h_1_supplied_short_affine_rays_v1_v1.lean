module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_supplied_short_affine_rays_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private theorem h1RayVerticalFinrank :
    Module.finrank ℂ (MPt × (ℂ × ℂ)) = Module.finrank ℂ ((Fin 5 → ℂ) × ℂ) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_fin_fun, Module.finrank_self, Fintype.card_prod, Fintype.card_fin]

private theorem h1RayFibreDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F : E × Y → Z} {s : E} {u : Y} (h : DifferentiableAt ℂ F (s, u)) (v : Y) :
    fderiv ℂ (fun x => F (s, x)) u v = fderiv ℂ F (s, u) (0, v) := by
  have hin : HasFDerivAt (fun x : Y => (s, x)) (ContinuousLinearMap.inr ℂ E Y) u :=
    (hasFDerivAt_const s u).prodMk (hasFDerivAt_id u)
  exact congrArg (fun L : Y →L[ℂ] Z => L v) (h.hasFDerivAt.comp u hin).fderiv

private def h1RayTimeDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E × ℂ → ℂ) (su : E × ℂ) : ℂ :=
  fderiv ℂ F su ((0 : E), (1 : ℂ))

private theorem h1RayTimeDeriv_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {su : E × ℂ} (h : AnalyticAt ℂ F su) :
    deriv (fun u => F (su.1, u)) su.2 = h1RayTimeDeriv F su := by
  rcases su with ⟨s, u⟩
  unfold h1RayTimeDeriv
  rw [← h1RayFibreDeriv h.differentiableAt]
  exact fderiv_apply_one_eq_deriv.symm

private theorem h1RayTimeDeriv_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {su : E × ℂ} (h : AnalyticAt ℂ F su) :
    AnalyticAt ℂ (h1RayTimeDeriv F) su :=
  (ContinuousLinearMap.analyticAt
    (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))) _).comp h.fderiv

private theorem h1RayTimeDeriv_second {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {su : E × ℂ} (h : AnalyticAt ℂ F su) :
    iteratedDeriv 2 (fun u => F (su.1, u)) su.2 =
      h1RayTimeDeriv (h1RayTimeDeriv F) su := by
  rcases su with ⟨s, u⟩
  have hin : ContinuousAt (fun t : ℂ => (s, t)) u :=
    continuousAt_const.prodMk continuousAt_id
  have he : (fun t => deriv (fun v => F (s, v)) t) =ᶠ[𝓝 u]
      (fun t => h1RayTimeDeriv F (s, t)) :=
    (hin.tendsto.eventually h.eventually_analyticAt).mono
      fun t ht => h1RayTimeDeriv_eq ht
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  exact h1RayTimeDeriv_eq (h1RayTimeDeriv_an h)

private theorem h1RayJointDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    (J : E × (MPt × (ℂ × ℂ)) → (Fin 5 → ℂ) × ℂ) (p : E) (y : MPt × (ℂ × ℂ))
    (hJ : AnalyticAt ℂ J (p, y))
    (hk : ∀ v, fderiv ℂ (fun w => (J (p, w)).1) y v = 0 → v ≠ 0 →
      fderiv ℂ (fun w => (J (p, w)).2) y v ≠ 0) :
    ∃ e : (E × (MPt × (ℂ × ℂ))) ≃L[ℂ] (E × ((Fin 5 → ℂ) × ℂ)),
      HasFDerivAt (fun v => (v.1, J v)) (e : _ →L[ℂ] _) (p, y) := by
  let N := fderiv ℂ J (p, y)
  let M : (MPt × (ℂ × ℂ)) →L[ℂ] ((Fin 5 → ℂ) × ℂ) :=
    N.comp (ContinuousLinearMap.inr ℂ E (MPt × (ℂ × ℂ)))
  have hM : HasFDerivAt (fun w => J (p, w)) M y :=
    hJ.differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const p y).prodMk (hasFDerivAt_id y))
  have hMker : ∀ v, M v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    have ha := (hasFDerivAt_fst.comp y hM).fderiv
    have hb := (hasFDerivAt_snd.comp y hM).fderiv
    have hq : fderiv ℂ (fun w => (J (p, w)).1) y v = 0 := by
      change fderiv ℂ (Prod.fst ∘ fun w => J (p, w)) y v = 0
      rw [ha]
      exact congrArg Prod.fst hv
    have ht : fderiv ℂ (fun w => (J (p, w)).2) y v = 0 := by
      change fderiv ℂ (Prod.snd ∘ fun w => J (p, w)) y v = 0
      rw [hb]
      exact congrArg Prod.snd hv
    exact hk v hq hne ht
  have hinj : Function.Injective M := by
    intro a b hab
    exact sub_eq_zero.mp (hMker (a - b) (by rw [map_sub, hab, sub_self]))
  have hsur : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := M.toLinearMap) h1RayVerticalFinrank).mp hinj
  let L : (E × (MPt × (ℂ × ℂ))) →L[ℂ] (E × ((Fin 5 → ℂ) × ℂ)) :=
    (ContinuousLinearMap.fst ℂ E (MPt × (ℂ × ℂ))).prod N
  have hLker : ∀ v, L v = 0 → v = 0 := by
    rintro ⟨s, v⟩ heq
    have hs : s = 0 := congrArg Prod.fst heq
    subst s
    have hv : M v = 0 := congrArg Prod.snd heq
    rw [hMker v hv]
    rfl
  have hLinj : Function.Injective L := by
    intro a b hab
    exact sub_eq_zero.mp (hLker (a - b) (by rw [map_sub, hab, sub_self]))
  have hLsur : Function.Surjective L := by
    rintro ⟨s, w⟩
    obtain ⟨v, hv⟩ := hsur (w - N (s, 0))
    refine ⟨(s, v), Prod.ext rfl ?_⟩
    change N (s, v) = w
    calc
      N (s, v) = N ((s, 0) + (0, v)) := by simp
      _ = N (s, 0) + M v := N.map_add _ _
      _ = w := by rw [hv, add_sub_cancel]
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hLinj)
    (LinearMap.range_eq_top.mpr hLsur)
  refine ⟨e, ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective]
  exact hasFDerivAt_fst.prodMk hJ.differentiableAt.hasFDerivAt

theorem S_h_1_supplied_short_affine_rays_v1_v1 : T_h_1_supplied_short_affine_rays_v1 := by
  constructor
  · intro E ι _ _ _ C a b i p seed clock
    dsimp only
    intro hJ hChart hSeed hClock hAnchor hClock' hKer
    let q := h1RayIncidenceCoord C a b i
    let tau := h1RayAffineCoord C a b i
    let J : E × (MPt × (ℂ × ℂ)) → (Fin 5 → ℂ) × ℂ := fun v => (q v.1 v.2, tau v.1 v.2)
    let A : E × (MPt × (ℂ × ℂ)) → E × ((Fin 5 → ℂ) × ℂ) := fun v => (v.1, J v)
    let c : E × (MPt × (ℂ × ℂ)) := (p, seed p)
    have hA : AnalyticAt ℂ A c := analyticAt_fst.prod hJ
    obtain ⟨e, he⟩ := h1RayJointDerivative J p (seed p) hJ hKer
    have hStrict : HasStrictFDerivAt A (e : _ →L[ℂ] _) c :=
      he.fderiv ▸ hA.hasStrictFDerivAt
    let f := hStrict.toOpenPartialHomeomorph A
    have hc : c ∈ f.source := hStrict.mem_toOpenPartialHomeomorph_source
    have hBack : AnalyticAt ℂ f.symm (A c) := f.analyticAt_symm' hc hA he.fderiv
    let seedMap : E → E × (MPt × (ℂ × ℂ)) := fun s => (s, seed s)
    have hSeedMap : AnalyticAt ℂ seedMap p := analyticAt_id.prod hSeed
    have hJSeed : AnalyticAt ℂ (J ∘ seedMap) p := hJ.comp_of_eq hSeedMap rfl
    have hQ : AnalyticAt ℂ (fun s => q s (seed s)) p := analyticAt_fst.comp hJSeed
    let G : E × ℂ → E × ((Fin 5 → ℂ) × ℂ) :=
      fun su => (su.1, q su.1 (seed su.1), clock su)
    have hQ' : AnalyticAt ℂ (fun su : E × ℂ => q su.1 (seed su.1)) (p, 0) :=
      hQ.comp_of_eq analyticAt_fst rfl
    have hG : AnalyticAt ℂ G (p, 0) := analyticAt_fst.prod (hQ'.prod hClock)
    have hGc : G (p, 0) = A c := by
      change (p, q p (seed p), clock (p, 0)) = (p, q p (seed p), tau p (seed p))
      rw [hAnchor.self_of_nhds]
    let back := f.symm ∘ G
    let ray : E × ℂ → MPt × (ℂ × ℂ) := fun su => (back su).2
    have hBack0 : back (p, 0) = c := by
      change f.symm (G (p, 0)) = c
      rw [hGc]
      exact f.left_inv hc
    have hBackAn : AnalyticAt ℂ back (p, 0) := hBack.comp_of_eq hG hGc
    have hRayAn : AnalyticAt ℂ ray (p, 0) := analyticAt_snd.comp hBackAn
    obtain ⟨V, hV, hVopen, hcV⟩ :=
      mem_nhds_iff.mp (inter_mem (f.open_source.mem_nhds hc) hChart)
    have hVsrc : V ⊆ f.source := fun _ hv => (hV hv).1
    have hVchart : ∀ v ∈ V, AtlasInChart (C v.1).O ((C v.1).Q v.2.1 a b v.2.2) i :=
      fun _ hv => (hV hv).2
    have hNearBack : ∀ᶠ su in 𝓝 (p, (0 : ℂ)), back su ∈ V := by
      have h := hVopen.mem_nhds hcV
      rw [← hBack0] at h
      exact hBackAn.continuousAt.preimage_mem_nhds h
    have hNearTarget : ∀ᶠ su in 𝓝 (p, (0 : ℂ)), G su ∈ f.target := by
      have h := f.open_target.mem_nhds (f.map_source hc)
      change f.target ∈ 𝓝 (A c) at h
      rw [← hGc] at h
      exact hG.continuousAt.preimage_mem_nhds h
    let m := ‖h1RayTimeDeriv clock (p, 0)‖ / 2
    let M2 := ‖h1RayTimeDeriv (h1RayTimeDeriv clock) (p, 0)‖ + 1
    have hp : h1RayTimeDeriv clock (p, 0) ≠ 0 :=
      (h1RayTimeDeriv_eq hClock) ▸ hClock'
    have hm : 0 < m := half_pos (norm_pos_iff.mpr hp)
    have hM2 : 0 ≤ M2 := by dsimp [M2]; positivity
    have hmEv : ∀ᶠ su in 𝓝 (p, (0 : ℂ)), m < ‖h1RayTimeDeriv clock su‖ :=
      continuousAt_const.eventually_lt (h1RayTimeDeriv_an hClock).continuousAt.norm
        (by dsimp [m]; linarith [norm_pos_iff.mpr hp])
    have hM2Ev : ∀ᶠ su in 𝓝 (p, (0 : ℂ)),
        ‖h1RayTimeDeriv (h1RayTimeDeriv clock) su‖ < M2 :=
      (h1RayTimeDeriv_an (h1RayTimeDeriv_an hClock)).continuousAt.norm.eventually_lt
        continuousAt_const (by dsimp [M2]; linarith)
    have hClockMargins : ∀ᶠ su in 𝓝 (p, (0 : ℂ)),
        m ≤ ‖deriv (fun u => clock (su.1, u)) su.2‖ ∧
        ‖iteratedDeriv 2 (fun u => clock (su.1, u)) su.2‖ ≤ M2 := by
      filter_upwards [hmEv, hM2Ev, hClock.eventually_analyticAt] with su hs1 hs2 ha
      rw [h1RayTimeDeriv_eq ha, h1RayTimeDeriv_second ha]
      exact ⟨le_of_lt hs1, le_of_lt hs2⟩
    have hSeedV : ∀ᶠ s in 𝓝 p, seedMap s ∈ V :=
      hSeedMap.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hcV)
    have hbAll := hNearBack.and (hNearTarget.and (hRayAn.eventually_analyticAt.and
      (hClock.eventually_analyticAt.and hClockMargins)))
    have hsAll := hSeedV.and hAnchor
    obtain ⟨rb, hrb, hb⟩ := Metric.eventually_nhds_iff.mp hbAll
    obtain ⟨rs, hrs, hs⟩ := Metric.eventually_nhds_iff.mp hsAll
    let r := min rb rs
    have hr : 0 < r := lt_min hrb hrs
    have hSeedOn : ∀ s ∈ Metric.ball p r, seedMap s ∈ V ∧ clock (s, 0) = tau s (seed s) :=
      fun s h => hs (lt_of_lt_of_le (Metric.mem_ball.mp h) (min_le_right _ _))
    have hProdOn : ∀ s ∈ Metric.ball p r, ∀ u ∈ Metric.ball (0 : ℂ) r,
        back (s, u) ∈ V ∧ G (s, u) ∈ f.target ∧ AnalyticAt ℂ ray (s, u) ∧
        AnalyticAt ℂ clock (s, u) ∧ m ≤ ‖deriv (fun t => clock (s, t)) u‖ ∧
        ‖iteratedDeriv 2 (fun t => clock (s, t)) u‖ ≤ M2 := by
      intro s hs u hu
      apply hb
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _),
        lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_left _ _)⟩
    have hRead : ∀ s ∈ Metric.ball p r, ∀ u ∈ Metric.ball (0 : ℂ) r,
        back (s, u) = (s, ray (s, u)) ∧
        q s (ray (s, u)) = q s (seed s) ∧ tau s (ray (s, u)) = clock (s, u) := by
      intro s hs u hu
      have hRight : A (back (s, u)) = G (s, u) := f.right_inv (hProdOn s hs u hu).2.1
      have hS : (back (s, u)).1 = s := congrArg Prod.fst hRight
      have hPoint : back (s, u) = (s, ray (s, u)) := Prod.ext hS rfl
      rw [hPoint] at hRight
      exact ⟨hPoint, congrArg (Prod.fst ∘ Prod.snd) hRight, congrArg (Prod.snd ∘ Prod.snd) hRight⟩
    refine ⟨r, m, M2, V, ray, hr, hm, hM2, hVopen, hcV, ?_, ?_⟩
    · rintro ⟨s, u⟩ h
      exact (hProdOn s h.1 u h.2).2.2.1
    · intro s hs
      have hzero : ray (s, 0) = seed s := by
        have hG0 : G (s, 0) = A (seedMap s) := by
          change (s, q s (seed s), clock (s, 0)) = (s, q s (seed s), tau s (seed s))
          rw [(hSeedOn s hs).2]
        have hback : back (s, 0) = seedMap s := by
          change f.symm (G (s, 0)) = seedMap s
          rw [hG0]
          exact f.left_inv (hVsrc (hSeedOn s hs).1)
        exact congrArg Prod.snd hback
      refine ⟨hzero, ?_⟩
      intro u hu
      obtain ⟨hback, hq, ht⟩ := hRead s hs u hu
      have hMem : (s, ray (s, u)) ∈ V := hback ▸ (hProdOn s hs u hu).1
      have hEq : (fun t => tau s (ray (s, t))) =ᶠ[𝓝 u] (fun t => clock (s, t)) :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hu) fun t ht' =>
          (hRead s hs t ht').2.2
      have hMargins := (hProdOn s hs u hu).2.2.2.2
      refine ⟨hMem, hVchart _ hMem, hq, ht, hEq.deriv_eq, hEq.iteratedDeriv_eq 2, ?_, ?_, ?_⟩
      · rw [hEq.deriv_eq]
        exact hMargins.1
      · rw [hEq.iteratedDeriv_eq 2]
        exact hMargins.2
      ·
        intro v hv hvq hvt
        have hEq' : A (s, v) = G (s, u) := Prod.ext rfl (Prod.ext hvq hvt)
        have hAtV : back (s, u) = (s, v) := by
          change f.symm (G (s, u)) = (s, v)
          rw [← hEq']
          exact f.left_inv (hVsrc hv)
        exact (congrArg Prod.snd hAtV).symm
  · intro ι C L a b i z hC hi
    have hAt := hC.1.2.2.2.self_of_nhds
    have hLift := hC.2.2.2.2.1.self_of_nhds
    exact ⟨hAt.2.2.2.2.2.2 a b z i hi, fun v => hLift.2.2.2.2 a b z i hi v.1 v.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
