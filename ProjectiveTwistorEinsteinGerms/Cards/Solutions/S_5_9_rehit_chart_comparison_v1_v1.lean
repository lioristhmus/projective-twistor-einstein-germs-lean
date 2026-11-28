module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_chart_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_sky_hit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an18_clock_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

private theorem c4_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign; split_ifs <;> norm_num


private theorem c4_sign_norm (i : K5Chart) : ‖generationHilbertFrameSign i‖ = 1 := by
  unfold generationHilbertFrameSign; split_ifs <;> simp


private theorem c4_jt_congr (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g :=
  jetCalc.1.2.1 N h


private theorem c4_jt_zero (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ) :
    jetTrunc N (fun _ : ℂ => (0 : ℂ)) = 0 :=
  jetCalc.1.2.2.2.1 N


private theorem c4_jt_mul (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε * g ε) = jetTrunc N f * jetTrunc N g :=
  jetCalc.1.2.2.2.2.2.2.1 N hf hg


private theorem c4_jt_sum (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc N (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc N (f a) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.1 N s f hf


private theorem c4_jt_eval_zero (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (h : jetTrunc N f = jetTrunc N g) : f 0 = g 0 := by
  have h0 := (jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N f g).mp h 0 (Nat.zero_le N)
  simpa [ampTaylorCoeff] using h0


private theorem c4_jt_eval_zero_of_zero (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f : ℂ → ℂ} (h : jetTrunc N f = 0) : f 0 = 0 := by
  have h0 := (jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N f).mp h 0 (Nat.zero_le N)
  simpa [ampTaylorCoeff] using h0


private theorem c4_param_deriv_an (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E × ℂ → ℂ} {p₀ : E × ℂ}
    (hF : AnalyticAt ℂ F p₀) :
    AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2) p₀ :=
  jetCalc.2.1.2.1 hF


private theorem c4_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : AnalyticAt ℂ g y) (hf : AnalyticAt ℂ f x) (hxy : f x = y) :
    AnalyticAt ℂ (fun u => g (f u)) x := by
  subst hxy; exact hg.comp hf


private theorem c4_ev_an_tendsto {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : AnalyticAt ℂ g y) (hf : Tendsto f (𝓝 x) (𝓝 y)) :
    ∀ᶠ u in 𝓝 x, AnalyticAt ℂ g (f u) :=
  hf.eventually hg.eventually_analyticAt


private theorem c4_pi_an {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ a : ι, AnalyticAt ℂ (fun u => f u a) x) :
    AnalyticAt ℂ f x :=
  AnalyticAt.pi hf


private theorem c4_presMoser_left {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (h : IsPrescribedMoser P α D Y) {l : K5Chart} {y : P9Pt} (hy : y ∈ D.chart l) :
    storedMoser Y l true (storedMoser Y l false y) = y := by
  obtain ⟨_, _, h'⟩ := h; exact (h' l y hy).2.2.1


private theorem c4_proj_comp {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {f : E → ι → ℂ} {x : E} (a : ι) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun u => f u a) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).analyticAt _).comp hf


private theorem c4_slice_eps {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {y : E} (hF : AnalyticAt ℂ F (0, y)) :
    AnalyticAt ℂ (fun ε : ℂ => F (ε, y)) 0 :=
  c4_comp hF (analyticAt_id.prod analyticAt_const) rfl


private theorem c4_slice_curve {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : ℂ × E → G} {γ : ℂ → E} {y : E}
    (hF : AnalyticAt ℂ F (0, y)) (hγ : AnalyticAt ℂ γ 0) (hy : γ 0 = y) :
    AnalyticAt ℂ (fun ε : ℂ => F (ε, γ ε)) 0 :=
  c4_comp hF (analyticAt_id.prod hγ) (Prod.ext rfl hy)


private theorem c4_comp_congr (compCong : T_6_jet_multivariate_comp_congruent)
    {ι : Type} [Fintype ι] (N : ℕ)
    (F : ℂ × (ι → ℂ) → ℂ) (Y Z : ℂ → ι → ℂ) (y₀ : ι → ℂ) (hY0 : Y 0 = y₀)
    (hY : ∀ a, AnalyticAt ℂ (fun ε => Y ε a) 0) (hZ : ∀ a, AnalyticAt ℂ (fun ε => Z ε a) 0)
    (hF : AnalyticAt ℂ F (0, y₀))
    (heq : ∀ a, jetTrunc N (fun ε => Y ε a) = jetTrunc N (fun ε => Z ε a)) :
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε => F (ε, Z ε)) := by
  subst hY0
  exact compCong ι N F F Y Z (AnalyticAt.pi hY) (AnalyticAt.pi hZ) hF hF
    (Filter.Eventually.of_forall fun _ => rfl) (funext heq)


private theorem c4_joint_analyticAt_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {f : ℂ → E → ℂ} (hf : componentAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 S
      (fun _ => f)) {x : E} (hx : x ∈ S) : AnalyticAt ℂ (fun p : ℂ × E => f p.1 p.2) (0, x) :=
  c4_comp (hf (0, 0, x) ⟨Set.mem_univ _, mem_closedBall_self le_rfl, hx⟩)
    (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl


private theorem c4_stored_an_moser {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i : K5Chart) (inv : Bool) (q : Fin 5) {x : P9Pt} (hx : x ∈ D.parent (.moser i inv q)) :
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 (.moser i inv q) p.2) (0, x) :=
  let h : componentAnalyticOn (E := P9Pt) (Set.univ : Set (GenerationParam 0)) 0
      (D.parent (.moser i inv q)) (fun _ ε => Y ε (.moser i inv q)) := hAn (.moser i inv q)
  c4_joint_analyticAt_zero h hx


private theorem c4_stored_an_moserMul {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i : K5Chart) (inv : Bool) {x : P9Pt} (hx : x ∈ D.parent (.moserMultiplier i inv)) :
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 (.moserMultiplier i inv) p.2) (0, x) :=
  let h : componentAnalyticOn (E := P9Pt) (Set.univ : Set (GenerationParam 0)) 0
      (D.parent (.moserMultiplier i inv)) (fun _ ε => Y ε (.moserMultiplier i inv)) :=
    hAn (.moserMultiplier i inv)
  c4_joint_analyticAt_zero h hx


private theorem c4_stored_an_eval {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (inv : Bool) (q : Index) {x : MPt} (hx : x ∈ D.parent (.evaluation inv q)) :
    AnalyticAt ℂ (fun p : ℂ × MPt => Y p.1 (.evaluation inv q) p.2) (0, x) :=
  let h : componentAnalyticOn (E := MPt) (Set.univ : Set (GenerationParam 0)) 0
      (D.parent (.evaluation inv q)) (fun _ ε => Y ε (.evaluation inv q)) :=
    hAn (.evaluation inv q)
  c4_joint_analyticAt_zero h hx


private theorem c4_stored_an_density {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (inv : Bool) {x : MPt} (hx : x ∈ D.parent (.density inv)) :
    AnalyticAt ℂ (fun p : ℂ × MPt => Y p.1 (.density inv) p.2) (0, x) :=
  let h : componentAnalyticOn (E := MPt) (Set.univ : Set (GenerationParam 0)) 0
      (D.parent (.density inv)) (fun _ ε => Y ε (.density inv)) := hAn (.density inv)
  c4_joint_analyticAt_zero h hx


private theorem c4_partial_snd_analyticAt {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {f : E × F → G} {p₀ : E × F} (hf : AnalyticAt ℂ f p₀) (v : F) :
    AnalyticAt ℂ (fun p : E × F => fderiv ℂ (fun y => f (p.1, y)) p.2 v) p₀ := by
  have h1 : AnalyticAt ℂ (fun p : E × F => fderiv ℂ f p ((0 : E), v)) p₀ :=
    ((ContinuousLinearMap.apply ℂ G ((0 : E), v)).analyticAt _).comp hf.fderiv
  refine h1.congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hd : HasFDerivAt (fun y => f (p.1, y))
      ((fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ E F)) p.2 :=
    hp.differentiableAt.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  rw [hd.fderiv]; rfl


private theorem c4_k5Tube_isOpen (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))


private theorem c4_launchPhysicalTube_isOpen (δ R : ℝ) : IsOpen (launchPhysicalTube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))


private theorem c4_flatToPhys_hasFDeriv (z : P9Pt) :
    ∃ L : P9Pt ≃L[ℂ] P9Pt, HasFDerivAt generationFlatToPhysical (L : P9Pt →L[ℂ] P9Pt) z := by
  have h1 : AnalyticAt ℂ generationFlatToPhysical z := by
    refine c4_pi_an fun q => ?_
    fin_cases q
    · exact (c4_proj_comp (3 : Fin 5) analyticAt_id).neg
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5)).analyticAt z
    · exact (c4_proj_comp (0 : Fin 5) analyticAt_id).fun_add
        ((c4_proj_comp (4 : Fin 5) analyticAt_id).fun_mul (c4_proj_comp (3 : Fin 5) analyticAt_id))
    · exact (c4_proj_comp (2 : Fin 5) analyticAt_id).neg
    · exact (c4_proj_comp (4 : Fin 5) analyticAt_id).neg
  have h2 : AnalyticAt ℂ generationFlatFromPhysical (generationFlatToPhysical z) := by
    refine c4_pi_an fun q => ?_
    fin_cases q
    · exact (c4_proj_comp (2 : Fin 5) analyticAt_id).fun_sub
        ((c4_proj_comp (4 : Fin 5) analyticAt_id).fun_mul (c4_proj_comp (0 : Fin 5) analyticAt_id))
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5)).analyticAt _
    · exact (c4_proj_comp (3 : Fin 5) analyticAt_id).neg
    · exact (c4_proj_comp (0 : Fin 5) analyticAt_id).neg
    · exact (c4_proj_comp (4 : Fin 5) analyticAt_id).neg
  have hleft : ∀ x : P9Pt, generationFlatFromPhysical (generationFlatToPhysical x) = x := by
    intro x; funext q; fin_cases q <;> simp [generationFlatFromPhysical, generationFlatToPhysical]
  have hcomp := (h2.differentiableAt.hasFDerivAt.comp z h1.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id z).congr_of_eventuallyEq (Filter.Eventually.of_forall hleft))
  have hinj : Function.Injective (fderiv ℂ generationFlatToPhysical z) := fun u v heq => by
    have l (x : P9Pt) : fderiv ℂ generationFlatFromPhysical (generationFlatToPhysical z)
        (fderiv ℂ generationFlatToPhysical z x) = x := congrArg (fun M : P9Pt →L[ℂ] P9Pt => M x) hcomp
    exact (l u).symm.trans ((congrArg (fderiv ℂ generationFlatFromPhysical (generationFlatToPhysical z)) heq).trans (l v))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ generationFlatToPhysical z).toLinearMap) rfl).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℂ generationFlatToPhysical z)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj), h1.differentiableAt.hasFDerivAt⟩


private theorem c4_moser_joint_right_inv
    (compInv : T_6_2_compact_parameter_inverse)
    {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    {η δ Rd : ℝ} (hη : 0 < η) (hDch : ∀ l, D.chart l = k5Tube δ Rd)
    (hDpar : ∀ i q, k5Tube δ Rd ⊆ D.parent (.moser i false q))
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (hM0 : ∀ i, ∀ y ∈ k5Tube δ Rd, storedMoser (Y 0) i false y = generationFlatToPhysical y)
    (hLeft : ∀ ε ∈ ball (0 : ℂ) η, ∀ i, ∀ y ∈ D.chart i,
      storedMoser (Y ε) i true (storedMoser (Y ε) i false y) = y)
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ Rd) :
    storedMoser (Y 0) i true (generationFlatToPhysical z) = z ∧
    ∀ᶠ p : ℂ × P9Pt in 𝓝 ((0 : ℂ), generationFlatToPhysical z),
      storedMoser (Y p.1) i true p.2 ∈ k5Tube δ Rd ∧
      storedMoser (Y p.1) i false (storedMoser (Y p.1) i true p.2) = p.2 := by
  have hleft : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ k5Tube δ Rd,
      storedMoser (Y ε) i true (storedMoser (Y ε) i false y) = y := fun ε hε y hy =>
    hLeft ε hε i y (by rw [hDch i]; exact hy)
  have hzz : storedMoser (Y 0) i true (generationFlatToPhysical z) = z := by
    rw [← hM0 i z hz]; exact hleft 0 (mem_ball_self hη) z hz
  have hMA : AnalyticAt ℂ (fun p : ℂ × P9Pt => storedMoser (Y p.1) i false p.2) (0, z) :=
    AnalyticAt.pi fun q => c4_stored_an_moser hAn i false q (hDpar i q hz)
  obtain ⟨L, hL⟩ := c4_flatToPhys_hasFDeriv z
  have hL' : HasFDerivAt (fun y => storedMoser (Y 0) i false y) (L : P9Pt →L[ℂ] P9Pt) z :=
    hL.congr_of_eventuallyEq (Filter.eventually_of_mem ((c4_k5Tube_isOpen δ Rd).mem_nhds hz)
      fun y hy => hM0 i y hy)
  obtain ⟨U, V, J, _, hCU, hVo, hCV, _, hJU, hAJ, hJA⟩ :=
    compInv (E := ℂ) (X := P9Pt) (fun p => storedMoser (Y p.1) i false p.2)
      {(0, z)} isCompact_singleton (Set.injOn_singleton _ _)
      (fun p hp => by rw [mem_singleton_iff.mp hp]; exact hMA)
      (fun p hp => by rw [mem_singleton_iff.mp hp]; exact ⟨L, hL'⟩)
  have hp0 : ((0 : ℂ), generationFlatToPhysical z) ∈ V :=
    hCV ⟨(0, z), mem_singleton _, Prod.ext rfl (hM0 i z hz)⟩
  have hJ0 : J (0, generationFlatToPhysical z) = z := by
    have h1 := hJU (0, z) (hCU (mem_singleton _))
    simpa [hM0 i z hz] using h1
  have hJ_in : ∀ᶠ p : ℂ × P9Pt in 𝓝 ((0 : ℂ), generationFlatToPhysical z), J p ∈ k5Tube δ Rd := by
    have hc : Tendsto J (𝓝 ((0 : ℂ), generationFlatToPhysical z)) (𝓝 z) :=
      (hJA _ hp0).continuousAt.tendsto.mono_right (by rw [hJ0])
    exact hc.eventually ((c4_k5Tube_isOpen δ Rd).mem_nhds hz)
  refine ⟨hzz, ?_⟩
  filter_upwards [hVo.mem_nhds hp0, hJ_in,
    (isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hη)] with p hpV hpK hpη
  have hJEq : storedMoser (Y p.1) i true p.2 = J p := by
    rw [← hAJ p hpV, hleft p.1 hpη (J p) hpK]
  rw [hJEq]
  exact ⟨hpK, hAJ p hpV⟩


private theorem c4_flat_offset_eq_id
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ R_hit ρ_ray : ℝ}
    (hSel : IsSourceSelectedTractor Λ C R)
    (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray)
    (hDens0 : ∀ x ∈ ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hRayDom : ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hRay0 : ∀ t ∈ ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t = ft2RayPoint i z t)
    (hBaseBd : ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit) :
    ∀ t ∈ ball (0 : ℂ) ρ_ray,
      sourceRayDensity R.lift 0 i z t = 1 ∧
      sourceReadoutAffineOffset R 0 i z t = t := by
  have hS := hSel i z hz
  have h0 : sourceReadoutAffineOffset R 0 i z 0 = 0 :=
    c4_jt_eval_zero_of_zero jetCalc N (f := fun ε => sourceReadoutAffineOffset R ε i z 0) hS.2.2.2.1
  have hσ0 : ∀ t ∈ ball (0 : ℂ) ρ_ray, sourceRayDensity R.lift 0 i z t = 1 := fun t ht => by
    unfold sourceRayDensity; rw [hRay0 t ht]
    apply hDens0
    rw [mem_ball_zero_iff]
    have htn : ‖t‖ < ρ_ray := mem_ball_zero_iff.mp ht
    calc ‖ft2RayPoint i z t‖ = ‖ft2RayBase i z + t • ft2RayDir i z‖ := rfl
      _ ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by
          have : ‖t‖ ≤ 2 * ρ_ray := by linarith
          linarith [mul_le_mul_of_nonneg_right this (norm_nonneg (ft2RayDir i z))]
      _ < ρ₀ := lt_trans hBaseBd hRρ
  have hd : ∀ t ∈ ball (0 : ℂ) ρ_ray,
      DifferentiableAt ℂ (fun s => sourceReadoutAffineOffset R 0 i z s - s) t ∧
      deriv (fun s => sourceReadoutAffineOffset R 0 i z s - s) t = 0 := by
    intro t ht
    have hSt := hS.2.2.2.2.2.2.2.2.2 t (hRayDom ht)
    have hσt_an : AnalyticAt ℂ (fun s => sourceRayDensity R.lift 0 i z s) t :=
      hSt.1.comp (f := fun s : ℂ => ((0 : ℂ), s)) (analyticAt_const.prod analyticAt_id)
    have hF01_an : AnalyticAt ℂ (fun s => R.lift.fundamental 0 i s z 0 1) t :=
      (hSt.2.1 0 1).comp (f := fun s : ℂ => ((0 : ℂ), s)) (analyticAt_const.prod analyticAt_id)
    have hα_an : AnalyticAt ℂ (sourceReadoutAffineOffset R 0 i z) t :=
      hF01_an.fun_div (analyticAt_const.fun_mul hσt_an)
        (mul_ne_zero (by rw [hσ0 0 (mem_ball_self hρray)]; exact one_ne_zero)
          (by rw [hσ0 t ht]; exact one_ne_zero))
    have hdα : deriv (sourceReadoutAffineOffset R 0 i z) t = 1 := by
      have h1 := c4_jt_eval_zero jetCalc N hSt.2.2.2.2.2.1
      rw [h1, hσ0 t ht]; norm_num
    refine ⟨hα_an.differentiableAt.sub differentiableAt_id, ?_⟩
    rw [deriv_fun_sub hα_an.differentiableAt differentiableAt_fun_id, hdα, deriv_id'', sub_self]
  intro t ht
  refine ⟨hσ0 t ht, ?_⟩
  have hc := jetCalc.2.1.2.2.2.2.1 (c := (0 : ℂ)) hρray (fun s hs => (hd s hs).1) (fun s hs => (hd s hs).2) t ht
  simp only [h0, sub_zero] at hc
  exact sub_eq_zero.mp hc


private theorem c4_single_chart_clock_an
    (hClockFam : T_6_2_an18_clock_family) (hClock1 : T_6_2_an20_clock1) (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {P : GenerationPresentation} {η_5b R_hit T_hit ρX ρ_jac ρE δ Rd δ₁ R₁ : ℝ}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {E4 : ℂ × MPt → MPt} {dens : ℂ × MPt → ℂ} {Y_base : ℂ → StoredRayTuple ℂ}
    (hη_5b : 0 < η_5b) (hρX : 0 < ρX) (hρX_jac : ρX ≤ ρ_jac) (hρ_jacT : ρ_jac ≤ T_hit)
    (hδ₁R : δ₁ ≤ R_hit) (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitFlow : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (fun _ => FixedTangent.metric) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t))
        (R_hit + 1) R_hit 5 T_hit ∨
      ∀ c w, w ∈ canonChart R_hit c → ‖canonDir (fun x => F (ε, x)) c w‖ < 5)
    (hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hdensA : AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hPhysBounds : ∀ i, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρE ∧
        ‖E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))‖ < ρE ∧
        ‖dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2)
    (hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) false x = E4 (ε, x) ∧ Y_base ε (.density false) x = dens (ε, x))
    {i : K5Chart} {w_phys : ℂ → P9Pt} {sz : ℂ → P9Pt}
    (hw_an : ∀ q, AnalyticAt ℂ (fun ε => w_phys ε q) 0)
    (hw0_tube : w_phys 0 ∈ launchPhysicalTube δ₁ R₁)
    (hsz_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), sz ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz ε) = w_phys ε) :
    let Φ : ℂ × ℂ → ℂ := fun p =>
      dens (p.1, E4 (p.1, γ (p.1, hitBase (P.physicalChart i) (w_phys p.1),
        canonDir (fun x => F (p.1, x)) (P.physicalChart i) (w_phys p.1), p.2)))
    ∃ η_c : ℝ, 0 < η_c ∧ η_c ≤ η_5b ∧
      AnalyticOnNhd ℂ Φ (ball (0 : ℂ) η_c ×ˢ ball (0 : ℂ) ρX) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => an20Clock1 (fun s => Φ (p.1, s) ^ 2) p.2)
        (ball (0 : ℂ) η_c ×ˢ ball (0 : ℂ) ρX) ∧
      ∀ ε ∈ ball (0 : ℂ) η_c,
        w_phys ε ∈ launchPhysicalTube δ₁ R₁ ∧
        (∀ t ∈ ball (0 : ℂ) ρX,
          an20Clock1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
            (fun x v s => γ (ε, x, v, s)) (Y_base ε) i (sz ε))) t =
          an20Clock1 (fun s => Φ (ε, s) ^ 2) t) := by
  intro Φ
  have hw_pi : AnalyticAt ℂ w_phys 0 := AnalyticAt.pi hw_an
  have hw_ev_tube : ∀ᶠ ε in 𝓝 (0 : ℂ), w_phys ε ∈ launchPhysicalTube δ₁ R₁ :=
    hw_pi.continuousAt.preimage_mem_nhds ((c4_launchPhysicalTube_isOpen δ₁ R₁).mem_nhds hw0_tube)
  have hgood_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      ε ∈ ball (0 : ℂ) η_5b ∧ w_phys ε ∈ launchPhysicalTube δ₁ R₁ ∧
      AnalyticAt ℂ w_phys ε ∧ sz ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz ε) = w_phys ε := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_5b), hw_ev_tube,
      hw_pi.eventually_analyticAt, hsz_ev] with ε h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.1, h4.2⟩
  obtain ⟨η_c, hη_c, hη_c_mem⟩ := Metric.mem_nhds_iff.mp hgood_ev
  have hη_c_le : η_c ≤ η_5b := by
    by_contra hlt; push Not at hlt
    have hmem : ((η_5b : ℂ)) ∈ ball (0 : ℂ) η_c := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη_5b.le]; exact hlt
    have hbad := (hη_c_mem hmem).1
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη_5b.le] at hbad
    linarith
  have hΦ_an : AnalyticOnNhd ℂ Φ (ball (0 : ℂ) η_c ×ˢ ball (0 : ℂ) ρX) := by
    intro p ⟨hp1, hp2⟩
    obtain ⟨hε5, hwtube, hwA, -, -⟩ := hη_c_mem hp1
    have hcc := hcanon (P.physicalChart i) hwtube
    have hwc : w_phys p.1 ∈ canonChart R_hit (P.physicalChart i) := ⟨hcc.1.trans_le hδ₁R, hcc.2.1, hcc.2.2⟩
    have hb_an : AnalyticAt ℂ (fun ε => hitBase (P.physicalChart i) (w_phys ε)) p.1 :=
      AnalyticAt.pi fun q => by
        unfold hitBase; split_ifs
        · exact analyticAt_const
        · exact c4_proj_comp (0 : Fin 5) hwA
        · exact c4_proj_comp (1 : Fin 5) hwA
        · exact c4_proj_comp (2 : Fin 5) hwA
    have hk_an : AnalyticAt ℂ (fun ε => canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys ε)) p.1 := by
      refine AnalyticAt.pi fun a => ?_

      simp only [canonDir, Matrix.mulVec, dotProduct]

      refine Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
      have hF_a := c4_comp (hFA a b (p.1, hitBase (P.physicalChart i) (w_phys p.1)) ⟨hε5, mem_ball_zero_iff.mpr hwc.1⟩)
        (analyticAt_id.prod hb_an) rfl
      have hnd_a : AnalyticAt ℂ (fun ε => nullDir (P.physicalChart i) (hitDir (w_phys ε)) b) p.1 := by
        show AnalyticAt ℂ (fun ε => p1Spinor (P.physicalChart i).1 (w_phys ε 3) b.1 *
          p1Spinor (P.physicalChart i).2 (w_phys ε 4) b.2) p.1
        have h1 : AnalyticAt ℂ (fun ε => p1Spinor (P.physicalChart i).1 (w_phys ε 3) b.1) p.1 := by
          unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact c4_proj_comp (3 : Fin 5) hwA]
        have h2 : AnalyticAt ℂ (fun ε => p1Spinor (P.physicalChart i).2 (w_phys ε 4) b.2) p.1 := by
          unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact c4_proj_comp (4 : Fin 5) hwA]
        exact h1.fun_mul h2
      exact hF_a.fun_mul hnd_a
    have hk5 : ‖canonDir (fun x => F (p.1, x)) (P.physicalChart i) (w_phys p.1)‖ < 5 := by
      rcases hHitFlow p.1 hε5 with h1 | h2
      · exact h1.2.2.2.2.2.2.2.1 _ _ (hitDir _) hwc.1 hwc.2.1 hwc.2.2
      · exact h2 _ _ hwc
    have hη_an : AnalyticAt ℂ (fun v : ℂ × ℂ => γ (v.1, hitBase (P.physicalChart i) (w_phys v.1),
        canonDir (fun x => F (v.1, x)) (P.physicalChart i) (w_phys v.1), v.2)) p :=
      c4_comp (hγA _ ⟨hε5, hwc.1, hk5, (mem_ball_zero_iff.mp hp2).trans_le (hρX_jac.trans hρ_jacT)⟩)
        (analyticAt_fst.prod ((c4_comp hb_an analyticAt_fst rfl).prod ((c4_comp hk_an analyticAt_fst rfl).prod analyticAt_snd))) rfl
    have hpb := hPhysBounds i (p.1, w_phys p.1) ⟨hε5, hwtube⟩ p.2 (ball_subset_ball hρX_jac hp2)
    have hE4_an : AnalyticAt ℂ (fun v : ℂ × ℂ => E4 (v.1, γ (v.1, hitBase (P.physicalChart i) (w_phys v.1),
        canonDir (fun x => F (v.1, x)) (P.physicalChart i) (w_phys v.1), v.2))) p :=
      c4_comp (hE4A _ ⟨hε5, mem_ball_zero_iff.mpr hpb.1⟩) (analyticAt_fst.prod hη_an) rfl
    exact c4_comp (hdensA _ ⟨hε5, mem_ball_zero_iff.mpr hpb.2.1⟩) (analyticAt_fst.prod hE4_an) rfl
  have hΦ2_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ => Φ p ^ 2) (ball (0 : ℂ) η_c ×ˢ ball (0 : ℂ) ρX) :=
    fun p hp => ((hΦ_an p hp).pow 2).differentiableAt.differentiableWithinAt
  have hΦ2_bd : ∀ ε ∈ ball (0 : ℂ) η_c, ∀ t ∈ ball (0 : ℂ) ρX, ‖Φ (ε, t) ^ 2 - 1‖ ≤ 1 / 2 := fun ε hε t ht =>
    (hPhysBounds i (ε, w_phys ε) ⟨(hη_c_mem hε).1, (hη_c_mem hε).2.1⟩ t (ball_subset_ball hρX_jac ht)).2.2
  have hClk := hClockFam.2 (Ω := ball (0 : ℂ) η_c) isOpen_ball hρX (fun p => Φ p ^ 2) hΦ2_diff hΦ2_bd
  have hClk_eq : ∀ ε ∈ ball (0 : ℂ) η_c, ∀ t ∈ ball (0 : ℂ) ρX,
      an20Clock1 (fun s => Φ (ε, s) ^ 2) t = an18Clock (fun p : ℂ × ℂ => Φ p ^ 2) (ε, t) := by
    intro ε hε t ht
    let ψ : ℂ → ℂ := fun r => Φ (ε, r) ^ 2
    have h1 := hClock1 (f := ψ) hρX
      (fun s hs => (c4_comp ((hΦ_an (ε, s) ⟨hε, hs⟩).pow 2)
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt)
      (hΦ2_bd ε hε)
    have hdiff : ∀ s ∈ ball (0 : ℂ) ρX,
        HasDerivAt (fun u => an20Clock1 ψ u - an18Clock (fun p => Φ p ^ 2) (ε, u)) 0 s := fun s hs => by
      have hd := (h1.2.1 s hs).fun_sub (hClk.2.2.1 ε hε s hs)
      simpa [ψ] using hd
    have hconst := jetCalc.2.1.2.2.2.2.1 (c := (0 : ℂ)) hρX
      (fun s hs => (hdiff s hs).differentiableAt) (fun s hs => (hdiff s hs).deriv) t ht
    have h0' : an20Clock1 ψ 0 = 0 := h1.1
    rw [h0', hClk.2.1 ε hε, sub_zero] at hconst
    exact sub_eq_zero.mp hconst
  refine ⟨η_c, hη_c, hη_c_le, hΦ_an, ?_, fun ε hε => ⟨(hη_c_mem hε).2.1, fun t _ => ?_⟩⟩
  · intro p hp
    refine (hClk.1 p hp).congr ?_
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp] with q hq
    exact (hClk_eq q.1 hq.1 q.2 hq.2).symm
  · have hrate : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v s => γ (ε, x, v, s)) (Y_base ε) i (sz ε)) = fun s => Φ (ε, s) ^ 2 := by
      funext s; unfold an20Rate an20PhysRay
      rw [(hEvEq ε (hη_c_mem hε).1 _).1, (hEvEq ε (hη_c_mem hε).1 _).2, (hη_c_mem hε).2.2.2.2]
    rw [hrate]


private theorem c4_single_chart_an20_at_t
    (skyHitMod : T_5_9_rehit_sky_hit_v1)
    (hClock1 : T_6_2_an20_clock1) (hTimeClock : T_6_2_an32_time_clock)
    {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {Λ : ℂ} {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac ρE η_c : ℝ}
    {g_off : ℂ → MetricField}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {I E4 : ℂ × MPt → MPt} {dens : ℂ × MPt → ℂ} {M : K5Chart → ℂ × P9Pt → P9Pt}
    {F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (hη_5b : 0 < η_5b) (_hR_hit : 0 < R_hit) (_h3RT : 3 * R_hit ≤ T_hit)
    (hrE : r ≤ ρE / 100) (hm : 0 < m)
    (hδ₁ : 0 < δ₁) (hR₁65 : R₁ ≤ 65 / 64) (_hρ_jacT : ρ_jac ≤ T_hit)
    (hρX_eq : ρX = 600 * δ₁) (hρX_jac : ρX ≤ ρ_jac) (hδ₁R : δ₁ ≤ R_hit)
    (h18R : 18 * δ₁ < R_hit / 5) (h5076T : 5076 * δ₁ ≤ T_hit) (h5084E : 5084 * δ₁ < ρE)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (_hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
        (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart))
    (hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hE4Inv : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE,
      I (ε, E4 (ε, y)) = y ∧ E4 (ε, I (ε, y)) = y ∧ ‖E4 (ε, y)‖ ≤ 2 * ‖y‖ ∧ ‖dens (ε, y) ^ 2 - 1‖ < 1 / 2)
    (hLmet : L.metric = g_off) (hAch : A.chartRadius = R_hit) (hAtm : A.timeRadius = T_hit)
    (hAfr : A.frame = fun ε x => F (ε, x)) (hAgeo : A.geodesic = fun ε x v t => γ (ε, x, v, t))
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (hPhysBounds : ∀ i, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρ₀ ∧
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρE ∧
        ‖E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))‖ < ρE ∧
        AnalyticAt ℂ (fun s => dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, s)))) t ∧
        ‖dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2)
    (hThk : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base ε) i false z = M i (ε, z) ∧
      storedMoser (Y_base ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base ε (.moserMultiplier i false) z ≠ 0 ∧
      Y_base ε (.moserMultiplier i false) z * Y_base ε (.moserMultiplier i true) z = 1)
    (hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) true x = I (ε, x) ∧ storedEval (Y_base ε) false x = E4 (ε, x) ∧
      Y_base ε (.density false) x = dens (ε, x) ∧ Y_base ε (.density true) x = (dens (ε, x))⁻¹)
    (hPtAll : ∀ ε ∈ ball (0 : ℂ) η_5b,
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
      let Y := an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)
      let O₀ := fun i j => hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
      let φ₀ := hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let c₀ := hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart φ₀
      let Q₀ := skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let normalized : RayTuple K5Chart :=
        (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀,
          fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier Y φ₀ c₀,
          an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀),
          fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D Y ∧
      IsPushedForwardSkies D Y (generationPhysicalRay P Λ L A ε) normalized)
    (i : K5Chart) {z : P9Pt} (hz_D : z ∈ k5Tube δ Rd)
    (hw_phys0 : L.chartToPhysical 0 i z = generationFlatToPhysical z)
    (hw0_tube : L.chartToPhysical 0 i z ∈ launchPhysicalTube δ₁ R₁)
    (hw_an : ∀ q, AnalyticAt ℂ (fun ε => L.chartToPhysical ε i z q) 0)
    (hρX0 : 0 < ρX) (hη_c : 0 < η_c) (hη_c_le : η_c ≤ η_5b)
    (t : ℂ)
    (hMR_2 : ∀ᶠ (p : ℂ × P9Pt) in 𝓝 (0, generationFlatToPhysical z),
      let Y := fun ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
          F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
        (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
      storedMoser (Y p.1) i true p.2 ∈ k5Tube δ Rd ∧
        storedMoser (Y p.1) i false (storedMoser (Y p.1) i true p.2) = p.2)
    (hsz_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      storedMoser (Y_base ε) i true (L.chartToPhysical ε i z) ∈ k5Tube δ Rd ∧
      storedMoser (Y_base ε) i false (storedMoser (Y_base ε) i true (L.chartToPhysical ε i z)) = L.chartToPhysical ε i z)
    (hsz0 : storedMoser (Y_base 0) i true (L.chartToPhysical 0 i z) = z)
    (hsz_an : ∀ q, AnalyticAt ℂ (fun ε => storedMoser (Y_base ε) i true (L.chartToPhysical ε i z) q) 0)
    (hClk_eq_1 : ∀ ε ∈ ball (0 : ℂ) η_c, L.chartToPhysical ε i z ∈ launchPhysicalTube δ₁ R₁)
    (hai_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y_base ε) i (storedMoser (Y_base ε) i true (L.chartToPhysical ε i z))) 0)
    (hai0_ne : an20ChartUnit (Y_base 0) i (storedMoser (Y_base 0) i true (L.chartToPhysical 0 i z)) ≠ 0)
    (hs0_lt_δ : ‖p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 i z t‖ < δ₁ / 2)
    (hs_an_t : AnalyticAt ℂ (fun v : ℂ × ℂ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 i z v.2) (0, t))
    (hs_t_an : AnalyticAt ℂ (fun ε => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z t) 0)
    (htc_an_t : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      let Y := fun ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
          F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
        (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
      p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R p.1 i z p.2) (0, t))
    (hη_pt_an : AnalyticAt ℂ (fun ε => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
      canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z),
      p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z t)) 0)
    (hη_pt0 : γ (0, hitBase (P.physicalChart i) (L.chartToPhysical 0 i z),
      canonDir (fun x => F (0, x)) (P.physicalChart i) (L.chartToPhysical 0 i z),
      p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 i z t) =
      hitBase (P.physicalChart i) (L.chartToPhysical 0 i z) +
        p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 i z t • nullDir (P.physicalChart i) (hitDir (L.chartToPhysical 0 i z)))
    (hy0_r3_top : ‖hitBase (P.physicalChart i) (L.chartToPhysical 0 i z) +
        p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 i z t • nullDir (P.physicalChart i) (hitDir (L.chartToPhysical 0 i z))‖ < r / 3)
    (hI_joint : AnalyticAt ℂ (fun p : ℂ × MPt => I p)
      (0, E4 (0, γ (0, hitBase (P.physicalChart i) (L.chartToPhysical 0 i z),
        canonDir (fun x => F (0, x)) (P.physicalChart i) (L.chartToPhysical 0 i z),
        p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 i z t)))) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
    let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
      (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
      (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
        F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
      (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
    let O₀ : ℂ → K5Chart → K5Chart → Set P9Pt := fun ε l k =>
      hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart l) (P.physicalChart k)
    let φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
      hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let Q₀ : ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun ε =>
      skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let timeChange := p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R
    let angle := p59RehitAngle P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) L R
    let storedZ := fun ε l z' => storedMoser (Y ε) l true (L.chartToPhysical ε l z')
    let s_fn : ℂ → ℂ → ℂ := fun ε τ' => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ'
    let X_phys : ℂ → ℂ → MPt := fun ε τ' =>
      E4 (ε, γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), s_fn ε τ'))
    ∀ᶠ ε in 𝓝 (0 : ℂ),
      X_phys ε t = an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) ρX i (storedZ ε i z) (timeChange ε i z t) ∧
      deriv (fun τ' => X_phys ε τ') t = deriv (timeChange ε i z) t •
        deriv (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) ρX i (storedZ ε i z)) (timeChange ε i z t) ∧
      timeChange ε i z t ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y ε) i (storedZ ε i z)‖ * δ₁) ∧
      atlasCoord (launchConjugateTransition (Y ε) (φ₀ ε))
        (an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε))
          (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε)) (X_phys ε t) i.2 i.1 (angle ε i z t)) i = storedZ ε i z ∧
      ∀ v : MPt,
        metricPair (generationAuxMetric (Y ε) (g_off ε) (X_phys ε t)) (deriv (fun τ' => X_phys ε τ') t) v =
          deriv (timeChange ε i z) t *
            skyKod (launchConjugateTransition (Y ε) (φ₀ ε)) (fun _ z' => k5AlphaCLM z')
              (an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε))
                (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε))) (X_phys ε t) v i.2 i.1 (angle ε i z t) i := by
  intro D Y O₀ φ₀ Q₀ timeChange angle storedZ s_fn X_phys
  let c₀ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
    hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart (φ₀ ε)
  let normalized : ℂ → RayTuple K5Chart := fun ε =>
    (D.chart, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε), launchConjugateTransition (Y ε) (φ₀ ε),
      fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε),
      an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε)) (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε)),
      fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
  set c := P.physicalChart i
  set w₀ := L.chartToPhysical 0 i z
  set ζ₀ := hitDir w₀
  set y₀ := hitBase c w₀ + s_fn 0 t • nullDir c ζ₀

  have hs_small : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖s_fn ε t‖ < δ₁ / 2 :=
    Filter.mem_of_superset
      (hs_t_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hs0_lt_δ)))
      fun ε hε => mem_ball_zero_iff.mp hε
  have hMR_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 (L.chartToPhysical ε i z),
      storedMoser (Y ε) i true y ∈ D.chart i ∧ storedMoser (Y ε) i false (storedMoser (Y ε) i true y) = y := by
    have ht' : Tendsto (fun ε => (ε, L.chartToPhysical ε i z)) (𝓝 (0 : ℂ)) (𝓝 (0, generationFlatToPhysical z)) := by
      rw [← hw_phys0]; exact (continuousAt_id.prodMk (AnalyticAt.pi hw_an).continuousAt).tendsto
    have hnb := eventually_eventually_nhds.mpr hMR_2
    filter_upwards [ht'.eventually hnb] with ε hε
    exact (continuousAt_const.prodMk continuousAt_id).eventually hε
  have hMf_joint : AnalyticAt ℂ (fun p : ℂ × P9Pt => storedMoser (Y p.1) i false p.2) (0, z) :=
    AnalyticAt.pi fun q => c4_stored_an_moser hAn i false q (self_subset_thickening hm _ hz_D)
  have hMi_joint : AnalyticAt ℂ (fun p : ℂ × P9Pt => storedMoser (Y p.1) i true p.2) (0, w₀) :=
    AnalyticAt.pi fun q => c4_stored_an_moser hAn i true q (self_subset_thickening hm _ hw0_tube)
  have hXp_an : AnalyticAt ℂ (fun ε => X_phys ε t) 0 :=
    c4_slice_curve (hE4A (0, y₀) ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr (by linarith [hy0_r3_top])⟩)
      hη_pt_an hη_pt0
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_c), hsz_ev, hs_small, hMR_ev,
    c4_ev_an_tendsto hs_an_t (continuousAt_id.prodMk continuousAt_const).tendsto,
    c4_ev_an_tendsto htc_an_t (continuousAt_id.prodMk continuousAt_const).tendsto,
    hai_an.continuousAt.eventually_ne hai0_ne,
    c4_ev_an_tendsto hMf_joint
      ((continuousAt_id.prodMk (AnalyticAt.pi hsz_an).continuousAt).tendsto.mono_right (by rw [hsz0]; exact le_rfl)),
    c4_ev_an_tendsto hMi_joint (continuousAt_id.prodMk (AnalyticAt.pi hw_an).continuousAt).tendsto,
    c4_ev_an_tendsto hI_joint (continuousAt_id.prodMk hXp_an.continuousAt).tendsto]
    with ε hεc ⟨hsz_K, hsz_M⟩ hs_sm hMR_ε hs_aε htc_aε ha_ne hMf_p hMi_p hI_p
  have hε5 : ε ∈ ball (0 : ℂ) η_5b := ball_subset_ball hη_c_le hεc
  have hwtube := hClk_eq_1 ε hεc
  have hsz_M' : storedMoser (Y ε) i false (storedZ ε i z) = L.chartToPhysical ε i z := hsz_M
  have hsz_M_base : storedMoser (Y_base ε) i false (storedZ ε i z) = L.chartToPhysical ε i z := hsz_M
  have ha_ne_base : an20ChartUnit (Y_base ε) i (storedZ ε i z) ≠ 0 := ha_ne
  have ha_neY : an20ChartUnit (Y ε) i (storedZ ε i z) ≠ 0 := ha_ne
  have hrate_eq : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
      (fun x v u => γ (ε, x, v, u)) (Y_base ε) i (storedZ ε i z)) =
      fun s' => (Y ε (.density false) (storedEval (Y ε) false
        (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) s'))) ^ 2 := rfl
  have hΦ_ε : ∀ s ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s' => Y ε (.density false) (storedEval (Y ε) false
        (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) s'))) s ∧
      ‖Y ε (.density false) (storedEval (Y ε) false
        (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) s)) ^ 2 - 1‖ ≤ 1 / 2 := by
    intro s hs
    have heq : (fun s' => Y ε (.density false) (storedEval (Y ε) false
        (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) s'))) =
        fun s' => dens (ε, E4 (ε, γ (ε, hitBase c (L.chartToPhysical ε i z),
          canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z), s'))) := by
      funext s'; unfold an20PhysRay
      change Y_base ε (.density false) (storedEval (Y_base ε) false
        (γ (ε, hitBase c (storedMoser (Y ε) i false (storedZ ε i z)),
          canonDir (fun x => F (ε, x)) c (storedMoser (Y ε) i false (storedZ ε i z)), s'))) = _
      rw [hsz_M', (hEvEq ε hε5 _).2.1, (hEvEq ε hε5 _).2.2.1]
    have hpb := hPhysBounds i (ε, L.chartToPhysical ε i z) ⟨hε5, hwtube⟩ s (ball_subset_ball hρX_jac hs)
    exact ⟨by rw [heq]; exact hpb.2.2.2.1, by rw [congrFun heq s]; exact hpb.2.2.2.2⟩
  have hC1 := hClock1 (f := an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
      (fun x v u => γ (ε, x, v, u)) (Y_base ε) i (storedZ ε i z))) hρX0
    (fun s hs => (((hΦ_ε s hs).1.pow 2).congr (Filter.Eventually.of_forall fun _ => by simp only [Pi.pow_apply]; rfl)).differentiableAt.differentiableWithinAt)
    (fun s hs => (hΦ_ε s hs).2)
  have htc_ball : timeChange ε i z t ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y ε) i (storedZ ε i z)‖ * δ₁) := by
    have hbd := hC1.2.2.1 (s_fn ε t) (mem_ball_zero_iff.mpr (by linarith))
    rw [mem_ball_zero_iff]
    change ‖an20ChartUnit (Y ε) i (storedZ ε i z) *
      an20Clock1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v u => γ (ε, x, v, u)) (Y_base ε) i (storedZ ε i z))) (s_fn ε t)‖ < _
    rw [norm_mul]
    have ha_pos : 0 < ‖an20ChartUnit (Y ε) i (storedZ ε i z)‖ := norm_pos_iff.mpr ha_ne
    have h1 : ‖an20Clock1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v u => γ (ε, x, v, u)) (Y_base ε) i (storedZ ε i z))) (s_fn ε t)‖ < 2 * δ₁ := by linarith
    have := mul_lt_mul_of_pos_left h1 ha_pos
    linarith
  have hX_ev_τ : (fun τ' => X_phys ε τ') =ᶠ[𝓝 t] fun τ' =>
      an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) ρX i (storedZ ε i z) (timeChange ε i z τ') := by
    have hs_cont : ContinuousAt (s_fn ε) t :=
      (hs_aε.comp (f := fun τ' : ℂ => (ε, τ')) (analyticAt_const.prod analyticAt_id)).continuousAt
    filter_upwards [hs_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith : ‖s_fn ε t‖ < ρX / 3)))] with τ' hτ'
    have hinv := (hC1.2.2.2.2.2 (s_fn ε τ') hτ').2
    unfold X_phys an20Ray an18Ray an20PhysRay
    change E4 (ε, _) = storedEval (Y_base ε) false (γ (ε, hitBase c (storedMoser (Y_base ε) i false (storedZ ε i z)),
      canonDir (fun x => F (ε, x)) c (storedMoser (Y_base ε) i false (storedZ ε i z)),
      an20ClockInv1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v u => γ (ε, x, v, u)) (Y_base ε) i (storedZ ε i z))) ρX
        ((an20ChartUnit (Y_base ε) i (storedZ ε i z) *
          an20Clock1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
            (fun x v u => γ (ε, x, v, u)) (Y_base ε) i (storedZ ε i z))) (s_fn ε τ')) /
          an20ChartUnit (Y_base ε) i (storedZ ε i z))))
    rw [mul_div_cancel_left₀ _ ha_ne_base, hinv, (hEvEq ε hε5 _).2.1, hsz_M_base]
  have htc_diff : DifferentiableAt ℂ (timeChange ε i z) t :=
    (htc_aε.comp (f := fun τ' : ℂ => (ε, τ')) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hTC := hTimeClock (Φ := fun s => Y ε (.density false) (storedEval (Y ε) false
    (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) s)))
    ha_ne hδ₁ (by linarith) (fun s hs => (hΦ_ε s hs).1) (fun s hs => (hΦ_ε s hs).2)
  have hX_diff : DifferentiableAt ℂ (an20Ray P.physicalChart (fun x => F (ε, x))
      (fun x v u => γ (ε, x, v, u)) (Y ε) ρX i (storedZ ε i z)) (timeChange ε i z t) := by
    let τ_pt : ℂ := an32Time (fun s => Y ε (.density false) (storedEval (Y ε) false
      (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) s)))
      ρX (an20ChartUnit (Y ε) i (storedZ ε i z)) (timeChange ε i z t)
    have hT_d := (hTC.2.2.2.2.2.2.2.2.1 _ htc_ball).1.differentiableAt
    have hτ_b : τ_pt ∈ ball (0 : ℂ) (4 * δ₁) := hTC.2.2.2.2.2.1 htc_ball
    have hpb := hPhysBounds i (ε, L.chartToPhysical ε i z) ⟨hε5, hwtube⟩ τ_pt (ball_subset_ball (by linarith) hτ_b)
    have hcc := hcanonδ c hwtube
    have hk5 := (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 c _ (hitDir _) (hcc.1.trans_le hδ₁R) hcc.2.1 hcc.2.2
    have hΓ_d : DifferentiableAt ℂ (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z)) τ_pt := by
      show DifferentiableAt ℂ (fun s => γ (ε, hitBase c (storedMoser (Y_base ε) i false (storedZ ε i z)),
        canonDir (fun x => F (ε, x)) c (storedMoser (Y_base ε) i false (storedZ ε i z)), s)) _
      rw [hsz_M_base]
      exact (c4_comp (hγA _ ⟨hε5, hcc.1.trans_le hδ₁R, hk5, (mem_ball_zero_iff.mp hτ_b).trans_le (by linarith)⟩)
        (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))) rfl).differentiableAt
    have hE_d : DifferentiableAt ℂ (storedEval (Y ε) false)
        (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) τ_pt) := by
      have h1 : storedEval (Y ε) false = fun y => E4 (ε, y) := funext fun y => (hEvEq ε hε5 y).2.1
      rw [h1]
      have hpt_E : an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) τ_pt ∈ ball (0 : MPt) ρE := by
        show γ (ε, hitBase c (storedMoser (Y_base ε) i false (storedZ ε i z)),
          canonDir (fun x => F (ε, x)) c (storedMoser (Y_base ε) i false (storedZ ε i z)), τ_pt) ∈ ball (0 : MPt) ρE
        rw [hsz_M_base]; exact mem_ball_zero_iff.mpr hpb.2.1
      exact (c4_comp (hE4A _ ⟨hε5, hpt_E⟩) (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hcomp := hE_d.comp (timeChange ε i z t) (hΓ_d.comp (timeChange ε i z t) hT_d)
    exact hcomp
  have hderiv_chain : deriv (fun τ' => X_phys ε τ') t = deriv (timeChange ε i z) t •
      deriv (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) ρX i (storedZ ε i z)) (timeChange ε i z t) := by
    rw [hX_ev_τ.deriv_eq]; exact HasDerivAt.deriv (HasDerivAt.scomp t hX_diff.hasDerivAt htc_diff.hasDerivAt)
  have hτ_eq_s : an32Time (fun s => Y ε (.density false) (storedEval (Y ε) false
      (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) s)))
      ρX (an20ChartUnit (Y ε) i (storedZ ε i z)) (timeChange ε i z t) = s_fn ε t := by
    show an20ClockInv1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v u => γ (ε, x, v, u)) (Y_base ε) i (storedZ ε i z)))
      ρX ((an20ChartUnit (Y_base ε) i (storedZ ε i z) *
        an20Clock1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
          (fun x v u => γ (ε, x, v, u)) (Y_base ε) i (storedZ ε i z))) (s_fn ε t)) /
        an20ChartUnit (Y_base ε) i (storedZ ε i z)) = s_fn ε t
    rw [mul_div_cancel_left₀ _ ha_ne_base]
    exact (hC1.2.2.2.2.2 (s_fn ε t) (mem_ball_zero_iff.mpr (by linarith))).2
  have hMf_a : AnalyticAt ℂ (storedMoser (Y ε) i false) (storedZ ε i z) :=
    hMf_p.comp_of_eq (analyticAt_const.prod analyticAt_id) (Prod.ext rfl (funext fun _ => rfl))
  have hMi_a : AnalyticAt ℂ (storedMoser (Y ε) i true) (storedMoser (Y ε) i false (storedZ ε i z)) := by
    rw [hsz_M']; exact hMi_p.comp_of_eq (analyticAt_const.prod analyticAt_id) (Prod.ext rfl (funext fun _ => rfl))
  have hX_t : X_phys ε t = an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u))
      (Y ε) ρX i (storedZ ε i z) (timeChange ε i z t) := hX_ev_τ.self_of_nhds
  have hIdAt : DifferentiableAt ℂ (storedEval (Y ε) true)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) ρX i (storedZ ε i z) (timeChange ε i z t)) := by
    have h1 : storedEval (Y ε) true = fun x => I (ε, x) := funext fun x => (hEvEq ε hε5 x).1
    rw [h1, ← hX_t]
    exact (c4_comp hI_p (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have hEvA_ε : ∀ y ∈ ball (0 : MPt) ρE, DifferentiableAt ℂ (storedEval (Y ε) false) y ∧
      storedEval (Y ε) true (storedEval (Y ε) false y) = y := fun y hy => by
    have h1 : storedEval (Y ε) false = fun x => E4 (ε, x) := funext fun x => (hEvEq ε hε5 x).2.1
    have h2 : storedEval (Y ε) true = fun x => I (ε, x) := funext fun x => (hEvEq ε hε5 x).1
    rw [h1, h2]
    exact ⟨(c4_comp (hE4A (ε, y) ⟨hε5, hy⟩) (analyticAt_const.prod analyticAt_id) rfl).differentiableAt,
      (hE4Inv ε hε5 y hy).1⟩
  have hσne_ε : ∀ x ∈ ball (0 : MPt) ρE, Y ε (.density false) x ≠ 0 := fun x hx h0 => by
    have h1 := (hE4Inv ε hε5 x hx).2.2.2
    change Y_base ε (.density false) x = 0 at h0
    rw [(hEvEq ε hε5 x).2.2.1] at h0; rw [h0] at h1; norm_num at h1
  have hPres_ε : IsPrescribedMoser P (hilbertForm (g_off ε) (fun x => F (ε, x)) P.physicalChart) D (Y ε) := by
    have h := (hPtAll ε hε5).1
    simpa only [generationPhysicalRay, generationRayTupleWithFrame, generationRayForms, hLmet, hAfr] using h
  have hPush_ε : IsPushedForwardSkies D (Y ε)
      (generationRayTupleWithFrame P (ε * Λ) (g_off ε) (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u))
        (A.parallelTractor ε) R_hit T_hit) (normalized ε) := by
    have h := (hPtAll ε hε5).2
    simpa only [generationPhysicalRay, hLmet, hAfr, hAgeo, hAch, hAtm] using h
  have hsky_eq := skyHitMod.1
    hP (hHitAt ε hε5).1 (hHitAt ε hε5).2 (fun _ => rfl) hPres_ε hPush_ε hEvA_ε hσne_ε
    (fun l y hy => (hThk ε hε5 l y (self_subset_thickening hm _ hy)).2.1) hcanonδ hδ₁ (by linarith)
    hδ₁R hR₁65 h18R (by linarith) h5076T (fun y hy => by
      change ‖storedEval (Y_base ε) false y‖ ≤ 2 * ‖y‖
      rw [(hEvEq ε hε5 y).2.1]; exact (hE4Inv ε hε5 y hy).2.2.1) (by linarith)
    hsz_K hMf_a hMi_a (by change ∀ᶠ y in 𝓝 (storedMoser (Y_base ε) i false (storedZ ε i z)), _; rw [hsz_M_base]; exact hMR_ε)
    hΦ_ε htc_ball hIdAt
  have hang_eq : -an49Lab (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (P.physicalChart i)
      (storedMoser (Y ε) i false (storedZ ε i z))
      (an32Time (fun s => Y ε (.density false) (storedEval (Y ε) false
        (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) (Y ε) i (storedZ ε i z) s)))
        ρX (an20ChartUnit (Y ε) i (storedZ ε i z)) (timeChange ε i z t)) = angle ε i z t := by
    rw [hτ_eq_s]; change -an49Lab _ _ _ (storedMoser (Y_base ε) i false (storedZ ε i z)) _ = _; rw [hsz_M_base]; rfl
  refine ⟨hX_t, hderiv_chain, htc_ball, ?_, fun v => ?_⟩
  · rw [hX_t, ← hang_eq]; exact hsky_eq.1
  · rw [hderiv_chain, hX_t, ← hang_eq]
    have h1 := hsky_eq.2 v
    unfold metricPair at h1 ⊢
    rw [smul_dotProduct, smul_eq_mul]
    exact congrArg (_ * ·) h1


private theorem c4_single_chart_aux_ray_transfer
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {t : ℂ}
    {M_aux : ℂ × MPt → Matrix Index Index ℂ}
    {np xp : ℂ → ℂ → MPt} {dt : ℂ → ℂ} {skyFn : ℂ → MPt → ℂ} {Ψ : ℂ × MPt → P9Pt}
    (v : MPt)
    (hnp0 : np 0 t = xp 0 t)
    (hnp_2an : AnalyticAt ℂ (fun p : ℂ × ℂ => np p.1 p.2) (0, t))
    (hxp_2an : AnalyticAt ℂ (fun p : ℂ × ℂ => xp p.1 p.2) (0, t))
    (hnp_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => np ε t a) 0)
    (hxp_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => xp ε t a) 0)
    (hdt_an : AnalyticAt ℂ dt 0)
    (hAux_an : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => M_aux p a b) (0, xp 0 t))
    (hΨ_an : AnalyticAt ℂ Ψ (0, xp 0 t))
    (hSky_ev : ∀ᶠ p : ℂ × MPt in 𝓝 (0, xp 0 t),
      skyFn p.1 p.2 = k5AlphaCLM (Ψ p) (fderiv ℂ (fun x' => Ψ (p.1, x')) p.2 v))
    (hPos : ∀ a : Index, jetTrunc N (fun ε => np ε t a) = jetTrunc N (fun ε => xp ε t a))
    (hVel : ∀ a : Index, jetTrunc N (fun ε => deriv (np ε) t a) = jetTrunc N (fun ε => deriv (xp ε) t a))
    (hXeq : ∀ᶠ ε in 𝓝 (0 : ℂ), metricPair (M_aux (ε, xp ε t)) (deriv (xp ε) t) v = dt ε * skyFn ε (xp ε t)) :
    jetTrunc N (fun ε => metricPair (M_aux (ε, np ε t)) (deriv (np ε) t) v) =
      jetTrunc N (fun ε => dt ε * skyFn ε (np ε t)) := by
  have hSky_an : AnalyticAt ℂ (fun p : ℂ × MPt => k5AlphaCLM (Ψ p) (fderiv ℂ (fun x' => Ψ (p.1, x')) p.2 v)) (0, xp 0 t) := by
    have hdΨ := c4_partial_snd_analyticAt hΨ_an v
    show AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun x' => Ψ (p.1, x')) p.2 v 0 +
      Ψ p 2 * fderiv ℂ (fun x' => Ψ (p.1, x')) p.2 v 1 +
      Ψ p 3 * fderiv ℂ (fun x' => Ψ (p.1, x')) p.2 v 4) (0, xp 0 t)
    exact ((c4_proj_comp (0 : Fin 5) hdΨ).fun_add ((c4_proj_comp (2 : Fin 5) hΨ_an).fun_mul (c4_proj_comp (1 : Fin 5) hdΨ))).fun_add
      ((c4_proj_comp (3 : Fin 5) hΨ_an).fun_mul (c4_proj_comp (4 : Fin 5) hdΨ))
  have hnp_vel_an : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (np ε) t a) 0 := fun a => by
    have hd := c4_slice_eps (jetCalc.2.1.2.1 (c4_proj_comp a hnp_2an))
    refine hd.congr ?_
    filter_upwards [c4_ev_an_tendsto hnp_2an (continuousAt_id.prodMk continuousAt_const).tendsto] with ε hε
    have hdiff : DifferentiableAt ℂ (np ε) t := (hε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
  have hxp_vel_an : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (xp ε) t a) 0 := fun a => by
    have hd := c4_slice_eps (jetCalc.2.1.2.1 (c4_proj_comp a hxp_2an))
    refine hd.congr ?_
    filter_upwards [c4_ev_an_tendsto hxp_2an (continuousAt_id.prodMk continuousAt_const).tendsto] with ε hε
    have hdiff : DifferentiableAt ℂ (xp ε) t := (hε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
  have hLHS_eq : jetTrunc N (fun ε => metricPair (M_aux (ε, np ε t)) (deriv (np ε) t) v) =
      jetTrunc N (fun ε => metricPair (M_aux (ε, xp ε t)) (deriv (xp ε) t) v) := by
    have hmp : ∀ (M' : ℂ → Matrix Index Index ℂ) (u : ℂ → MPt),
        (fun ε => metricPair (M' ε) (u ε) v) = fun ε => ∑ a : Index, ∑ b : Index, M' ε a b * (u ε a * v b) :=
      fun M' u => funext fun ε => by
        unfold metricPair Matrix.mulVec dotProduct
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hmp, hmp]
    have hAL : ∀ a b, AnalyticAt ℂ (fun ε => M_aux (ε, np ε t) a b) 0 :=
      fun a b => c4_slice_curve (hAux_an a b) (AnalyticAt.pi hnp_eps) hnp0
    have hAR : ∀ a b, AnalyticAt ℂ (fun ε => M_aux (ε, xp ε t) a b) 0 :=
      fun a b => c4_slice_curve (hAux_an a b) (AnalyticAt.pi hxp_eps) rfl
    rw [c4_jt_sum jetCalc N Finset.univ _ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (hAL a b).fun_mul ((hnp_vel_an a).fun_mul analyticAt_const),
        c4_jt_sum jetCalc N Finset.univ _ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (hAR a b).fun_mul ((hxp_vel_an a).fun_mul analyticAt_const)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [c4_jt_sum jetCalc N Finset.univ _ fun b _ => (hAL a b).fun_mul ((hnp_vel_an a).fun_mul analyticAt_const),
        c4_jt_sum jetCalc N Finset.univ _ fun b _ => (hAR a b).fun_mul ((hxp_vel_an a).fun_mul analyticAt_const)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [c4_jt_mul jetCalc N (hAL a b) ((hnp_vel_an a).fun_mul analyticAt_const),
        c4_jt_mul jetCalc N (hAR a b) ((hxp_vel_an a).fun_mul analyticAt_const),
        c4_jt_mul jetCalc N (hnp_vel_an a) analyticAt_const,
        c4_jt_mul jetCalc N (hxp_vel_an a) analyticAt_const,
        c4_comp_congr compCong N (fun p : ℂ × MPt => M_aux p a b) (fun ε => np ε t) (fun ε => xp ε t)
          (xp 0 t) hnp0 hnp_eps hxp_eps (hAux_an a b) hPos,
        hVel a]
  have hRHS_eq : jetTrunc N (fun ε => dt ε * skyFn ε (np ε t)) =
      jetTrunc N (fun ε => dt ε * skyFn ε (xp ε t)) := by
    have hSL_ev : (fun ε => skyFn ε (np ε t)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => k5AlphaCLM (Ψ (ε, np ε t)) (fderiv ℂ (fun x' => Ψ (ε, x')) (np ε t) v) := by
      have ht' : Tendsto (fun ε => (ε, np ε t)) (𝓝 (0 : ℂ)) (𝓝 (0, xp 0 t)) := by
        rw [← hnp0]; exact (continuousAt_id.prodMk (AnalyticAt.pi hnp_eps).continuousAt).tendsto
      exact ht'.eventually hSky_ev
    have hSR_ev : (fun ε => skyFn ε (xp ε t)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => k5AlphaCLM (Ψ (ε, xp ε t)) (fderiv ℂ (fun x' => Ψ (ε, x')) (xp ε t) v) :=
      ((continuousAt_id.prodMk (AnalyticAt.pi hxp_eps).continuousAt).tendsto).eventually hSky_ev
    have hSL_an : AnalyticAt ℂ (fun ε => k5AlphaCLM (Ψ (ε, np ε t)) (fderiv ℂ (fun x' => Ψ (ε, x')) (np ε t) v)) 0 :=
      c4_slice_curve hSky_an (AnalyticAt.pi hnp_eps) hnp0
    have hSR_an : AnalyticAt ℂ (fun ε => k5AlphaCLM (Ψ (ε, xp ε t)) (fderiv ℂ (fun x' => Ψ (ε, x')) (xp ε t) v)) 0 :=
      c4_slice_curve hSky_an (AnalyticAt.pi hxp_eps) rfl
    rw [c4_jt_congr jetCalc N (hSL_ev.mono fun ε hε => congrArg (dt ε * ·) hε),
        c4_jt_congr jetCalc N (hSR_ev.mono fun ε hε => congrArg (dt ε * ·) hε),
        c4_jt_mul jetCalc N hdt_an hSL_an, c4_jt_mul jetCalc N hdt_an hSR_an,
        c4_comp_congr compCong N (fun p : ℂ × MPt => k5AlphaCLM (Ψ p) (fderiv ℂ (fun x' => Ψ (p.1, x')) p.2 v))
          (fun ε => np ε t) (fun ε => xp ε t) (xp 0 t) hnp0 hnp_eps hxp_eps hSky_an hPos]
  rw [hLHS_eq, hRHS_eq]
  exact c4_jt_congr jetCalc N hXeq


private theorem c4_auxMetric_analyticAt
    {η_5b ρ₀ : ℝ} (hη_5b : 0 < η_5b)
    {Y : ℂ → StoredRayTuple ℂ} {g_off : ℂ → MetricField} {I : ℂ × MPt → MPt}
    {x₀ y₀ : MPt} (hy₀_ρ : ‖y₀‖ < ρ₀)
    (hI_joint : AnalyticAt ℂ I (0, x₀)) (hI0_eq : I (0, x₀) = y₀)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × MPt => g_off v.1 v.2 a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (hd_an : AnalyticAt ℂ (fun p : ℂ × MPt => Y p.1 (.density false) p.2) (0, x₀))
    (hI_ev : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y : MPt, storedEval (Y ε) true y = I (ε, y)) :
    ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => generationAuxMetric (Y p.1) (g_off p.1) p.2 a b) (0, x₀) := by
  intro a b
  have hDI : ∀ c' d', AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun y => I (p.1, y)) p.2 (Pi.single d' 1) c') (0, x₀) :=
    fun c' d' => c4_proj_comp c' (c4_partial_snd_analyticAt hI_joint (Pi.single d' 1))
  have hgI : ∀ c' d', AnalyticAt ℂ (fun p : ℂ × MPt => g_off p.1 (I p) c' d') (0, x₀) := fun c' d' =>
    (hgA c' d' (0, y₀) ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr hy₀_ρ⟩).comp_of_eq
      (analyticAt_fst.prod hI_joint) (Prod.ext rfl hI0_eq)
  have hd2_an : AnalyticAt ℂ (fun p : ℂ × MPt => Y p.1 (.density false) p.2 ^ 2) (0, x₀) :=
    (hd_an.fun_mul hd_an).congr (Filter.Eventually.of_forall fun p => (sq _).symm)
  have hprod : AnalyticAt ℂ (fun p : ℂ × MPt => Y p.1 (.density false) p.2 ^ 2 * ∑ c' : Index, ∑ d' : Index,
      fderiv ℂ (fun y => I (p.1, y)) p.2 (Pi.single a 1) c' * g_off p.1 (I p) c' d' *
        fderiv ℂ (fun y => I (p.1, y)) p.2 (Pi.single b 1) d') (0, x₀) :=
    hd2_an.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d' _ => ((hDI c' a).fun_mul (hgI c' d')).fun_mul (hDI d' b))
  refine hprod.congr ?_
  filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hη_5b)] with p hp
  have hIeq : storedEval (Y p.1) true = fun y => I (p.1, y) := funext fun y => hI_ev p.1 hp y
  unfold generationAuxMetric ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
  rw [hIeq]; congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
    Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem c4_vel_np_transfer
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {η_5b : ℝ} (hη_5b : 0 < η_5b) {t : ℂ} {y₀ : MPt}
    {E4 : ℂ × MPt → MPt} {np xp : ℂ → ℂ → MPt} {A_curve : ℂ → ℂ → MPt} {η_phys : ℂ → ℂ → MPt}
    {s_fn : ℂ → ℂ → ℂ}
    (hE4_y0 : AnalyticAt ℂ E4 (0, y₀))
    (hA_t_an : AnalyticAt ℂ (fun p : ℂ × ℂ => A_curve p.1 p.2) (0, t))
    (hA_pos_an : ∀ a : Index, AnalyticAt ℂ (fun ε => A_curve ε t a) 0)
    (hA_vel_an : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (A_curve ε) t a) 0)
    (hA0_eq : A_curve 0 t = y₀)
    (hs_t_an : AnalyticAt ℂ (fun p : ℂ × ℂ => s_fn p.1 p.2) (0, t))
    (hs0_an : AnalyticAt ℂ (fun ε => s_fn ε t) 0)
    (hs_d_an : AnalyticAt ℂ (fun ε => deriv (s_fn ε) t) 0)
    (hη_phys_an : AnalyticAt ℂ (fun p : ℂ × ℂ => η_phys p.1 p.2) (0, s_fn 0 t))
    (hη_pt_an : AnalyticAt ℂ (fun ε => η_phys ε (s_fn ε t)) 0)
    (hη_pt0 : η_phys 0 (s_fn 0 t) = y₀)
    (hη_vel_an : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (η_phys ε) (s_fn ε t) a) 0)
    (hnp_ev : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ τ', np ε τ' = E4 (ε, A_curve ε τ'))
    (hxp_def : ∀ ε τ', xp ε τ' = E4 (ε, η_phys ε (s_fn ε τ')))
    (hPush_pt : ∀ b : Index,
      jetTrunc N (fun ε => A_curve ε t b) = jetTrunc N (fun ε => η_phys ε (s_fn ε t) b) ∧
      jetTrunc N (fun ε => deriv (A_curve ε) t b) = jetTrunc N (fun ε => deriv (s_fn ε) t * deriv (η_phys ε) (s_fn ε t) b)) :
    ∀ a : Index,
      jetTrunc N (fun ε => deriv (np ε) t a) = jetTrunc N (fun ε => deriv (xp ε) t a) := fun a => by
  have hJ_an : ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun y => E4 (p.1, y) a) p.2 (Pi.single b 1)) (0, y₀) :=
    fun b => c4_partial_snd_analyticAt (c4_proj_comp a hE4_y0) (Pi.single b 1)
  have hLHS_ev : (fun ε => deriv (np ε) t a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ b : Index, fderiv ℂ (fun y => E4 (ε, y) a) (A_curve ε t) (Pi.single b 1) * deriv (A_curve ε) t b := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_5b),
      c4_ev_an_tendsto hA_t_an (continuousAt_id.prodMk continuousAt_const).tendsto,
      c4_ev_an_tendsto hE4_y0
        ((continuousAt_id.prodMk (AnalyticAt.pi hA_pos_an).continuousAt).tendsto.mono_right (by rw [hA0_eq]; exact le_rfl))]
      with ε hε hA_ε hE4_ε
    have hnp_fn : np ε = fun τ' => E4 (ε, A_curve ε τ') := funext (hnp_ev ε hε)
    rw [hnp_fn]
    have hd1 : DifferentiableAt ℂ (A_curve ε) t := (hA_ε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun y => E4 (ε, y)) (A_curve ε t) :=
      (hE4_ε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hd2a : DifferentiableAt ℂ (fun y => E4 (ε, y) a) (A_curve ε t) :=
      (c4_proj_comp a (hE4_ε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).differentiableAt
    have hcha := (hd2a.hasFDerivAt.comp_hasDerivAt t hd1.hasDerivAt).deriv
    have hproj := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt t
      (hd2.comp t hd1).hasDerivAt).deriv
    have hstep : deriv (fun τ' => E4 (ε, A_curve ε τ')) t a = deriv (fun τ' => E4 (ε, A_curve ε τ') a) t := hproj.symm
    rw [hstep, show (fun τ' => E4 (ε, A_curve ε τ') a) = (fun y => E4 (ε, y) a) ∘ A_curve ε from rfl, hcha]
    have hsplit : deriv (A_curve ε) t = ∑ b : Index, deriv (A_curve ε) t b • Pi.single b 1 := by
      funext b'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hsplit, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hRHS_ev : (fun ε => deriv (xp ε) t a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ b : Index, fderiv ℂ (fun y => E4 (ε, y) a) (η_phys ε (s_fn ε t)) (Pi.single b 1) *
        (deriv (s_fn ε) t * deriv (η_phys ε) (s_fn ε t) b) := by
    filter_upwards [c4_ev_an_tendsto hs_t_an (continuousAt_id.prodMk continuousAt_const).tendsto,
      c4_ev_an_tendsto hη_phys_an (continuousAt_id.prodMk hs0_an.continuousAt).tendsto,
      c4_ev_an_tendsto hE4_y0
        ((continuousAt_id.prodMk hη_pt_an.continuousAt).tendsto.mono_right (by rw [hη_pt0]; exact le_rfl))]
      with ε hs_ε hη_ε hE4_ε
    have hxp_fn : xp ε = fun τ' => E4 (ε, η_phys ε (s_fn ε τ')) := funext (hxp_def ε)
    rw [hxp_fn]
    have hds : DifferentiableAt ℂ (s_fn ε) t := (hs_ε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hdη : DifferentiableAt ℂ (η_phys ε) (s_fn ε t) := (hη_ε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hd1 : HasDerivAt (fun τ' => η_phys ε (s_fn ε τ')) (deriv (s_fn ε) t • deriv (η_phys ε) (s_fn ε t)) t :=
      HasDerivAt.scomp t hdη.hasDerivAt hds.hasDerivAt
    have hd2a : DifferentiableAt ℂ (fun y => E4 (ε, y) a) (η_phys ε (s_fn ε t)) :=
      (c4_proj_comp a (hE4_ε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun y => E4 (ε, y)) (η_phys ε (s_fn ε t)) :=
      (hE4_ε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hcha := (hd2a.hasFDerivAt.comp_hasDerivAt t hd1).deriv
    have hfull := (hd2.hasFDerivAt.comp_hasDerivAt t hd1).deriv
    have hcomp := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt t
      (hd2.hasFDerivAt.comp_hasDerivAt t hd1)).deriv
    have hstep : deriv (fun τ' => E4 (ε, η_phys ε (s_fn ε τ'))) t a = deriv (fun τ' => E4 (ε, η_phys ε (s_fn ε τ')) a) t :=
      (congrFun hfull a).trans hcomp.symm
    rw [hstep, show (fun τ' => E4 (ε, η_phys ε (s_fn ε τ')) a) = (fun y => E4 (ε, y) a) ∘ fun τ' => η_phys ε (s_fn ε τ') from rfl, hcha]
    have hsplit : deriv (s_fn ε) t • deriv (η_phys ε) (s_fn ε t) =
        ∑ b : Index, (deriv (s_fn ε) t * deriv (η_phys ε) (s_fn ε t) b) • Pi.single b 1 := by
      funext b'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hsplit, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [c4_jt_congr jetCalc N hLHS_ev, c4_jt_congr jetCalc N hRHS_ev]
  have hJL_an : ∀ b, AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => E4 (ε, y) a) (A_curve ε t) (Pi.single b 1)) 0 := fun b =>
    c4_slice_curve (hJ_an b) (AnalyticAt.pi hA_pos_an) hA0_eq
  have hJR_an : ∀ b, AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => E4 (ε, y) a) (η_phys ε (s_fn ε t)) (Pi.single b 1)) 0 := fun b =>
    c4_slice_curve (hJ_an b) hη_pt_an hη_pt0
  rw [c4_jt_sum jetCalc N Finset.univ _ fun b _ => (hJL_an b).fun_mul (hA_vel_an b),
      c4_jt_sum jetCalc N Finset.univ _ fun b _ => (hJR_an b).fun_mul (hs_d_an.fun_mul (hη_vel_an b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [c4_jt_mul jetCalc N (hJL_an b) (hA_vel_an b),
      c4_jt_mul jetCalc N (hJR_an b) (hs_d_an.fun_mul (hη_vel_an b)),
      c4_comp_congr compCong N (fun p : ℂ × MPt => fderiv ℂ (fun y => E4 (p.1, y) a) p.2 (Pi.single b 1))
        (fun ε => A_curve ε t) (fun ε => η_phys ε (s_fn ε t)) y₀ hA0_eq hA_pos_an (fun d => c4_proj_comp d hη_pt_an)
        (hJ_an b) (fun d => (hPush_pt d).1),
      (hPush_pt b).2]

private theorem c4_single_chart_point_clause
    (skyHitMod : T_5_9_rehit_sky_hit_v1)
    (hitAtlas : T_4_2_hit_atlas_core)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hClock1 : T_6_2_an20_clock1) (hTimeClock : T_6_2_an32_time_clock)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {N : ℕ} {Λ : ℂ} {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac ρE ρ_ray ρ_u η_c : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {I E4 : ℂ × MPt → MPt} {dens : ℂ × MPt → ℂ} {M : K5Chart → ℂ × P9Pt → P9Pt}
    {F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (hη_5b : 0 < η_5b) (hR_hit : 0 < R_hit) (h3RT : 3 * R_hit ≤ T_hit) (hRρ : R_hit < ρ₀)
    (hrE : r ≤ ρE / 100) (hm : 0 < m)
    (hδ₁ : 0 < δ₁) (hR₁65 : R₁ ≤ 65 / 64) (hρ_jacT : ρ_jac ≤ T_hit)
    (hρX_eq : ρX = 600 * δ₁) (hρX_jac : ρX ≤ ρ_jac) (hδ₁R : δ₁ ≤ R_hit)
    (h18R : 18 * δ₁ < R_hit / 5) (h600T : 600 * δ₁ < T_hit) (h5076T : 5076 * δ₁ ≤ T_hit) (h5084E : 5084 * δ₁ < ρE)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀))
    (htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit, γ (0, x, v, t) = x + t • v)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
        (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart))
    (hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hE4Inv : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE,
      I (ε, E4 (ε, y)) = y ∧ E4 (ε, I (ε, y)) = y ∧ ‖E4 (ε, y)‖ ≤ 2 * ‖y‖ ∧ ‖dens (ε, y) ^ 2 - 1‖ < 1 / 2)
    (hLraw : L.toRawSourceOpticalLift = R.lift) (hLmet : L.metric = g_off) (hLtn : L.toNormal = toNormal)
    (hAch : A.chartRadius = R_hit) (hAtm : A.timeRadius = T_hit)
    (hAfr : A.frame = fun ε x => F (ε, x)) (hAgeo : A.geodesic = fun ε x v t => γ (ε, x, v, t))
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (hPhysBounds : ∀ i, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρ₀ ∧
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρE ∧
        ‖E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))‖ < ρE ∧
        AnalyticAt ℂ (fun s => dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, s)))) t ∧
        ‖dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2)
    (hThk : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base ε) i false z = M i (ε, z) ∧
      storedMoser (Y_base ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base ε (.moserMultiplier i false) z ≠ 0 ∧
      Y_base ε (.moserMultiplier i false) z * Y_base ε (.moserMultiplier i true) z = 1)
    (hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) true x = I (ε, x) ∧ storedEval (Y_base ε) false x = E4 (ε, x) ∧
      Y_base ε (.density false) x = dens (ε, x) ∧ Y_base ε (.density true) x = (dens (ε, x))⁻¹)
    (hPtAll : ∀ ε ∈ ball (0 : ℂ) η_5b,
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
      let Y := an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)
      let O₀ := fun i j => hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
      let φ₀ := hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let c₀ := hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart φ₀
      let Q₀ := skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let normalized : RayTuple K5Chart :=
        (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀,
          fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier Y φ₀ c₀,
          an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀),
          fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D Y ∧
      IsPushedForwardSkies D Y (generationPhysicalRay P Λ L A ε) normalized)
    (i : K5Chart) {z : P9Pt} (hz_D : z ∈ k5Tube δ Rd)
    (hF_z : ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, z, t)) ∧
        R.lift.rayPoint 0 i z t = ft2RayPoint i z t) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2 q) (0, z)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      L.physicalHitTime 0 i z = 0 ∧
      L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      L.affineSlope 0 i z = generationHilbertFrameSign i)
    (hP_z : ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ < r / 4 ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ
        R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧
        s 0 t ∈ ball (0 : ℂ) T_hit ∧
        AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
              canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (fun u => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
                canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), u))
                (s ε t) a))
    (hw_phys0 : L.chartToPhysical 0 i z = generationFlatToPhysical z)
    (hw0_tube : L.chartToPhysical 0 i z ∈ launchPhysicalTube δ₁ R₁)
    (hw_an : ∀ q, AnalyticAt ℂ (fun ε => L.chartToPhysical ε i z q) 0)
    (hρX0 : 0 < ρX) (hη_c : 0 < η_c) (hη_c_le : η_c ≤ η_5b)
    (hρu_ray : ρ_u ≤ ρ_ray) (hρu_δ : ρ_u ≤ δ₁ / 10)
    (hMR_2 : ∀ᶠ (p : ℂ × P9Pt) in 𝓝 (0, generationFlatToPhysical z),
      let Y := fun ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
          F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
        (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
      storedMoser (Y p.1) i true p.2 ∈ k5Tube δ Rd ∧
        storedMoser (Y p.1) i false (storedMoser (Y p.1) i true p.2) = p.2)
    (hsz_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      storedMoser (Y_base ε) i true (L.chartToPhysical ε i z) ∈ k5Tube δ Rd ∧
      storedMoser (Y_base ε) i false (storedMoser (Y_base ε) i true (L.chartToPhysical ε i z)) = L.chartToPhysical ε i z)
    (hsz0 : storedMoser (Y_base 0) i true (L.chartToPhysical 0 i z) = z)
    (hsz_an : ∀ q, AnalyticAt ℂ (fun ε => storedMoser (Y_base ε) i true (L.chartToPhysical ε i z) q) 0)
    (hClk_eq_1 : ∀ ε ∈ ball (0 : ℂ) η_c, L.chartToPhysical ε i z ∈ launchPhysicalTube δ₁ R₁)
    (hs0_eq : ∀ t ∈ ball (0 : ℂ) ρ_ray, p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 i z t = generationHilbertFrameSign i * t)
    (hai_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y_base ε) i (storedMoser (Y_base ε) i true (L.chartToPhysical ε i z))) 0)
    (hai0_ne : an20ChartUnit (Y_base 0) i (storedMoser (Y_base 0) i true (L.chartToPhysical 0 i z)) ≠ 0)
    (htc_an : ∀ t ∈ ball (0 : ℂ) ρ_u, AnalyticAt ℂ (fun p : ℂ × ℂ =>
      let Y := fun ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
          F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
        (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
      p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R p.1 i z p.2) (0, t))
    (hnp_an : ∀ t ∈ ball (0 : ℂ) ρ_u,
      AnalyticAt ℂ (fun p : ℂ × ℂ => storedEval (Y_base p.1) false (L.toNormal p.1 (L.rayPoint p.1 i z p.2))) (0, t) ∧
      ‖toNormal 0 (R.lift.rayPoint 0 i z t)‖ < r / 3 ∧
      ‖storedEval (Y_base 0) false (L.toNormal 0 (L.rayPoint 0 i z t))‖ < r)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) ρ_u) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
    let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
      (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
      (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
        F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
      (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
    let O₀ : ℂ → K5Chart → K5Chart → Set P9Pt := fun ε l k =>
      hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart l) (P.physicalChart k)
    let φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
      hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let c₀ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
      hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart (φ₀ ε)
    let Q₀ : ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun ε =>
      skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let normalized : ℂ → RayTuple K5Chart := fun ε =>
      (D.chart, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε), launchConjugateTransition (Y ε) (φ₀ ε),
        fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε),
        an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε)) (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε)),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
    let timeChange := p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R
    let angle := p59RehitAngle P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) L R
    let storedZ := fun ε l z' => storedMoser (Y ε) l true (L.chartToPhysical ε l z')
    let normalizedPoint := fun ε l z' t => storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε l z' t))
    (∀ q : Fin 5, jetTrunc N (fun ε => match normalized ε with
      | (_, _, φ, _, _, Q, _, _, _, _, _) =>
        atlasCoord φ (Q (normalizedPoint ε i z t) i.2 i.1 (angle ε i z t)) i q) =
      jetTrunc N (fun ε => storedZ ε i z q)) ∧
    ∀ v : MPt,
      jetTrunc N (fun ε => metricPair (generationAuxMetric (Y ε) (L.metric ε) (normalizedPoint ε i z t))
        (deriv (normalizedPoint ε i z) t) v) =
      jetTrunc N (fun ε => match normalized ε with
        | (_, _, φ, α, _, Q, _, _, _, _, _) =>
          deriv (timeChange ε i z) t *
            skyKod φ α Q (normalizedPoint ε i z t) v i.2 i.1 (angle ε i z t) i) := by
  intro D Y O₀ φ₀ c₀ Q₀ normalized timeChange angle storedZ normalizedPoint
  let s_fn : ℂ → ℂ → ℂ := fun ε τ' => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ'
  have ht_ray : t ∈ ball (0 : ℂ) ρ_ray := ball_subset_ball hρu_ray ht
  have htn : ‖t‖ < ρ_u := mem_ball_zero_iff.mp ht
  have hs0_eq_t := hs0_eq t ht_ray
  have hs0_lt_δ : ‖s_fn 0 t‖ < δ₁ / 2 := by dsimp only [s_fn]; rw [hs0_eq_t, norm_mul, c4_sign_norm, one_mul]; linarith
  -- Joint analyticity of w_hit at (0, y₀, ζ₀)
  obtain ⟨w_hit, hwh_an, hwh0, hwh_ev⟩ :=
    skyHitMod.2 hη_5b hR_hit h3RT hδ₁R h18R h600T
      hcanonδ hF0 hγ0 hFA hγA hHitAt i hw0_tube hR₁65 hs0_lt_δ
  set c := P.physicalChart i
  set w₀ := L.chartToPhysical 0 i z
  set ζ₀ := hitDir w₀
  set y₀ := hitBase c w₀ + s_fn 0 t • nullDir c ζ₀
  set X_phys : ℂ → ℂ → MPt := fun ε τ' =>
    E4 (ε, γ (ε, hitBase c (L.chartToPhysical ε i z),
      canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z), s_fn ε τ'))
  have hy₀_eq : y₀ = ft2RayPoint i z t := by
    have hpt0 : ∀ a, toNormal 0 (R.lift.rayPoint 0 i z t) a =
        γ (0, hitBase c w₀, canonDir (fun x => F (0, x)) c w₀, s_fn 0 t) a :=
      fun a => c4_jt_eval_zero jetCalc N ((hP_z.2.2 t ht_ray).2.2.2 a).1
    have htn0 : toNormal 0 (R.lift.rayPoint 0 i z t) = ft2RayPoint i z t := by
      rw [(hF_z.2.2.1 t ht_ray).2]
      exact (hFlat0 _ (mem_ball_zero_iff.mpr (by
        have h1 : ‖ft2RayPoint i z t‖ < R_hit := by
          calc ‖ft2RayBase i z + t • ft2RayDir i z‖
              ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
            _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by linarith [mul_le_mul_of_nonneg_right (by linarith [norm_nonneg t, htn, hρu_ray] : ‖t‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
            _ < R_hit := hF_z.2.1
        exact lt_trans h1 hRρ))).2.1
    have hcc0 := hcanonδ c hw0_tube
    have hF_base : F (0, hitBase c w₀) = 1 := hF0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R))
    have hkd0 : canonDir (fun x => F (0, x)) c w₀ = nullDir c ζ₀ := by simp [canonDir, hF_base, ζ₀]
    have hnd_lt : ‖nullDir c ζ₀‖ < 5 := by
      have h1 : ‖(F (0, hitBase c w₀)).mulVec (nullDir c ζ₀)‖ < 5 :=
        (hHitAt 0 (mem_ball_self hη_5b)).1.2.2.2.2.2.2.2.1 c _ ζ₀ (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
      rwa [hF_base, Matrix.one_mulVec] at h1
    have hγ_y0 : γ (0, hitBase c w₀, canonDir (fun x => F (0, x)) c w₀, s_fn 0 t) = y₀ := by
      rw [hkd0, hγ0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)) _ (mem_ball_zero_iff.mpr hnd_lt) _
        (mem_ball_zero_iff.mpr (by linarith))]
    rw [← hγ_y0, ← htn0]; funext a; exact (hpt0 a).symm
  have hnp_t := hnp_an t ht
  have htn0_y0_top : toNormal 0 (R.lift.rayPoint 0 i z t) = y₀ := by
    rw [hy₀_eq, (hF_z.2.2.1 t ht_ray).2]
    exact (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans (by
      calc ‖ft2RayBase i z + t • ft2RayDir i z‖
          ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by linarith [mul_le_mul_of_nonneg_right (by linarith [norm_nonneg t, htn, hρu_ray] : ‖t‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
        _ < R_hit := hF_z.2.1) hRρ))).2.1
  have hy0_r3_top : ‖y₀‖ < r / 3 := by rw [← htn0_y0_top]; exact hnp_t.2.1
  have hX0_eq : X_phys 0 t = normalizedPoint 0 i z t := by
    have htn0 : toNormal 0 (R.lift.rayPoint 0 i z t) = y₀ := by
      rw [hy₀_eq, (hF_z.2.2.1 t ht_ray).2]
      exact (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans (by
        calc ‖ft2RayBase i z + t • ft2RayDir i z‖
            ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
          _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by linarith [mul_le_mul_of_nonneg_right (by linarith [norm_nonneg t, htn, hρu_ray] : ‖t‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
          _ < R_hit := hF_z.2.1) hRρ))).2.1
    change E4 (0, γ (0, hitBase c w₀, canonDir (fun x => F (0, x)) c w₀, s_fn 0 t)) =
      storedEval (Y_base 0) false (L.toNormal 0 (L.rayPoint 0 i z t))
    rw [hLtn, hLraw, (hEvEq 0 (mem_ball_self hη_5b) _).2.1, htn0]
    have hcc0 := hcanonδ c hw0_tube
    have hF_base : F (0, hitBase c w₀) = 1 := hF0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R))
    have hkd0 : canonDir (fun x => F (0, x)) c w₀ = nullDir c ζ₀ := by simp [canonDir, hF_base, ζ₀]
    have hnd_lt : ‖nullDir c ζ₀‖ < 5 := by
      have h1 : ‖(F (0, hitBase c w₀)).mulVec (nullDir c ζ₀)‖ < 5 :=
        (hHitAt 0 (mem_ball_self hη_5b)).1.2.2.2.2.2.2.2.1 c _ ζ₀ (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
      rwa [hF_base, Matrix.one_mulVec] at h1
    rw [hkd0, hγ0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)) _ (mem_ball_zero_iff.mpr hnd_lt) _
      (mem_ball_zero_iff.mpr (by linarith))]
  have hX0_r : ‖X_phys 0 t‖ < r := by rw [hX0_eq]; exact hnp_t.2.2
  have hX0_E : X_phys 0 t ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by linarith)
  have hI0_eq : I (0, X_phys 0 t) = y₀ := by
    have htn0_y0 : toNormal 0 (R.lift.rayPoint 0 i z t) = y₀ := by
      rw [hy₀_eq, (hF_z.2.2.1 t ht_ray).2]
      exact (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans (by
        calc ‖ft2RayBase i z + t • ft2RayDir i z‖
            ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
          _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by linarith [mul_le_mul_of_nonneg_right (by linarith [norm_nonneg t, htn, hρu_ray] : ‖t‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
          _ < R_hit := hF_z.2.1) hRρ))).2.1
    have hy0_r3 : ‖y₀‖ < r / 3 := by rw [← htn0_y0]; exact hnp_t.2.1
    have hy0_E : y₀ ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by linarith)
    have hcc0 := hcanonδ c hw0_tube
    have hF_base : F (0, hitBase c w₀) = 1 := hF0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R))
    have hkd0 : canonDir (fun x => F (0, x)) c w₀ = nullDir c ζ₀ := by simp [canonDir, hF_base, ζ₀]
    have hnd_lt : ‖nullDir c ζ₀‖ < 5 := by
      have h1 : ‖(F (0, hitBase c w₀)).mulVec (nullDir c ζ₀)‖ < 5 :=
        (hHitAt 0 (mem_ball_self hη_5b)).1.2.2.2.2.2.2.2.1 c _ ζ₀ (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
      rwa [hF_base, Matrix.one_mulVec] at h1
    have hXp0 : X_phys 0 t = E4 (0, y₀) := by
      show E4 (0, γ (0, hitBase c w₀, canonDir (fun x => F (0, x)) c w₀, s_fn 0 t)) = E4 (0, y₀)
      rw [hkd0, hγ0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)) _ (mem_ball_zero_iff.mpr hnd_lt) _
        (mem_ball_zero_iff.mpr (by linarith))]
    rw [hXp0]; exact (hE4Inv 0 (mem_ball_self hη_5b) y₀ hy0_E).1
  -- Analyticity of angle ε i z t at ε = 0 and value at ε = 0
  have hη_phys_an : AnalyticAt ℂ (fun p : ℂ × ℂ => γ (p.1, hitBase c (L.chartToPhysical p.1 i z),
      canonDir (fun x => F (p.1, x)) c (L.chartToPhysical p.1 i z), p.2)) (0, s_fn 0 t) := by
    have hcc0 := hcanonδ c hw0_tube
    have hb_an : AnalyticAt ℂ (fun ε => hitBase c (L.chartToPhysical ε i z)) 0 :=
      AnalyticAt.pi fun q => by unfold hitBase; split_ifs <;> [exact analyticAt_const; exact hw_an 0; exact hw_an 1; exact hw_an 2]
    have hk_an : AnalyticAt ℂ (fun ε => canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z)) 0 := by
      refine AnalyticAt.pi fun a => ?_

      simp only [canonDir, Matrix.mulVec, dotProduct]

      refine Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
      have hFa := c4_comp (hFA a b (0, hitBase c w₀) ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)⟩)
        (analyticAt_id.prod hb_an) rfl
      have hnda : AnalyticAt ℂ (fun ε => nullDir c (hitDir (L.chartToPhysical ε i z)) b) 0 := by
        show AnalyticAt ℂ (fun ε => p1Spinor c.1 (L.chartToPhysical ε i z 3) b.1 * p1Spinor c.2 (L.chartToPhysical ε i z 4) b.2) 0
        have h1 : AnalyticAt ℂ (fun ε => p1Spinor c.1 (L.chartToPhysical ε i z 3) b.1) 0 := by unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact hw_an 3]
        have h2 : AnalyticAt ℂ (fun ε => p1Spinor c.2 (L.chartToPhysical ε i z 4) b.2) 0 := by unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact hw_an 4]
        exact h1.fun_mul h2
      exact hFa.fun_mul hnda
    have hk5 := (hHitAt 0 (mem_ball_self hη_5b)).1.2.2.2.2.2.2.2.1 c _ ζ₀ (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
    exact c4_comp (hγA _ ⟨mem_ball_self hη_5b, hcc0.1.trans_le hδ₁R, hk5, by linarith⟩)
      (analyticAt_fst.prod ((c4_comp hb_an analyticAt_fst rfl).prod ((c4_comp hk_an analyticAt_fst rfl).prod analyticAt_snd))) rfl
  have hs_t_an : AnalyticAt ℂ (fun ε => s_fn ε t) 0 := c4_slice_eps (hP_z.2.2 t ht_ray).2.2.1
  have hη_vel_an : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (fun u => γ (ε, hitBase c (L.chartToPhysical ε i z),
      canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z), u)) (s_fn ε t) a) 0 := fun a => by
    have hd := c4_slice_curve (jetCalc.2.1.2.1 (c4_proj_comp a hη_phys_an)) hs_t_an rfl
    refine hd.congr ?_
    filter_upwards [(c4_ev_an_tendsto hη_phys_an
      ((continuousAt_id.prodMk hs_t_an.continuousAt).tendsto))] with ε hε
    have hdiff : DifferentiableAt ℂ (fun u => γ (ε, hitBase c (L.chartToPhysical ε i z),
        canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z), u)) (s_fn ε t) :=
      (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt
      (s_fn ε t) hdiff.hasDerivAt).deriv
  have hη_pt_an : AnalyticAt ℂ (fun ε => γ (ε, hitBase c (L.chartToPhysical ε i z),
      canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z), s_fn ε t)) 0 :=
    hη_phys_an.comp_of_eq (analyticAt_id.prod hs_t_an) rfl
  have hη_pt0 : γ (0, hitBase c w₀, canonDir (fun x => F (0, x)) c w₀, s_fn 0 t) = y₀ := by
    have hcc0 := hcanonδ c hw0_tube
    have hF_base := hF0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R))
    have hkd0 : canonDir (fun x => F (0, x)) c w₀ = nullDir c ζ₀ := by simp [canonDir, hF_base, ζ₀]
    have hnd_lt : ‖nullDir c ζ₀‖ < 5 := by
      have h1 : ‖(F (0, hitBase c w₀)).mulVec (nullDir c ζ₀)‖ < 5 :=
        (hHitAt 0 (mem_ball_self hη_5b)).1.2.2.2.2.2.2.2.1 c _ ζ₀ (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
      rwa [hF_base, Matrix.one_mulVec] at h1
    rw [hkd0, hγ0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)) _ (mem_ball_zero_iff.mpr hnd_lt) _
      (mem_ball_zero_iff.mpr (by linarith))]
  have hη_vel0 : deriv (fun u => γ (0, hitBase c w₀, canonDir (fun x => F (0, x)) c w₀, u)) (s_fn 0 t) = nullDir c ζ₀ := by
    have hcc0 := hcanonδ c hw0_tube
    have hF_base := hF0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R))
    have hkd0 : canonDir (fun x => F (0, x)) c w₀ = nullDir c ζ₀ := by simp [canonDir, hF_base, ζ₀]
    have hnd_lt : ‖nullDir c ζ₀‖ < 5 := by
      have h1 : ‖(F (0, hitBase c w₀)).mulVec (nullDir c ζ₀)‖ < 5 :=
        (hHitAt 0 (mem_ball_self hη_5b)).1.2.2.2.2.2.2.2.1 c _ ζ₀ (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
      rwa [hF_base, Matrix.one_mulVec] at h1
    have hev : (fun u => γ (0, hitBase c w₀, canonDir (fun x => F (0, x)) c w₀, u)) =ᶠ[𝓝 (s_fn 0 t)]
        fun u => hitBase c w₀ + u • nullDir c ζ₀ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith : ‖s_fn 0 t‖ < T_hit))] with u hu
      rw [hkd0, hγ0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)) _ (mem_ball_zero_iff.mpr hnd_lt) u hu]
    rw [hev.deriv_eq]
    exact (((hasDerivAt_const (s_fn 0 t) (hitBase c w₀)).add ((hasDerivAt_id (s_fn 0 t)).smul_const (nullDir c ζ₀))).deriv).trans (by simp)
  have hy₀_R : ‖y₀‖ < R_hit := by
    rw [hy₀_eq]
    calc ‖ft2RayBase i z + t • ft2RayDir i z‖
        ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by linarith [mul_le_mul_of_nonneg_right (by linarith [norm_nonneg t, htn, hρu_ray] : ‖t‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
      _ < R_hit := hF_z.2.1
  have hFη_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => F (ε, γ (ε, hitBase c (L.chartToPhysical ε i z),
      canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z), s_fn ε t)) a b) 0 := fun a b =>
    c4_slice_curve (hFA a b (0, y₀) ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr hy₀_R⟩) hη_pt_an hη_pt0
  have hFη0 : F (0, y₀) = 1 := hF0 y₀ (mem_ball_zero_iff.mpr hy₀_R)
  have hFη_inv : ∀ a b : Index, AnalyticAt ℂ (fun ε => (F (ε, γ (ε, hitBase c (L.chartToPhysical ε i z),
      canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z), s_fn ε t)))⁻¹ a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component _ hFη_an (by rw [hη_pt0, hFη0, Matrix.det_one]; exact one_ne_zero)
  have han28_an : ∀ a : Index, AnalyticAt ℂ (fun ε => an28Vel (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u))
      c (L.chartToPhysical ε i z) (s_fn ε t) a) 0 := fun a => by
    simp only [an28Vel, Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun b _ => (hFη_inv a b).fun_mul (hη_vel_an b)
  have han28_0 : an28Vel (fun x => F (0, x)) (fun x v u => γ (0, x, v, u)) c w₀ (s_fn 0 t) = nullDir c ζ₀ := by
    unfold an28Vel; dsimp only; rw [hη_pt0, hFη0, inv_one, Matrix.one_mulVec, hη_vel0]
  have hamp0_ne : an28Amp (fun x => F (0, x)) (fun x v u => γ (0, x, v, u)) c w₀ (s_fn 0 t) ≠ 0 := by
    unfold an28Amp; rw [han28_0]; rcases c with ⟨a, b⟩; cases a <;> cases b <;> simp [nullDir, p1Spinor, p1Hat]
  have hang_an : AnalyticAt ℂ (fun ε => angle ε i z t) 0 := by
    have h1 : AnalyticAt ℂ (fun ε => -(an28Vel (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) c (L.chartToPhysical ε i z) (s_fn ε t) (p1Other c.1, p1Hat c.2) /
        an28Vel (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) c (L.chartToPhysical ε i z) (s_fn ε t) (p1Hat c.1, p1Hat c.2))) 0 :=
      ((han28_an (p1Other c.1, p1Hat c.2)).fun_div (han28_an (p1Hat c.1, p1Hat c.2)) hamp0_ne).neg
    have h2 : AnalyticAt ℂ (fun ε => -(an28Vel (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) c (L.chartToPhysical ε i z) (s_fn ε t) (p1Hat c.1, p1Other c.2) /
        an28Vel (fun x => F (ε, x)) (fun x v u => γ (ε, x, v, u)) c (L.chartToPhysical ε i z) (s_fn ε t) (p1Hat c.1, p1Hat c.2))) 0 :=
      ((han28_an (p1Hat c.1, p1Other c.2)).fun_div (han28_an (p1Hat c.1, p1Hat c.2)) hamp0_ne).neg
    exact h1.prod h2
  have hang0 : -angle 0 i z t = ζ₀ := by
    show -(-(an49Lab (fun x => F (0, x)) (fun x v u => γ (0, x, v, u)) c w₀ (s_fn 0 t))) = ζ₀
    rw [neg_neg]
    change (an28Vel (fun x => F (0, x)) (fun x v u => γ (0, x, v, u)) c w₀ (s_fn 0 t) (p1Other c.1, p1Hat c.2) /
        an28Vel (fun x => F (0, x)) (fun x v u => γ (0, x, v, u)) c w₀ (s_fn 0 t) (p1Hat c.1, p1Hat c.2),
      an28Vel (fun x => F (0, x)) (fun x v u => γ (0, x, v, u)) c w₀ (s_fn 0 t) (p1Hat c.1, p1Other c.2) /
        an28Vel (fun x => F (0, x)) (fun x v u => γ (0, x, v, u)) c w₀ (s_fn 0 t) (p1Hat c.1, p1Hat c.2)) = ζ₀
    rw [han28_0]
    rcases c with ⟨a, b⟩; cases a <;> cases b <;> simp [nullDir, p1Spinor, p1Hat, p1Other]
  -- Joint analyticity of Ψ(ε, x) := storedMoser (Y ε) i true (w_hit (ε, I (ε, x), -angle ε i z t)) at (0, X_phys 0 t)
  have hI_joint : AnalyticAt ℂ (fun p : ℂ × MPt => I p) (0, X_phys 0 t) := by
    have h1 : AnalyticAt ℂ (fun p : ℂ × MPt => storedEval (Y p.1) true p.2) (0, X_phys 0 t) :=
      AnalyticAt.pi fun a => c4_stored_an_eval hAn true a (self_subset_thickening hm _ (mem_ball_zero_iff.mpr hX0_r))
    refine h1.congr ?_
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hη_5b)] with p hp
    exact (hEvEq p.1 hp p.2).1
  let Ψ : ℂ × MPt → P9Pt := fun p => storedMoser (Y p.1) i true (w_hit (p.1, I p, -angle p.1 i z t))
  have hang_neg_fst : AnalyticAt ℂ (fun p : ℂ × MPt => -angle p.1 i z t) (0, X_phys 0 t) :=
    (c4_comp hang_an analyticAt_fst rfl).neg
  have hW_comp_an : AnalyticAt ℂ (fun p : ℂ × MPt => w_hit (p.1, I p, -angle p.1 i z t)) (0, X_phys 0 t) :=
    c4_comp hwh_an (analyticAt_fst.prod (hI_joint.prod hang_neg_fst))
      (Prod.ext rfl (Prod.ext hI0_eq hang0))
  have hW_comp0 : w_hit (0, I (0, X_phys 0 t), -angle 0 i z t) = w₀ := by
    rw [hI0_eq, hang0]; exact hwh0
  have hΨ_an : AnalyticAt ℂ Ψ (0, X_phys 0 t) :=
    AnalyticAt.pi fun q => c4_comp (c4_stored_an_moser hAn i true q (self_subset_thickening hm _ hw0_tube))
      (analyticAt_fst.prod hW_comp_an) (Prod.ext rfl hW_comp0)
  -- Show Ψ (ε, x) = atlasCoord (φ ε) (Q ε x i.2 i.1 (angle ε i z t)) i for ALL (ε, x) near (0, X_phys 0 t)!
  have hΨ_eq_atlas : ∀ᶠ p : ℂ × MPt in 𝓝 (0, X_phys 0 t),
      atlasCoord (launchConjugateTransition (Y p.1) (φ₀ p.1))
        (an49MixSky D.pointRadius (launchPulledSky (Y p.1) (Q₀ p.1))
          (an49PulledSkyRep (Y p.1) D.chart (O₀ p.1) (φ₀ p.1) (Q₀ p.1)) p.2 i.2 i.1 (angle p.1 i z t)) i = Ψ p := by
    have h1 : ∀ᶠ p : ℂ × MPt in 𝓝 (0, X_phys 0 t),
        p.1 ∈ ball (0 : ℂ) η_5b ∧ p.2 ∈ ball (0 : MPt) D.pointRadius ∧
        ‖I p‖ < R_hit / 5 ∧ ‖(-angle p.1 i z t).1‖ < 5 / 4 ∧ ‖(-angle p.1 i z t).2‖ < 5 / 4 ∧
        atlasCoord (φ₀ p.1) (Q₀ p.1 (I p) c.1 c.2 (-angle p.1 i z t)) i = w_hit (p.1, I p, -angle p.1 i z t) ∧
        storedMoser (Y p.1) i true (w_hit (p.1, I p, -angle p.1 i z t)) ∈ k5Tube δ Rd ∧
        storedMoser (Y p.1) i false (storedMoser (Y p.1) i true (w_hit (p.1, I p, -angle p.1 i z t))) =
          w_hit (p.1, I p, -angle p.1 i z t) := by
      have hwh_t : Tendsto (fun p : ℂ × MPt => (p.1, I p, -angle p.1 i z t))
          (𝓝 (0, X_phys 0 t)) (𝓝 (0, y₀, ζ₀)) := by
        have h := (continuousAt_fst.prodMk (hI_joint.continuousAt.prodMk hang_neg_fst.continuousAt)).tendsto
        simpa only [hI0_eq, hang0] using h
      have hmr_t : Tendsto (fun p : ℂ × MPt => (p.1, w_hit (p.1, I p, -angle p.1 i z t)))
          (𝓝 (0, X_phys 0 t)) (𝓝 (0, generationFlatToPhysical z)) := by
        have h := (continuousAt_fst.prodMk hW_comp_an.continuousAt).tendsto
        simpa only [hW_comp0, w₀, hw_phys0] using h
      have hζ1 : ‖ζ₀.1‖ < 5 / 4 := lt_of_lt_of_le hw0_tube.2.2.2.1 (by linarith)
      have hζ2 : ‖ζ₀.2‖ < 5 / 4 := lt_of_lt_of_le hw0_tube.2.2.2.2 (by linarith)
      have hy0_5 : ‖y₀‖ < R_hit / 5 := by
        have hcc0 := hcanonδ c hw0_tube
        have hnd_le : ‖nullDir c ζ₀‖ ≤ 25 / 16 := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q => ?_
          show ‖p1Spinor c.1 ζ₀.1 q.1 * p1Spinor c.2 ζ₀.2 q.2‖ ≤ 25 / 16
          rw [norm_mul]
          have h1 : ‖p1Spinor c.1 ζ₀.1 q.1‖ ≤ 5 / 4 := by
            unfold p1Spinor; split_ifs
            · rw [norm_one]; norm_num
            · exact hζ1.le
          have h2 : ‖p1Spinor c.2 ζ₀.2 q.2‖ ≤ 5 / 4 := by
            unfold p1Spinor; split_ifs
            · rw [norm_one]; norm_num
            · exact hζ2.le
          exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
        have h2 : ‖y₀‖ < 2 * δ₁ := by
          calc ‖y₀‖ ≤ ‖hitBase c w₀‖ + ‖s_fn 0 t‖ * ‖nullDir c ζ₀‖ := by rw [← norm_smul]; exact norm_add_le _ _
            _ < δ₁ + (δ₁ / 2) * (25 / 16) := add_lt_add_of_lt_of_le hcc0.1 (mul_le_mul hs0_lt_δ.le hnd_le (norm_nonneg _) (by linarith))
            _ < 2 * δ₁ := by linarith
        linarith
      filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hη_5b),
        (isOpen_ball.preimage continuous_snd).mem_nhds (mem_ball_zero_iff.mpr hX0_r),
        hI_joint.continuousAt.preimage_mem_nhds ((isOpen_ball (ε := R_hit / 5)).mem_nhds (by rw [mem_ball_zero_iff, hI0_eq]; exact hy0_5)),
        (hang_neg_fst.continuousAt.fst).preimage_mem_nhds
          ((isOpen_ball (ε := (5 / 4 : ℝ))).mem_nhds (by rw [mem_ball_zero_iff, hang0]; exact hζ1)),
        (hang_neg_fst.continuousAt.snd).preimage_mem_nhds
          ((isOpen_ball (ε := (5 / 4 : ℝ))).mem_nhds (by rw [mem_ball_zero_iff, hang0]; exact hζ2)),
        hwh_t.eventually hwh_ev, hmr_t.eventually hMR_2] with p h1 h2 h3 h4 h5 h6 h7
      exact ⟨h1, h2, mem_ball_zero_iff.mp h3, mem_ball_zero_iff.mp h4, mem_ball_zero_iff.mp h5, h6, h7.1, h7.2⟩
    filter_upwards [h1] with p ⟨hpη, hpx, hpI, hpζ1, hpζ2, hwh_p, hM_in, hM_r⟩
    have he := hP.2.2.2.1 i
    have hatlas := hitAtlas (g_off p.1) (fun x => F (p.1, x)) (fun x v u => γ (p.1, x, v, u)) ρ₀ R_hit 5 T_hit
      R_hit T_hit K5Chart P.physicalChart (φ₀ p.1) (hHitAt p.1 hpη).1 hR_hit le_rfl h3RT le_rfl (hHitAt p.1 hpη).2
    have hleft : ∀ l, ∀ y ∈ D.chart l, storedMoser (Y p.1) l true (storedMoser (Y p.1) l false y) = y :=
      fun l y hy => c4_presMoser_left (hPtAll p.1 hpη).1 hy
    have hps_eq : Q₀ p.1 (storedEval (Y p.1) true p.2) (!i.2) (!i.1) (-(angle p.1 i z t).1, -(angle p.1 i z t).2) =
        Q₀ p.1 (I p) c.1 c.2 (-angle p.1 i z t) := by
      have hI' : storedEval (Y p.1) true p.2 = I p := (hEvEq p.1 hpη p.2).1
      simp only [hI', c, he]; rfl
    have hmix : an49MixSky D.pointRadius (launchPulledSky (Y p.1) (Q₀ p.1))
        (an49PulledSkyRep (Y p.1) D.chart (O₀ p.1) (φ₀ p.1) (Q₀ p.1)) p.2 i.2 i.1 (angle p.1 i z t) =
        ((Q₀ p.1 (I p) c.1 c.2 (-angle p.1 i z t)).1,
          storedMoser (Y p.1) (Q₀ p.1 (I p) c.1 c.2 (-angle p.1 i z t)).1 true
            (Q₀ p.1 (I p) c.1 c.2 (-angle p.1 i z t)).2) := by
      simp only [an49MixSky, hpx, ↓reduceIte, launchPulledSky, hps_eq]
    rw [hmix]
    obtain ⟨j', z', _, hold, hco, hsame⟩ := (hPtAll p.1 hpη).2 p.2 hpx i.2 i.1 (angle p.1 i z t)
    rw [hmix] at hsame
    obtain ⟨⟨hv, hMv, z'', hz'', hz''eq⟩, h2⟩ := hsame
    have hzz : z'' = z' := by unfold launchConjugateTransition at h2; rw [← hz''eq, hleft j' z'' hz''] at h2; exact h2
    let qs := Q₀ p.1 (I p) c.1 c.2 (-angle p.1 i z t)
    have hold' : AtlasInChart (O₀ p.1) qs j' := by
      rw [hAfr, hAgeo, hAtm, hAch] at hold
      change AtlasInChart (O₀ p.1)
        (Q₀ p.1 (storedEval (Y p.1) true p.2) (!i.2) (!i.1) (-(angle p.1 i z t).1, -(angle p.1 i z t).2)) j' at hold
      rwa [hps_eq] at hold
    have hco' : φ₀ p.1 qs.1 j' qs.2 = storedMoser (Y p.1) j' false z' := by
      rw [hAfr, hAgeo, hAtm, hAch] at hco
      change φ₀ p.1 (Q₀ p.1 (storedEval (Y p.1) true p.2) (!i.2) (!i.1) (-(angle p.1 i z t).1, -(angle p.1 i z t).2)).1 j'
        (Q₀ p.1 (storedEval (Y p.1) true p.2) (!i.2) (!i.1) (-(angle p.1 i z t).1, -(angle p.1 i z t).2)).2 =
        storedMoser (Y p.1) j' false z' at hco
      rwa [hps_eq] at hco
    have hz''eq' : φ₀ p.1 qs.1 j' (storedMoser (Y p.1) qs.1 false (storedMoser (Y p.1) qs.1 true qs.2)) =
        storedMoser (Y p.1) j' false z'' := hz''eq.symm
    have hφ : φ₀ p.1 qs.1 j' (storedMoser (Y p.1) qs.1 false (storedMoser (Y p.1) qs.1 true qs.2)) =
        φ₀ p.1 qs.1 j' qs.2 :=
      hz''eq'.trans (by rw [hzz]; exact hco'.symm)
    have hback := congrArg (φ₀ p.1 j' qs.1) hφ
    rw [hatlas.2.2.2.2.2.1 qs.1 j' _ hMv, hatlas.2.2.2.2.2.1 qs.1 j' qs.2 hold'] at hback
    show storedMoser (Y p.1) i true (φ₀ p.1 qs.1 i (storedMoser (Y p.1) qs.1 false (storedMoser (Y p.1) qs.1 true qs.2))) = _
    rw [hback]; exact congrArg (storedMoser (Y p.1) i true) hwh_p
  have hX_eq_an20 := c4_single_chart_an20_at_t skyHitMod hClock1 hTimeClock hP hη_5b hR_hit h3RT hrE hm hδ₁ hR₁65 hρ_jacT hρX_eq hρX_jac hδ₁R
    h18R h5076T h5084E hcanonδ hFA hγA hHitAt hE4A hE4Inv hLmet hAch hAtm hAfr hAgeo hAn
    hPhysBounds hThk hEvEq hPtAll i hz_D hw_phys0 hw0_tube hw_an hρX0 hη_c hη_c_le t
    hMR_2 hsz_ev hsz0 hsz_an (fun ε hε => hClk_eq_1 ε hε) hai_an hai0_ne hs0_lt_δ
    (hP_z.2.2 t ht_ray).2.2.1 hs_t_an (htc_an t ht) hη_pt_an hη_pt0 hy0_r3_top hI_joint
  -- Transfer position, velocity, sky incidence, and auxiliary ray equation from X_phys to normalizedPoint mod ε^(N+1)
  have hrp_t_an : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2) (0, t) :=
    AnalyticAt.pi fun b => c4_comp ((hF_z.2.2.1 t ht_ray).1 b)
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have htn_t_an : AnalyticAt ℂ (fun p : ℂ × ℂ => toNormal p.1 (R.lift.rayPoint p.1 i z p.2)) (0, t) :=
    c4_comp (htoNormalA _ ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr (by
      have h1 : ‖R.lift.rayPoint 0 i z t‖ < R_hit := by
        rw [(hF_z.2.2.1 t ht_ray).2]
        calc ‖ft2RayBase i z + t • ft2RayDir i z‖
            ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
          _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by
              linarith [mul_le_mul_of_nonneg_right (by linarith [norm_nonneg t, htn, hρu_ray] : ‖t‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
          _ < R_hit := hF_z.2.1
      exact lt_trans h1 hRρ)⟩) (analyticAt_fst.prod hrp_t_an) rfl
  have htn_pos_an : ∀ a : Index, AnalyticAt ℂ (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) 0 := fun a =>
    c4_slice_eps (c4_proj_comp a htn_t_an)
  have htn_vel_an : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (fun τ' => toNormal ε (R.lift.rayPoint ε i z τ')) t a) 0 := fun a => by
    have hd := c4_slice_eps (jetCalc.2.1.2.1 (c4_proj_comp a htn_t_an))
    refine hd.congr ?_
    filter_upwards [c4_ev_an_tendsto htn_t_an (continuousAt_id.prodMk continuousAt_const).tendsto] with ε hε
    have hdiff : DifferentiableAt ℂ (fun τ' => toNormal ε (R.lift.rayPoint ε i z τ')) t :=
      (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
  have hs_d_an : AnalyticAt ℂ (fun ε => deriv (s_fn ε) t) 0 := c4_slice_eps (jetCalc.2.1.2.1 (hP_z.2.2 t ht_ray).2.2.1)
  have hy0_E : y₀ ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by linarith [hy0_r3_top])
  have hE4_y0 : AnalyticAt ℂ E4 (0, y₀) := hE4A (0, y₀) ⟨mem_ball_self hη_5b, hy0_E⟩
  have htn0_eq_y0 : toNormal 0 (R.lift.rayPoint 0 i z t) = y₀ := by
    rw [hy₀_eq, (hF_z.2.2.1 t ht_ray).2]
    exact (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans (by
      calc ‖ft2RayBase i z + t • ft2RayDir i z‖
          ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by
            linarith [mul_le_mul_of_nonneg_right (by linarith [norm_nonneg t, htn, hρu_ray] : ‖t‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
        _ < R_hit := hF_z.2.1) hRρ))).2.1
  have hPos_np : ∀ a : Index,
      jetTrunc N (fun ε => normalizedPoint ε i z t a) = jetTrunc N (fun ε => X_phys ε t a) := fun a => by
    have hnp_ev : (fun ε => normalizedPoint ε i z t a) =ᶠ[𝓝 (0 : ℂ)] fun ε => E4 (ε, toNormal ε (R.lift.rayPoint ε i z t)) a := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_5b)] with ε hε
      change storedEval (Y_base ε) false (L.toNormal ε (L.rayPoint ε i z t)) a = _
      rw [hLtn, hLraw, (hEvEq ε hε _).2.1]
    rw [c4_jt_congr jetCalc N hnp_ev]
    exact c4_comp_congr compCong N (fun p : ℂ × MPt => E4 p a)
      (fun ε => toNormal ε (R.lift.rayPoint ε i z t))
      (fun ε => γ (ε, hitBase c (L.chartToPhysical ε i z), canonDir (fun x => F (ε, x)) c (L.chartToPhysical ε i z), s_fn ε t))
      y₀ htn0_eq_y0 htn_pos_an (fun b => c4_proj_comp b hη_pt_an) (c4_proj_comp a hE4_y0)
      (fun b => ((hP_z.2.2 t ht_ray).2.2.2 b).1)
  have hVel_np : ∀ a : Index,
      jetTrunc N (fun ε => deriv (normalizedPoint ε i z) t a) =
        jetTrunc N (fun ε => deriv (fun τ' => X_phys ε τ') t a) :=
    c4_vel_np_transfer jetCalc compCong hη_5b hE4_y0 htn_t_an htn_pos_an htn_vel_an htn0_eq_y0
      (hP_z.2.2 t ht_ray).2.2.1 hs_t_an hs_d_an hη_phys_an hη_pt_an hη_pt0 hη_vel_an
      (fun ε hε τ' => by change storedEval (Y_base ε) false (L.toNormal ε (L.rayPoint ε i z τ')) = _; rw [hLtn, hLraw, (hEvEq ε hε _).2.1])
      (fun _ _ => rfl) (hP_z.2.2 t ht_ray).2.2.2
  have hnp_eps_an : ∀ a : Index, AnalyticAt ℂ (fun ε => normalizedPoint ε i z t a) 0 := fun a =>
    c4_slice_eps (c4_proj_comp a hnp_t.1)
  have hXp_eps_an : ∀ a : Index, AnalyticAt ℂ (fun ε => X_phys ε t a) 0 := fun a =>
    c4_slice_curve (c4_proj_comp a hE4_y0) hη_pt_an hη_pt0
  constructor
  · -- Sky incidence mod ε^(N+1)
    intro q
    have hL_ev : (fun ε => match normalized ε with
          | (_, _, φ, _, _, Q, _, _, _, _, _) => atlasCoord φ (Q (normalizedPoint ε i z t) i.2 i.1 (angle ε i z t)) i q) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => Ψ (ε, normalizedPoint ε i z t) q := by
      have ht' : Tendsto (fun ε => (ε, normalizedPoint ε i z t)) (𝓝 (0 : ℂ)) (𝓝 (0, X_phys 0 t)) := by
        rw [hX0_eq]; exact (continuousAt_id.prodMk (AnalyticAt.pi hnp_eps_an).continuousAt).tendsto
      exact (ht'.eventually hΨ_eq_atlas).mono fun ε hε => congrFun hε q
    have hR_ev : (fun ε => Ψ (ε, X_phys ε t) q) =ᶠ[𝓝 (0 : ℂ)] fun ε => storedZ ε i z q := by
      have ht' : Tendsto (fun ε => (ε, X_phys ε t)) (𝓝 (0 : ℂ)) (𝓝 (0, X_phys 0 t)) :=
        (continuousAt_id.prodMk (AnalyticAt.pi hXp_eps_an).continuousAt).tendsto
      filter_upwards [ht'.eventually hΨ_eq_atlas, hX_eq_an20] with ε h1 h2
      rw [← congrFun h1 q, congrFun h2.2.2.2.1 q]
    rw [c4_jt_congr jetCalc N hL_ev, ← c4_jt_congr jetCalc N hR_ev]
    exact c4_comp_congr compCong N (fun p : ℂ × MPt => Ψ p q)
      (fun ε => normalizedPoint ε i z t) (fun ε => X_phys ε t) (X_phys 0 t) hX0_eq.symm
      hnp_eps_an hXp_eps_an (c4_proj_comp q hΨ_an) hPos_np
  · -- Auxiliary ray equation mod ε^(N+1) via compact helper
    have hη_comp_an : AnalyticAt ℂ (fun p : ℂ × ℂ => γ (p.1, hitBase c (L.chartToPhysical p.1 i z),
        canonDir (fun x => F (p.1, x)) c (L.chartToPhysical p.1 i z), s_fn p.1 p.2)) (0, t) :=
      hη_phys_an.comp_of_eq (analyticAt_fst.prod (hP_z.2.2 t ht_ray).2.2.1) rfl
    have hXp_t_an : AnalyticAt ℂ (fun p : ℂ × ℂ => X_phys p.1 p.2) (0, t) :=
      hE4_y0.comp_of_eq (analyticAt_fst.prod hη_comp_an) (Prod.ext rfl hη_pt0)
    have hAux_an : ∀ a b : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => generationAuxMetric (Y p.1) (g_off p.1) p.2 a b) (0, X_phys 0 t) :=
      c4_auxMetric_analyticAt hη_5b (lt_trans hy₀_R hRρ) hI_joint hI0_eq hgA
        (c4_stored_an_density hAn false (self_subset_thickening hm _ (mem_ball_zero_iff.mpr hX0_r)))
        (fun ε hε y => (hEvEq ε hε y).1)
    intro v
    rw [hLmet]
    exact c4_single_chart_aux_ray_transfer jetCalc compCong (N := N) (t := t)
      (M_aux := fun p => generationAuxMetric (Y p.1) (g_off p.1) p.2)
      (np := fun ε τ' => normalizedPoint ε i z τ') (xp := X_phys)
      (dt := fun ε => deriv (timeChange ε i z) t)
      (skyFn := fun ε x => match normalized ε with
        | (_, _, φ, α, _, Q, _, _, _, _, _) => skyKod φ α Q x v i.2 i.1 (angle ε i z t) i)
      (Ψ := Ψ) v hX0_eq.symm hnp_t.1 hXp_t_an hnp_eps_an hXp_eps_an
      (c4_slice_eps (jetCalc.2.1.2.1 (htc_an t ht))) hAux_an hΨ_an
      (by
        filter_upwards [eventually_eventually_nhds.mpr hΨ_eq_atlas] with p hp
        have hslice : (fun x' => atlasCoord (launchConjugateTransition (Y p.1) (φ₀ p.1))
            (an49MixSky D.pointRadius (launchPulledSky (Y p.1) (Q₀ p.1))
              (an49PulledSkyRep (Y p.1) D.chart (O₀ p.1) (φ₀ p.1) (Q₀ p.1)) x' i.2 i.1 (angle p.1 i z t)) i) =ᶠ[𝓝 p.2]
            fun x' => Ψ (p.1, x') := (continuousAt_const.prodMk continuousAt_id).eventually hp
        unfold skyKod; dsimp only [normalized]
        have hs0 := hslice.self_of_nhds; dsimp only at hs0
        rw [hs0, hslice.fderiv_eq])
      hPos_np hVel_np (hX_eq_an20.mono fun ε hε => hε.2.2.2.2 v)


private theorem c4_single_chart_clause
    (skyHitMod : T_5_9_rehit_sky_hit_v1)
    (hitAtlas : T_4_2_hit_atlas_core)
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1) (hTimeClock : T_6_2_an32_time_clock)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac ρE δ_sm R_sm ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {I E4 : ℂ × MPt → MPt} {dens : ℂ × MPt → ℂ} {M : K5Chart → ℂ × P9Pt → P9Pt}
    {F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (hSel : IsSourceSelectedTractor Λ C R)
    (hη_5b : 0 < η_5b) (hR_hit : 0 < R_hit) (h3RT : 3 * R_hit ≤ T_hit) (hRρ : R_hit < ρ₀)
    (_hδ : 0 < δ) (_hRd : 1 < Rd) (hr : 0 < r) (hrE : r ≤ ρE / 100) (hm : 0 < m)
    (hδ₁ : 0 < δ₁) (hR₁65 : R₁ ≤ 65 / 64) (_hρE : 0 < ρE) (hρ_jacT : ρ_jac ≤ T_hit)
    (hρX_eq : ρX = 600 * δ₁) (hρX_jac : ρX ≤ ρ_jac) (hδ₁R : δ₁ ≤ R_hit)
    (h18R : 18 * δ₁ < R_hit / 5) (h600T : 600 * δ₁ < T_hit) (h5076T : 5076 * δ₁ ≤ T_hit) (h5084E : 5084 * δ₁ < ρE)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hρray : 0 < ρ_ray) (_hρray_lt : ρ_ray < min δ₁ (T_hit / 4))
    (hδsm_lt : δ_sm < min δ (min δ₁ (r / 4))) (hRsm_lt : R_sm < Rd)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀))
    (htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit, γ (0, x, v, t) = x + t • v)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
        (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart))
    (hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hdensA : AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hE4Inv : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE,
      I (ε, E4 (ε, y)) = y ∧ E4 (ε, I (ε, y)) = y ∧ ‖E4 (ε, y)‖ ≤ 2 * ‖y‖ ∧ ‖dens (ε, y) ^ 2 - 1‖ < 1 / 2)
    (hM0 : ∀ i, ∀ z ∈ k5Tube δ Rd, M i (0, z) = generationFlatToPhysical z)
    (hLraw : L.toRawSourceOpticalLift = R.lift) (hLmet : L.metric = g_off) (hLtn : L.toNormal = toNormal)
    (_hAamb : A.ambientRadius = ρ₀) (hAch : A.chartRadius = R_hit) (_hAvel : A.velocityBound = 5)
    (hAtm : A.timeRadius = T_hit) (hAfr : A.frame = fun ε x => F (ε, x)) (hAgeo : A.geodesic = fun ε x v t => γ (ε, x, v, t))
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (hPhysBounds : ∀ i, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρ₀ ∧
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρE ∧
        ‖E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))‖ < ρE ∧
        AnalyticAt ℂ (fun s => dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, s)))) t ∧
        ‖dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2)
    (hThk : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base ε) i false z = M i (ε, z) ∧
      storedMoser (Y_base ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base ε (.moserMultiplier i false) z ≠ 0 ∧
      Y_base ε (.moserMultiplier i false) z * Y_base ε (.moserMultiplier i true) z = 1)
    (hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) true x = I (ε, x) ∧ storedEval (Y_base ε) false x = E4 (ε, x) ∧
      Y_base ε (.density false) x = dens (ε, x) ∧ Y_base ε (.density true) x = (dens (ε, x))⁻¹)
    (hPtAll : ∀ ε ∈ ball (0 : ℂ) η_5b,
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
      let Y := an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)
      let O₀ := fun i j => hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
      let φ₀ := hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let c₀ := hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart φ₀
      let Q₀ := skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let normalized : RayTuple K5Chart :=
        (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀,
          fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier Y φ₀ c₀,
          an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀),
          fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D Y ∧
      IsPushedForwardSkies D Y (generationPhysicalRay P Λ L A ε) normalized)
    (hFields : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i w ∧
      ‖ft2RayBase i w‖ + (2 * ρ_ray) * ‖ft2RayDir i w‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
        R.lift.rayPoint 0 i w t = ft2RayPoint i w t) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, w) ∧
      L.physicalHitTime 0 i w = 0 ∧
      L.chartToPhysical 0 i w = generationFlatToPhysical w ∧
      L.affineSlope 0 i w = generationHilbertFrameSign i)
    (hPush : ∀ i, ∀ z ∈ C.chart i,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ < r / 4 ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ
        R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧
        s 0 t ∈ ball (0 : ℂ) T_hit ∧
        AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
              canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (fun u => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
                canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), u))
                (s ε t) a))
    (i : K5Chart) {z : P9Pt} (hz : z ∈ C.chart i) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
    let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
      (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
      (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
        F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
      (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
    let O₀ : ℂ → K5Chart → K5Chart → Set P9Pt := fun ε l k =>
      hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart l) (P.physicalChart k)
    let φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
      hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let c₀ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
      hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart (φ₀ ε)
    let Q₀ : ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun ε =>
      skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let normalized : ℂ → RayTuple K5Chart := fun ε =>
      (D.chart, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε), launchConjugateTransition (Y ε) (φ₀ ε),
        fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε),
        an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε)) (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε)),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
    let timeChange := p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R
    let angle := p59RehitAngle P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) L R
    let storedZ := fun ε l z' => storedMoser (Y ε) l true (L.chartToPhysical ε l z')
    let normalizedPoint := fun ε l z' t => storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε l z' t))
    let densityChange := fun ε l z' t => Y ε (.density false) (normalizedPoint ε l z' t) / L.density ε (L.rayPoint ε l z' t)
    let clockUnit := fun ε l z' => p59UnitOrOne (deriv (timeChange ε l z') (L.physicalHitTime ε l z'))
    let rootUnit := fun ε l z' => p59UnitOrOne (densityChange ε l z' (L.physicalHitTime ε l z'))
    let τ := L.physicalHitTime 0 i z
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ 0 ∈ U ∧ τ ∈ U ∧
      jetTrunc N (fun ε => timeChange ε i z (L.physicalHitTime ε i z)) = 0 ∧
      jetTrunc N (fun ε => (clockUnit ε i z : ℂ)) =
        jetTrunc N (fun ε => deriv (timeChange ε i z) (L.physicalHitTime ε i z)) ∧
      jetTrunc N (fun ε => (rootUnit ε i z : ℂ)) =
        jetTrunc N (fun ε => densityChange ε i z (L.physicalHitTime ε i z)) ∧
      ∀ t ∈ U,
        (∀ q : Fin 5, jetTrunc N (fun ε => match normalized ε with
          | (_, _, φ, _, _, Q, _, _, _, _, _) =>
            atlasCoord φ (Q (normalizedPoint ε i z t) i.2 i.1 (angle ε i z t)) i q) =
          jetTrunc N (fun ε => storedZ ε i z q)) ∧
        ∀ v : MPt,
          jetTrunc N (fun ε => metricPair (generationAuxMetric (Y ε) (L.metric ε) (normalizedPoint ε i z t))
            (deriv (normalizedPoint ε i z) t) v) =
          jetTrunc N (fun ε => match normalized ε with
            | (_, _, φ, α, _, Q, _, _, _, _, _) =>
              deriv (timeChange ε i z) t *
                skyKod φ α Q (normalizedPoint ε i z t) v i.2 i.1 (angle ε i z t) i) := by
  intro D Y O₀ φ₀ c₀ Q₀ normalized timeChange angle storedZ normalizedPoint densityChange clockUnit rootUnit τ
  have hz_sm : z ∈ k5Tube δ_sm R_sm := hChart i hz
  have hz_D : z ∈ k5Tube δ Rd :=
    ⟨hz_sm.1.trans (hδsm_lt.trans_le (min_le_left _ _)),
     hz_sm.2.1.trans (hδsm_lt.trans_le (min_le_left _ _)),
     hz_sm.2.2.1.trans (hδsm_lt.trans_le (min_le_left _ _)),
     hz_sm.2.2.2.1.trans hRsm_lt, hz_sm.2.2.2.2.trans hRsm_lt⟩
  have hF_z := hFields i z hz_sm
  have hP_z := hPush i z hz
  have hτ0 : τ = 0 := hF_z.2.2.2.2.2.2.1
  have hw_phys0 : L.chartToPhysical 0 i z = generationFlatToPhysical z := hF_z.2.2.2.2.2.2.2.1
  have hw0_tube : L.chartToPhysical 0 i z ∈ launchPhysicalTube δ₁ R₁ := by
    rw [hw_phys0, ← hM0 i z hz_D, ← (hThk 0 (mem_ball_self hη_5b) i z (self_subset_thickening hm _ hz_D)).1]
    exact (hThk 0 (mem_ball_self hη_5b) i z (self_subset_thickening hm _ hz_D)).2.1
  -- Moser joint right inverse at (0, generationFlatToPhysical z)
  have hMR := c4_moser_joint_right_inv compInv hη_5b (fun _ => rfl) (fun _ _ => self_subset_thickening hm _) hAn
    (fun l y hy => by
      change storedMoser (Y_base 0) l false y = generationFlatToPhysical y
      rw [(hThk 0 (mem_ball_self hη_5b) l y (self_subset_thickening hm _ hy)).1, hM0 l y hy])
    (fun ε hε l y hy => c4_presMoser_left (hPtAll ε hε).1 hy) i hz_D
  have hw_an : ∀ q, AnalyticAt ℂ (fun ε => L.chartToPhysical ε i z q) 0 := fun q =>
    c4_slice_eps (hF_z.2.2.2.2.1 q)
  have hsz_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      storedZ ε i z ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (storedZ ε i z) = L.chartToPhysical ε i z := by
    have ht : Tendsto (fun ε : ℂ => (ε, L.chartToPhysical ε i z)) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), generationFlatToPhysical z)) := by
      rw [← hw_phys0]; exact (continuousAt_id.prodMk (AnalyticAt.pi hw_an).continuousAt).tendsto
    exact ht.eventually hMR.2
  have hsz0 : storedZ 0 i z = z := by
    change storedMoser (Y 0) i true (L.chartToPhysical 0 i z) = z
    rw [hw_phys0]; exact hMR.1
  have hsz_an : ∀ q, AnalyticAt ℂ (fun ε => storedZ ε i z q) 0 := fun q =>
    c4_slice_curve (c4_stored_an_moser hAn i true q (self_subset_thickening hm _ hw0_tube)) (AnalyticAt.pi hw_an) rfl
  -- Clock joint analyticity
  have hρX0 : 0 < ρX := by linarith
  obtain ⟨η_c, hη_c, hη_c_le, hΦ_an, hClk_an, hClk_eq⟩ :=
    c4_single_chart_clock_an hClockFam hClock1 jetCalc hη_5b hρX0 hρX_jac hρ_jacT hδ₁R hcanonδ
      hFA hγA (fun ε hε => Or.inr fun c w hwc => (hHitAt ε hε).1.2.2.2.2.2.2.2.1 c _ (hitDir w) hwc.1 hwc.2.1 hwc.2.2)
      hE4A hdensA (fun l q hq t ht => let hp := hPhysBounds l q hq t ht; ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2⟩)
      (fun ε hε x => ⟨(hEvEq ε hε x).2.1, (hEvEq ε hε x).2.2.1⟩)
      hw_an hw0_tube hsz_ev
  -- Choose small radius ρ_u > 0 so ball 0 ρ_u stays inside all domains
  let ρ_u : ℝ := min ρ_ray (min (r / (100 * (‖ft2RayDir i z‖ + 1))) (δ₁ / 10))
  have hρ_u : 0 < ρ_u := lt_min hρray (lt_min (div_pos hr (by positivity)) (by linarith))
  have hρu_ray : ρ_u ≤ ρ_ray := min_le_left _ _
  have hρu_r : ρ_u ≤ r / (100 * (‖ft2RayDir i z‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hρu_δ : ρ_u ≤ δ₁ / 10 := (min_le_right _ _).trans (min_le_right _ _)
  -- Flat offset = id on ball 0 ρ_ray
  have hflatOff := c4_flat_offset_eq_id jetCalc hSel hRρ hρray (fun x hx => (hFlat0 x hx).2.2) hz hF_z.1
    (fun t ht => (hF_z.2.2.1 t ht).2) hF_z.2.1
  let s_fn : ℂ → ℂ → ℂ := fun ε τ' => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ'
  have hs0_eq : ∀ t ∈ ball (0 : ℂ) ρ_ray, s_fn 0 t = generationHilbertFrameSign i * t := fun t ht => by
    unfold s_fn p59PhysicalAffineParam
    rw [hF_z.2.2.2.2.2.2.1, hF_z.2.2.2.2.2.2.2.2, (hflatOff t ht).2, (hflatOff 0 (mem_ball_self hρray)).2, sub_zero]
  have hs_hit0 : ∀ ε, s_fn ε (L.physicalHitTime ε i z) = 0 := fun ε => by
    unfold s_fn p59PhysicalAffineParam; rw [sub_self, mul_zero]
  -- timeChange at physicalHitTime = 0 identically near ε = 0
  have htc_hit0 : ∀ᶠ ε in 𝓝 (0 : ℂ), timeChange ε i z (L.physicalHitTime ε i z) = 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_c)] with ε hε
    change an20ChartUnit (Y ε) i (storedZ ε i z) *
      an20Clock1 (an20Rate (Y ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v t => γ (ε, x, v, t)) (Y ε) i (storedZ ε i z))) (s_fn ε (L.physicalHitTime ε i z)) = 0
    rw [hs_hit0 ε]
    let ψ : ℂ → ℂ := fun u => dens (ε, E4 (ε, γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
      canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), u))) ^ 2
    have h1 := (hClk_eq ε hε).2 0 (mem_ball_self hρX0)
    have hclk0 := (hClock1 (f := ψ) hρX0
      (fun s hs => (c4_comp ((hΦ_an (ε, s) ⟨hε, hs⟩).pow 2)
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt)
      (fun s hs => (hPhysBounds i (ε, L.chartToPhysical ε i z) ⟨ball_subset_ball hη_c_le hε, (hClk_eq ε hε).1⟩ s
        (ball_subset_ball hρX_jac hs)).2.2.2.2)).1
    change an20ChartUnit (Y_base ε) i (storedZ ε i z) *
      an20Clock1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v t => γ (ε, x, v, t)) (Y_base ε) i (storedZ ε i z))) 0 = 0
    rw [h1, hclk0, mul_zero]
  -- Joint analyticity of timeChange (ε, t) at (0, t) for all t ∈ ball 0 ρ_u
  have hai_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y_base ε) i (storedZ ε i z)) 0 :=
    analyticAt_const.fun_mul (c4_slice_curve (c4_stored_an_moserMul hAn i false (self_subset_thickening hm _ hz_D))
      (AnalyticAt.pi hsz_an) hsz0)
  have hai0_ne : an20ChartUnit (Y_base 0) i (storedZ 0 i z) ≠ 0 := by
    rw [hsz0]; exact mul_ne_zero (c4_sign_ne i) (hThk 0 (mem_ball_self hη_5b) i z (self_subset_thickening hm _ hz_D)).2.2.1
  have htc_an : ∀ t ∈ ball (0 : ℂ) ρ_u, AnalyticAt ℂ (fun p : ℂ × ℂ => timeChange p.1 i z p.2) (0, t) := by
    intro t ht
    have ht_ray : t ∈ ball (0 : ℂ) ρ_ray := ball_subset_ball hρu_ray ht
    have hs_an := (hP_z.2.2 t ht_ray).2.2.1
    have hs0_lt : ‖s_fn 0 t‖ < ρX := by
      rw [hs0_eq t ht_ray, norm_mul, c4_sign_norm, one_mul]
      have : ‖t‖ < ρ_u := mem_ball_zero_iff.mp ht
      linarith
    have hclk_p : AnalyticAt ℂ (fun p : ℂ × ℂ => an20ChartUnit (Y_base p.1) i (storedZ p.1 i z) *
        an20Clock1 (fun u => (dens (p.1, E4 (p.1, γ (p.1, hitBase (P.physicalChart i) (L.chartToPhysical p.1 i z),
          canonDir (fun x => F (p.1, x)) (P.physicalChart i) (L.chartToPhysical p.1 i z), u)))) ^ 2) (s_fn p.1 p.2)) (0, t) :=
      (c4_comp hai_an analyticAt_fst rfl).fun_mul (c4_comp (hClk_an (0, s_fn 0 t) ⟨mem_ball_self hη_c, mem_ball_zero_iff.mpr hs0_lt⟩)
        (analyticAt_fst.prod hs_an) rfl)
    refine hclk_p.congr ?_
    have hs_ball : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), s_fn p.1 p.2 ∈ ball (0 : ℂ) ρX :=
      hs_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hs0_lt))
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hη_c), hs_ball] with p hpη hps
    change an20ChartUnit (Y_base p.1) i (storedZ p.1 i z) * _ =
      an20ChartUnit (Y_base p.1) i (storedZ p.1 i z) *
        an20Clock1 (an20Rate (Y_base p.1) (an20PhysRay P.physicalChart (fun x => F (p.1, x))
          (fun x v s => γ (p.1, x, v, s)) (Y_base p.1) i (storedZ p.1 i z))) (s_fn p.1 p.2)
    rw [(hClk_eq p.1 hpη).2 (s_fn p.1 p.2) hps]
  -- Nonvanishing of deriv (timeChange 0 i z) 0 and densityChange 0 i z 0
  have htHit_an : AnalyticAt ℂ (fun ε => L.physicalHitTime ε i z) 0 := c4_slice_eps hF_z.2.2.2.1
  have htc_d0_ne : deriv (timeChange 0 i z) (L.physicalHitTime 0 i z) ≠ 0 := by
    rw [hF_z.2.2.2.2.2.2.1]
    have hclk_ev : timeChange 0 i z =ᶠ[𝓝 (0 : ℂ)] fun t =>
        an20ChartUnit (Y_base 0) i (storedZ 0 i z) *
          an20Clock1 (fun u => (dens (0, E4 (0, γ (0, hitBase (P.physicalChart i) (L.chartToPhysical 0 i z),
            canonDir (fun x => F (0, x)) (P.physicalChart i) (L.chartToPhysical 0 i z), u)))) ^ 2)
            (generationHilbertFrameSign i * t) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_u)] with t ht
      have ht_ray := ball_subset_ball hρu_ray ht
      have hs0_lt : ‖s_fn 0 t‖ < ρX := by rw [hs0_eq t ht_ray, norm_mul, c4_sign_norm, one_mul]; linarith [mem_ball_zero_iff.mp ht]
      change an20ChartUnit (Y_base 0) i (storedZ 0 i z) *
        an20Clock1 (an20Rate (Y_base 0) (an20PhysRay P.physicalChart (fun x => F (0, x))
          (fun x v s => γ (0, x, v, s)) (Y_base 0) i (storedZ 0 i z))) (s_fn 0 t) = _
      rw [(hClk_eq 0 (mem_ball_self hη_c)).2 (s_fn 0 t) (mem_ball_zero_iff.mpr hs0_lt), hs0_eq t ht_ray]
    rw [hclk_ev.deriv_eq]
    let ψ0 : ℂ → ℂ := fun u => dens (0, E4 (0, γ (0, hitBase (P.physicalChart i) (L.chartToPhysical 0 i z),
      canonDir (fun x => F (0, x)) (P.physicalChart i) (L.chartToPhysical 0 i z), u))) ^ 2
    have hΦ0 := hClock1 (f := ψ0) hρX0
      (fun s hs => (c4_comp ((hΦ_an (0, s) ⟨mem_ball_self hη_c, hs⟩).pow 2)
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt)
      (fun s hs => (hPhysBounds i (0, L.chartToPhysical 0 i z) ⟨mem_ball_self hη_5b, hw0_tube⟩ s
        (ball_subset_ball hρX_jac hs)).2.2.2.2)
    have hd1 : HasDerivAt (fun t : ℂ => an20Clock1 ψ0 (generationHilbertFrameSign i * t))
        (ψ0 0 * generationHilbertFrameSign i) 0 := by
      have h1 : HasDerivAt (an20Clock1 ψ0) (ψ0 0) (generationHilbertFrameSign i * 0) := by
        rw [mul_zero]; exact hΦ0.2.1 0 (mem_ball_self hρX0)
      have h2 := h1.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (generationHilbertFrameSign i))
      rw [mul_one] at h2
      exact h2
    rw [(hd1.const_mul (an20ChartUnit (Y_base 0) i (storedZ 0 i z))).deriv]
    have hdens_ne : dens (0, E4 (0, γ (0, hitBase (P.physicalChart i) (L.chartToPhysical 0 i z),
        canonDir (fun x => F (0, x)) (P.physicalChart i) (L.chartToPhysical 0 i z), 0))) ≠ 0 := by
      intro h0
      have hb := (hPhysBounds i (0, L.chartToPhysical 0 i z) ⟨mem_ball_self hη_5b, hw0_tube⟩ 0 (mem_ball_self (by linarith))).2.2.2.2
      rw [h0] at hb; norm_num at hb
    exact mul_ne_zero hai0_ne (mul_ne_zero (pow_ne_zero 2 hdens_ne) (c4_sign_ne i))
  have hclk_unit_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (clockUnit ε i z : ℂ) = deriv (timeChange ε i z) (L.physicalHitTime ε i z) := by
    have hd_an : AnalyticAt ℂ (fun ε => deriv (timeChange ε i z) (L.physicalHitTime ε i z)) 0 :=
      c4_slice_curve (c4_param_deriv_an jetCalc (htc_an 0 (mem_ball_self hρ_u))) htHit_an hF_z.2.2.2.2.2.2.1
    filter_upwards [hd_an.continuousAt.eventually_ne htc_d0_ne] with ε hne
    simp [clockUnit, p59UnitOrOne, hne]
  have hnp_an : ∀ t ∈ ball (0 : ℂ) ρ_u,
      AnalyticAt ℂ (fun p : ℂ × ℂ => normalizedPoint p.1 i z p.2) (0, t) ∧
      ‖toNormal 0 (R.lift.rayPoint 0 i z t)‖ < r / 3 ∧
      ‖normalizedPoint 0 i z t‖ < r := by
    intro t ht
    have ht_ray := ball_subset_ball hρu_ray ht
    have htn : ‖t‖ < ρ_u := mem_ball_zero_iff.mp ht
    have hbase_r : ‖ft2RayBase i z‖ < r / 4 := hP_z.2.1
    have hrp0 : ‖R.lift.rayPoint 0 i z t‖ < R_hit := by
      rw [(hF_z.2.2.1 t ht_ray).2]
      calc ‖ft2RayBase i z + t • ft2RayDir i z‖
          ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by
            have : ‖t‖ ≤ 2 * ρ_ray := by linarith [hρu_ray]
            linarith [mul_le_mul_of_nonneg_right this (norm_nonneg (ft2RayDir i z))]
        _ < R_hit := hF_z.2.1
    have htn0_eq : toNormal 0 (R.lift.rayPoint 0 i z t) = ft2RayPoint i z t := by
      rw [(hF_z.2.2.1 t ht_ray).2]; exact (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans (by rw [← (hF_z.2.2.1 t ht_ray).2]; exact hrp0) hRρ))).2.1
    have htn0_r3 : ‖toNormal 0 (R.lift.rayPoint 0 i z t)‖ < r / 3 := by
      rw [htn0_eq]
      have h1 : ρ_u * ‖ft2RayDir i z‖ ≤ r / 100 := by
        calc ρ_u * ‖ft2RayDir i z‖
            ≤ (r / (100 * (‖ft2RayDir i z‖ + 1))) * (‖ft2RayDir i z‖ + 1) :=
              mul_le_mul hρu_r (by linarith) (norm_nonneg _) (div_nonneg hr.le (by positivity))
          _ = r / 100 := by field_simp
      calc ‖ft2RayBase i z + t • ft2RayDir i z‖
          ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖ft2RayBase i z‖ + ρ_u * ‖ft2RayDir i z‖ := by linarith [mul_le_mul_of_nonneg_right htn.le (norm_nonneg (ft2RayDir i z))]
        _ < r / 3 := by linarith
    have hrp_an : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2) (0, t) :=
      AnalyticAt.pi fun b => c4_comp ((hF_z.2.2.1 t ht_ray).1 b)
        (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
    have htn_an : AnalyticAt ℂ (fun p : ℂ × ℂ => toNormal p.1 (R.lift.rayPoint p.1 i z p.2)) (0, t) :=
      c4_comp (htoNormalA _ ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr (lt_trans hrp0 hRρ)⟩)
        (analyticAt_fst.prod hrp_an) rfl
    have hE4_an : AnalyticAt ℂ (fun p : ℂ × ℂ => E4 (p.1, toNormal p.1 (R.lift.rayPoint p.1 i z p.2))) (0, t) :=
      c4_comp (hE4A _ ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr (by linarith)⟩)
        (analyticAt_fst.prod htn_an) rfl
    have hnp_eq : (fun p : ℂ × ℂ => normalizedPoint p.1 i z p.2) =ᶠ[𝓝 (0, t)]
        fun p => E4 (p.1, toNormal p.1 (R.lift.rayPoint p.1 i z p.2)) := by
      filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hη_5b)] with p hp
      change storedEval (Y_base p.1) false (L.toNormal p.1 (L.rayPoint p.1 i z p.2)) = _
      rw [hLtn, hLraw, (hEvEq p.1 hp _).2.1]
    have hnp0_lt : ‖normalizedPoint 0 i z t‖ < r := by
      have h0 : normalizedPoint 0 i z t = E4 (0, toNormal 0 (R.lift.rayPoint 0 i z t)) := hnp_eq.self_of_nhds
      rw [h0]
      have h1 := (hE4Inv 0 (mem_ball_self hη_5b) _ (mem_ball_zero_iff.mpr (by linarith))).2.2.1
      linarith
    exact ⟨hE4_an.congr hnp_eq.symm, htn0_r3, hnp0_lt⟩
  have hroot_unit_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (rootUnit ε i z : ℂ) = densityChange ε i z (L.physicalHitTime ε i z) := by
    have hnp0 := hnp_an 0 (mem_ball_self hρ_u)
    have hnum_an : AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 (.density false) (normalizedPoint p.1 i z p.2)) (0, 0) :=
      c4_comp (c4_stored_an_density hAn false (self_subset_thickening hm _ (mem_ball_zero_iff.mpr hnp0.2.2)))
        (analyticAt_fst.prod hnp0.1) rfl
    have hden_an : AnalyticAt ℂ (fun p : ℂ × ℂ => L.density p.1 (L.rayPoint p.1 i z p.2)) (0, 0) := by
      have h1 := (hSel i z hz).2.2.2.2.2.2.2.2.2 0 (hF_z.1 (mem_ball_self hρray))
      simpa only [hLraw, sourceRayDensity] using h1.1
    have hden0_ne : L.density 0 (L.rayPoint 0 i z 0) ≠ 0 := by
      rw [hLraw]; change sourceRayDensity R.lift 0 i z 0 ≠ 0
      rw [(hflatOff 0 (mem_ball_self hρray)).1]; exact one_ne_zero
    have hdc_an : AnalyticAt ℂ (fun ε => densityChange ε i z (L.physicalHitTime ε i z)) 0 :=
      c4_slice_curve (hnum_an.fun_div hden_an hden0_ne) htHit_an hF_z.2.2.2.2.2.2.1
    have hdc0_ne : densityChange 0 i z (L.physicalHitTime 0 i z) ≠ 0 := by
      rw [hF_z.2.2.2.2.2.2.1]
      apply div_ne_zero _ hden0_ne
      change Y_base 0 (.density false) (normalizedPoint 0 i z 0) ≠ 0
      rw [(hEvEq 0 (mem_ball_self hη_5b) _).2.2.1]
      intro h0
      have hb := (hE4Inv 0 (mem_ball_self hη_5b) _ (mem_ball_zero_iff.mpr (by linarith [hnp0.2.2]))).2.2.2
      rw [h0] at hb; norm_num at hb
    filter_upwards [hdc_an.continuousAt.eventually_ne hdc0_ne] with ε hne
    simp [rootUnit, p59UnitOrOne, hne]
  refine ⟨ball (0 : ℂ) ρ_u, isOpen_ball, (convex_ball (0 : ℂ) ρ_u).isPreconnected, mem_ball_self hρ_u,
    by rw [hτ0]; exact mem_ball_self hρ_u,
    (c4_jt_congr jetCalc N htc_hit0).trans (c4_jt_zero jetCalc N),
    c4_jt_congr jetCalc N hclk_unit_ev,
    c4_jt_congr jetCalc N hroot_unit_ev, fun t ht => ?_⟩
  exact c4_single_chart_point_clause skyHitMod hitAtlas jetCalc hClock1 hTimeClock compCong hP hη_5b hR_hit h3RT hRρ hrE hm hδ₁ hR₁65 hρ_jacT
    hρX_eq hρX_jac hδ₁R h18R h600T h5076T h5084E hcanonδ hgA htoNormalA hFlat0 hF0 hγ0 hFA hγA
    hHitAt hE4A hE4Inv hLraw hLmet hLtn hAch hAtm hAfr hAgeo hAn hPhysBounds hThk hEvEq hPtAll
    i hz_D hF_z hP_z hw_phys0 hw0_tube hw_an hρX0 hη_c hη_c_le hρu_ray hρu_δ
    hMR.2 hsz_ev hsz0 hsz_an (fun ε hε => (hClk_eq ε hε).1) hs0_eq hai_an hai0_ne htc_an hnp_an t ht


theorem S_5_9_rehit_chart_comparison_v1_v1
    (skyHitMod : T_5_9_rehit_sky_hit_v1)
    (hitAtlas : T_4_2_hit_atlas_core)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1)
    (hTimeClock : T_6_2_an32_time_clock)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent) :
    T_5_9_rehit_chart_comparison_v1 :=
  c4_single_chart_clause skyHitMod hitAtlas jetCalc hClockFam hClock1 hTimeClock compInv compCong

end ProjectiveTwistorEinsteinGerms.Cards

end
