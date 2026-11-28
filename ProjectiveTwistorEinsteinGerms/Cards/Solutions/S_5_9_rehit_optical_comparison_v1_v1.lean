module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_optical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_chart_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_overlap_factors_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_at_selected_rehit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_residual_of_physical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an18_clock_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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


private theorem c4_sign_sq (i : K5Chart) : generationHilbertFrameSign i ^ 2 = 1 := by
  unfold generationHilbertFrameSign; split_ifs <;> norm_num


private theorem c4_sign_norm (i : K5Chart) : ‖generationHilbertFrameSign i‖ = 1 := by
  unfold generationHilbertFrameSign; split_ifs <;> simp


private theorem c4_jt_congr (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g :=
  jetCalc.1.2.1 N h


private theorem c4_jt_zero (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ) :
    jetTrunc N (fun _ : ℂ => (0 : ℂ)) = 0 :=
  jetCalc.1.2.2.2.1 N


private theorem c4_jt_one (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ) :
    jetTrunc N (fun _ : ℂ => (1 : ℂ)) = 1 :=
  jetCalc.1.2.2.2.2.1 N


private theorem c4_jt_add (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε + g ε) = jetTrunc N f + jetTrunc N g :=
  jetCalc.1.2.2.2.2.2.1 N hf hg


private theorem c4_jt_mul (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε * g ε) = jetTrunc N f * jetTrunc N g :=
  jetCalc.1.2.2.2.2.2.2.1 N hf hg


private theorem c4_jt_sub (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g :=
  jetCalc.1.2.2.2.2.2.2.2.2.1 N hf hg


private theorem c4_jt_sum (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc N (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc N (f a) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.1 N s f hf


private theorem c4_jt_inv_mul (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 ≠ 0) :
    jetTrunc N (fun ε => (f ε)⁻¹) * jetTrunc N f = 1 ∧
      jetTrunc N f * jetTrunc N (fun ε => (f ε)⁻¹) = 1 :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.1 N hf h0


private theorem c4_jt_inv_congr (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h0 : f 0 ≠ 0)
    (heq : jetTrunc N f = jetTrunc N g) :
    jetTrunc N (fun ε => (f ε)⁻¹) = jetTrunc N (fun ε => (g ε)⁻¹) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.1 N hf hg h0 heq


private theorem c4_jt_div (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) :
    jetTrunc N (fun ε => f ε / g ε) = jetTrunc N f * jetTrunc N (fun ε => (g ε)⁻¹) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.1 N hf hg h0


private theorem c4_jt_eval_zero (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (h : jetTrunc N f = jetTrunc N g) : f 0 = g 0 := by
  have h0 := (jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N f g).mp h 0 (Nat.zero_le N)
  simpa [ampTaylorCoeff] using h0


private theorem c4_jt_eval_zero_of_zero (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f : ℂ → ℂ} (h : jetTrunc N f = 0) : f 0 = 0 := by
  have h0 := (jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N f).mp h 0 (Nat.zero_le N)
  simpa [ampTaylorCoeff] using h0


private theorem c4_jt_pow2 (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc N (fun ε => f ε ^ 2) = jetTrunc N f ^ 2 := by
  have hsq : (fun ε => f ε ^ 2) = fun ε => f ε * f ε := funext fun ε => sq (f ε)
  rw [hsq, c4_jt_mul jetCalc N hf hf, sq]


private theorem c4_jt_ball_const (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ × ℂ → ℂ}
    (hF : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ F (0, t))
    (h0 : jetTrunc N (fun ε => F (ε, 0)) = 0)
    (hd : ∀ t ∈ ball (0 : ℂ) ρ, jetTrunc N (fun ε => deriv (fun s => F (ε, s)) t) = 0) :
    ∀ t ∈ ball (0 : ℂ) ρ, jetTrunc N (fun ε => F (ε, t)) = 0 :=
  jetCalc.2.1.2.2.2.2.2.1 N hρ hF h0 hd


private theorem c4_jt_comp_zero_1d (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    (H : ℂ × ℂ → ℂ) (τ : ℂ → ℂ) (hH : AnalyticAt ℂ H (0, τ 0)) (hτ : AnalyticAt ℂ τ 0)
    (hzero : ∀ᶠ t in 𝓝 (τ 0), jetTrunc N (fun ε => H (ε, t)) = 0) :
    jetTrunc N (fun ε => H (ε, τ ε)) = 0 :=
  jetCalc.2.1.2.2.2.2.2.2.2.2.1 N H τ hH hτ hzero


private theorem c4_jt_comp_eq_1d (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {F G : ℂ × ℂ → ℂ} {τ : ℂ → ℂ}
    (hF : AnalyticAt ℂ F (0, τ 0)) (hG : AnalyticAt ℂ G (0, τ 0)) (hτ : AnalyticAt ℂ τ 0)
    (heq : ∀ᶠ t in 𝓝 (τ 0), jetTrunc N (fun ε => F (ε, t)) = jetTrunc N (fun ε => G (ε, t))) :
    jetTrunc N (fun ε => F (ε, τ ε)) = jetTrunc N (fun ε => G (ε, τ ε)) := by
  have hH0 : ∀ᶠ t in 𝓝 (τ 0), jetTrunc N (fun ε => F (ε, t) - G (ε, t)) = 0 := by
    filter_upwards [heq,
      ((continuousAt_const.prodMk continuousAt_id).eventually hF.eventually_analyticAt),
      ((continuousAt_const.prodMk continuousAt_id).eventually hG.eventually_analyticAt)] with t ht hFt hGt
    have hF1 : AnalyticAt ℂ (fun ε => F (ε, t)) 0 :=
      hFt.comp (f := fun ε : ℂ => (ε, t)) (analyticAt_id.prod analyticAt_const)
    have hG1 : AnalyticAt ℂ (fun ε => G (ε, t)) 0 :=
      hGt.comp (f := fun ε : ℂ => (ε, t)) (analyticAt_id.prod analyticAt_const)
    rw [c4_jt_sub jetCalc N hF1 hG1, ht, sub_self]
  have hsub := c4_jt_comp_zero_1d jetCalc N (fun p => F p - G p) τ (hF.fun_sub hG) hτ hH0
  have hFτ : AnalyticAt ℂ (fun ε => F (ε, τ ε)) 0 := hF.comp (f := fun ε : ℂ => (ε, τ ε)) (analyticAt_id.prod hτ)
  have hGτ : AnalyticAt ℂ (fun ε => G (ε, τ ε)) 0 := hG.comp (f := fun ε : ℂ => (ε, τ ε)) (analyticAt_id.prod hτ)
  rw [c4_jt_sub jetCalc N hFτ hGτ] at hsub
  exact sub_eq_zero.mp hsub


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


private theorem c4_snd_fst {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (p : E × F × G) : AnalyticAt ℂ (fun u : E × F × G => u.2.1) p :=
  analyticAt_fst.comp analyticAt_snd


private theorem c4_snd_snd {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (p : E × F × G) : AnalyticAt ℂ (fun u : E × F × G => u.2.2) p :=
  analyticAt_snd.comp analyticAt_snd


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


private theorem c4_comp_congr_fg (compCong : T_6_jet_multivariate_comp_congruent)
    {ι : Type} [Fintype ι] (N : ℕ)
    (F G : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ) (y₀ : ι → ℂ) (hY0 : Y 0 = y₀)
    (hY : ∀ a, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (hF : AnalyticAt ℂ F (0, y₀)) (hG : AnalyticAt ℂ G (0, y₀))
    (heq : ∀ᶠ y in 𝓝 y₀, jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y))) :
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε => G (ε, Y ε)) := by
  subst hY0
  exact compCong ι N F G Y Y (AnalyticAt.pi hY) (AnalyticAt.pi hY) hF hG heq rfl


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


private theorem c4_stored_an_contact {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) (q : Fin 5) {x : P9Pt} (hx : x ∈ D.parent (.contact i j q)) :
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 (.contact i j q) p.2) (0, x) :=
  let h : componentAnalyticOn (E := P9Pt) (Set.univ : Set (GenerationParam 0)) 0
      (D.parent (.contact i j q)) (fun _ ε => Y ε (.contact i j q)) := hAn (.contact i j q)
  c4_joint_analyticAt_zero h hx


private theorem c4_stored_an_mul {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) (inv : Bool) {x : P9Pt} (hx : x ∈ D.parent (.multiplier i j inv)) :
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 (.multiplier i j inv) p.2) (0, x) :=
  let h : componentAnalyticOn (E := P9Pt) (Set.univ : Set (GenerationParam 0)) 0
      (D.parent (.multiplier i j inv)) (fun _ ε => Y ε (.multiplier i j inv)) :=
    hAn (.multiplier i j inv)
  c4_joint_analyticAt_zero h hx


private theorem c4_stored_an_hitTime {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) {x : P9Pt} (hx : x ∈ D.parent (.hitTime i j)) :
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 (.hitTime i j) p.2) (0, x) :=
  let h : componentAnalyticOn (E := P9Pt) (Set.univ : Set (GenerationParam 0)) 0
      (D.parent (.hitTime i j)) (fun _ ε => Y ε (.hitTime i j)) := hAn (.hitTime i j)
  c4_joint_analyticAt_zero h hx


private theorem c4_stored_an_cauchy {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i : K5Chart) (q : Fin 2) {x : P9Pt} (hx : x ∈ D.parent (.cauchy i q)) :
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 (.cauchy i q) p.2) (0, x) :=
  let h : componentAnalyticOn (E := P9Pt) (Set.univ : Set (GenerationParam 0)) 0
      (D.parent (.cauchy i q)) (fun _ ε => Y ε (.cauchy i q)) := hAn (.cauchy i q)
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


private theorem c4_mat_of_col0_entry01_det {R : Type*} [CommRing R]
    (F : Matrix (Fin 2) (Fin 2) R) (s0 s0i ds0 st sti dst α : R)
    (hs0 : s0 * s0i = 1) (hst : st * sti = 1)
    (hdet : F 0 0 * F 1 1 - F 0 1 * F 1 0 = 1)
    (hcol0 : F 0 0 * s0 + F 0 1 * ds0 = st)
    (hcol1 : F 1 0 * s0 + F 1 1 * ds0 = dst)
    (h01 : F 0 1 = s0 * st * α) :
    F = !![st, st * α; dst, dst * α + sti] * !![s0i, 0; -ds0, s0] := by
  have hF00 : F 0 0 = st * s0i - st * α * ds0 := by
    linear_combination s0i * hcol0 - (F 0 0) * hs0 - (s0i * ds0) * h01 - (α * ds0 * st) * hs0
  have hF11 : F 1 1 = s0 * (dst * α + sti) := by
    have hstF11 : st * F 1 1 = s0 + s0 * st * α * dst := by
      linear_combination s0 * hdet - (F 1 1) * hcol0 + (F 0 1) * hcol1 + dst * h01
    linear_combination sti * hstF11 - (F 1 1) * hst + (s0 * α * dst) * hst
  have hF10 : F 1 0 = dst * s0i - (dst * α + sti) * ds0 := by
    linear_combination s0i * hcol1 - (F 1 0) * hs0 - (s0i * ds0) * hF11 - (ds0 * (dst * α + sti)) * hs0
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hF00]; ring
  · rw [h01]; ring
  · rw [hF10]; ring
  · rw [hF11]; ring


private theorem c4_frame_sandwich {R : Type*} [CommRing R]
    (s1i s1ii ds1i s1j s1ji ds1j s2i s2ii ds2i s2j s2ji ds2j : R)
    (αi αj ατ Ci Cii Cj Cji csrc : R)
    (hs1i : s1i * s1ii = 1) (hs1j : s1j * s1ji = 1) (hs2i : s2i * s2ii = 1)
    (hCi : Ci * Cii = 1) (_hCj : Cj * Cji = 1) :
    let P0_1i : Matrix (Fin 2) (Fin 2) R := !![s1i, 0; ds1i, s1ii]
    let P0_1iI : Matrix (Fin 2) (Fin 2) R := !![s1ii, 0; -ds1i, s1i]
    let P0_1j : Matrix (Fin 2) (Fin 2) R := !![s1j, 0; ds1j, s1ji]
    let P0_1jI : Matrix (Fin 2) (Fin 2) R := !![s1ji, 0; -ds1j, s1j]
    let P0_2i : Matrix (Fin 2) (Fin 2) R := !![s2i, 0; ds2i, s2ii]
    let P0_2iI : Matrix (Fin 2) (Fin 2) R := !![s2ii, 0; -ds2i, s2i]
    let P0_2j : Matrix (Fin 2) (Fin 2) R := !![s2j, 0; ds2j, s2ji]
    let Fi : Matrix (Fin 2) (Fin 2) R := P0_2i * !![1, αi; 0, Cii] * P0_1iI
    let FiInv : Matrix (Fin 2) (Fin 2) R := P0_1i * !![1, -(Ci * αi); 0, Ci] * P0_2iI
    let Fj : Matrix (Fin 2) (Fin 2) R := P0_2j * !![1, αj; 0, Cji] * P0_1jI
    let Msrc : Matrix (Fin 2) (Fin 2) R := P0_1j * !![1, ατ; 0, csrc] * P0_1iI
    Fi * FiInv = 1 ∧
      Fj * Msrc * FiInv =
        P0_2j * !![1, Ci * (ατ - αi + csrc * αj); 0, Ci * Cji * csrc] * P0_2iI := by
  intro P0_1i P0_1iI P0_1j P0_1jI P0_2i P0_2iI P0_2j Fi FiInv Fj Msrc
  have h1i : P0_1iI * P0_1i = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [P0_1i, P0_1iI, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hs1i
    · ring
    · linear_combination hs1i
  have h1j : P0_1jI * P0_1j = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [P0_1j, P0_1jI, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hs1j
    · ring
    · linear_combination hs1j
  have h2i : P0_2i * P0_2iI = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [P0_2i, P0_2iI, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hs2i
    · ring
    · linear_combination hs2i
  have hCiM : (!![(1 : R), αi; 0, Cii] : Matrix (Fin 2) (Fin 2) R) * !![1, -(Ci * αi); 0, Ci] = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -αi * hCi + αi * hCi
    · linear_combination hCi
  have hMid : (!![(1 : R), αj; 0, Cji] : Matrix (Fin 2) (Fin 2) R) * !![1, ατ; 0, csrc] *
      !![1, -(Ci * αi); 0, Ci] = !![1, Ci * (ατ - αi + csrc * αj); 0, Ci * Cji * csrc] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  constructor
  · calc Fi * FiInv
        = P0_2i * !![1, αi; 0, Cii] * (P0_1iI * P0_1i) * !![1, -(Ci * αi); 0, Ci] * P0_2iI := by
            simp only [Fi, FiInv, Matrix.mul_assoc]
      _ = P0_2i * (!![1, αi; 0, Cii] * !![1, -(Ci * αi); 0, Ci]) * P0_2iI := by
            rw [h1i, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCiM, Matrix.mul_one, h2i]
  · calc Fj * Msrc * FiInv
        = P0_2j * !![1, αj; 0, Cji] * (P0_1jI * P0_1j) * !![1, ατ; 0, csrc] *
            (P0_1iI * P0_1i) * !![1, -(Ci * αi); 0, Ci] * P0_2iI := by
            simp only [Fj, Msrc, FiInv, Matrix.mul_assoc]
      _ = P0_2j * (!![1, αj; 0, Cji] * !![1, ατ; 0, csrc] * !![1, -(Ci * αi); 0, Ci]) * P0_2iI := by
            rw [h1j, h1i, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMid]


private def c4_jtMat (N : ℕ) (M : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (JetAlgebra N) :=
  Matrix.of fun a b => jetTrunc N (fun ε => M ε a b)


private theorem c4_jtMat_mul (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ a b, AnalyticAt ℂ (fun ε => A ε a b) 0)
    (hB : ∀ a b, AnalyticAt ℂ (fun ε => B ε a b) 0) :
    c4_jtMat N (fun ε => A ε * B ε) = c4_jtMat N A * c4_jtMat N B := by
  ext a b
  change jetTrunc N (fun ε => ∑ k : Fin 2, A ε a k * B ε k b) =
    ∑ k : Fin 2, jetTrunc N (fun ε => A ε a k) * jetTrunc N (fun ε => B ε k b)
  rw [c4_jt_sum jetCalc N Finset.univ _ fun k _ => (hA a k).fun_mul (hB k b)]
  exact Finset.sum_congr rfl fun k _ => c4_jt_mul jetCalc N (hA a k) (hB k b)


private theorem c4_jtMat_inv_eq (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin 2) (Fin 2) (JetAlgebra N)}
    (hA : ∀ a b, AnalyticAt ℂ (fun ε => A ε a b) 0) (hdet : (A 0).det ≠ 0)
    (hAB : c4_jtMat N A * B = 1) :
    c4_jtMat N (fun ε => (A ε)⁻¹) = B := by
  have hAi : ∀ a b, AnalyticAt ℂ (fun ε => (A ε)⁻¹ a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hdet
  have hmul : c4_jtMat N (fun ε => (A ε)⁻¹) * c4_jtMat N A = 1 := by
    rw [← c4_jtMat_mul jetCalc N hAi hA]
    ext a b
    have hev : (fun ε => ((A ε)⁻¹ * A ε) a b) =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) a b :=
      hdet_ev.mono fun ε hε => by dsimp only; rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hε)]
    change jetTrunc N (fun ε => ((A ε)⁻¹ * A ε) a b) = (1 : Matrix (Fin 2) (Fin 2) (JetAlgebra N)) a b
    rw [c4_jt_congr jetCalc N hev]
    fin_cases a <;> fin_cases b <;> simp [c4_jt_one jetCalc N, c4_jt_zero jetCalc N]
  calc c4_jtMat N (fun ε => (A ε)⁻¹)
      = c4_jtMat N (fun ε => (A ε)⁻¹) * (c4_jtMat N A * B) := by rw [hAB, Matrix.mul_one]
    _ = (c4_jtMat N (fun ε => (A ε)⁻¹) * c4_jtMat N A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [hmul, Matrix.one_mul]


private theorem c4_fundamental_det {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsOpticalFundamentalOn U κ F) (hU : IsPreconnected U) {τ : ℂ} (hτ : τ ∈ U) :
    (F τ).det = 1 := by
  obtain ⟨hUo, h0, hF0, hd⟩ := h
  have e : (fun s => (F s).det) = fun s => F s 0 0 * F s 1 1 - F s 0 1 * F s 1 0 :=
    funext fun s => Matrix.det_fin_two (F s)
  have hD : ∀ t ∈ U, HasDerivAt (fun s => (F s).det) 0 t := by
    intro t ht
    have key := ((hd t ht 0).1.mul (hd t ht 1).2).sub ((hd t ht 1).1.mul (hd t ht 0).2)
    rw [e]; convert key using 1; ring
  have hdiff : DifferentiableOn ℂ (fun s => (F s).det) U :=
    fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  have hzero : U.EqOn (deriv fun s => (F s).det) 0 := fun t ht => (hD t ht).deriv
  have hc : (F τ).det = (F 0).det := hUo.is_const_of_deriv_eq_zero hU hdiff hzero hτ h0
  rw [hc, hF0, Matrix.det_one]


private def c4_wronskianVec (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (σ : ℂ → ℂ) (u : ℂ) : Fin 2 → ℂ :=
  ![F u 1 1 * σ u - F u 0 1 * deriv σ u, -F u 1 0 * σ u + F u 0 0 * deriv σ u]


private theorem c4_wronskian_props {U : Set ℂ} {κ σ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : IsOpticalFundamentalOn U κ F) (hUc : IsPreconnected U)
    (hσ : ∀ u ∈ U, AnalyticAt ℂ σ u) :
    c4_wronskianVec F σ 0 = opticalCauchyJet σ 0 ∧
    (∀ u ∈ U, (F u).mulVec (c4_wronskianVec F σ u) = opticalCauchyJet σ u) ∧
    (∀ u ∈ U,
      HasDerivAt (fun s => c4_wronskianVec F σ s 0)
        (-(F u 0 1) * (iteratedDeriv 2 σ u + κ u * σ u)) u ∧
      HasDerivAt (fun s => c4_wronskianVec F σ s 1)
        (F u 0 0 * (iteratedDeriv 2 σ u + κ u * σ u)) u) := by
  have hdet_all : ∀ u ∈ U, (F u).det = 1 := fun u hu => c4_fundamental_det hF hUc hu
  obtain ⟨_, _, hF0, hFd⟩ := hF
  refine ⟨?_, fun u hu => ?_, fun u hu => ?_⟩
  · ext q; fin_cases q <;> simp [c4_wronskianVec, opticalCauchyJet, hF0]
  · have hdet : F u 0 0 * F u 1 1 - F u 0 1 * F u 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact hdet_all u hu
    ext q; fin_cases q
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c4_wronskianVec, opticalCauchyJet]
      linear_combination σ u * hdet
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c4_wronskianVec, opticalCauchyJet]
      linear_combination deriv σ u * hdet
  · have hσ1 : HasDerivAt σ (deriv σ u) u := (hσ u hu).differentiableAt.hasDerivAt
    have hσ2 : HasDerivAt (deriv σ) (iteratedDeriv 2 σ u) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hσ u hu).deriv.differentiableAt.hasDerivAt
    obtain ⟨h00, h10⟩ := hFd u hu 0
    obtain ⟨h01, h11⟩ := hFd u hu 1
    constructor
    · have h0 := (h11.fun_mul hσ1).fun_sub (h01.fun_mul hσ2)
      show HasDerivAt (fun s => F s 1 1 * σ s - F s 0 1 * deriv σ s) _ u
      convert h0 using 1; ring
    · have h1 := (h10.fun_neg.fun_mul hσ1).fun_add (h00.fun_mul hσ2)
      show HasDerivAt (fun s => -F s 1 0 * σ s + F s 0 0 * deriv σ s) _ u
      convert h1 using 1; ring


private theorem c4_joint_ricci_analyticAt (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y : ℂ × Point => generationRicci (g y.1) y.2 b c) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  have raised : ∀ a c' m, AnalyticAt ℂ (fun y : ℂ × Point =>
      raisedCurvature (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
        y.2 a b c' m) u := by
    intro a c' m; unfold raisedCurvature
    apply ((MultiParameterNativeJets.analyticAt_coordinatePartial (conn b c' m) a).fun_sub
      (MultiParameterNativeJets.analyticAt_coordinatePartial (conn a c' m) b)).fun_add
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      ((conn a n m).fun_mul (conn b c' n)).fun_sub ((conn b n m).fun_mul (conn a c' n))
  unfold generationRicci WaveMetricGeometry.ricci
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a d).fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun m _ => (reg d m).fun_mul (raised a c m))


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


private theorem c4_nullDir_scale (c₁ c₂ : Bool × Bool) (u₁ u₂ : ℂ)
    (h1 : c₁.1 ≠ c₂.1 → u₁ ≠ 0) (h2 : c₁.2 ≠ c₂.2 → u₂ ≠ 0) :
    let ζ₁ := if c₁.1 = c₂.1 then u₁ else u₁⁻¹
    let ζ₂ := if c₁.2 = c₂.2 then u₂ else u₂⁻¹
    let lam := (if c₁.1 = c₂.1 then (1 : ℂ) else u₁) * (if c₁.2 = c₂.2 then (1 : ℂ) else u₂)
    nullDir c₁ (u₁, u₂) = lam • nullDir c₂ (ζ₁, ζ₂) := by
  intro ζ₁ ζ₂ lam
  have hsp : ∀ (a b : Bool) (u : ℂ), (a ≠ b → u ≠ 0) → ∀ p : SpinIndex,
      p1Spinor a u p = (if a = b then (1 : ℂ) else u) * p1Spinor b (if a = b then u else u⁻¹) p := by
    intro a b u hne p
    cases a <;> cases b <;> fin_cases p <;> simp [p1Spinor, p1Hat]
    · exact (mul_inv_cancel₀ (hne (by decide))).symm
    · exact (mul_inv_cancel₀ (hne (by decide))).symm
  funext p; simp only [nullDir, Pi.smul_apply, smul_eq_mul, lam, ζ₁, ζ₂]
  rw [hsp c₁.1 c₂.1 u₁ h1 p.1, hsp c₁.2 c₂.2 u₂ h2 p.2]; ring


private theorem c4_sky_hit_gives_overlap
    (reparam : T_4_2_flow_reparam) (est : T_4_2_hit_estimates) (sbr : T_4_2_sky_branch)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R_hit T_hit δ₁ : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (hδ₁R : δ₁ ≤ R_hit) (h18 : 18 * δ₁ < R_hit / 5) (h600 : 600 * δ₁ < T_hit)
    (c₁ c₂ : Bool × Bool) {w : P9Pt} (hw : w ∈ canonChart δ₁ c₁)
    (h3l : c₁.1 ≠ c₂.1 → 1 / 2 < ‖w 3‖) (h4l : c₁.2 ≠ c₂.2 → 1 / 2 < ‖w 4‖)
    (hζ1 : ‖if c₁.1 = c₂.1 then w 3 else (w 3)⁻¹‖ < 5 / 4)
    (hζ2 : ‖if c₁.2 = c₂.2 then w 4 else (w 4)⁻¹‖ < 5 / 4) :
    w ∈ hitOverlap F γ T_hit R_hit c₁ c₂ := by
  let ζ₁ : ℂ := if c₁.1 = c₂.1 then w 3 else (w 3)⁻¹
  let ζ₂ : ℂ := if c₁.2 = c₂.2 then w 4 else (w 4)⁻¹
  let lam : ℂ := (if c₁.1 = c₂.1 then (1 : ℂ) else w 3) * (if c₁.2 = c₂.2 then (1 : ℂ) else w 4)
  have h1ne : c₁.1 ≠ c₂.1 → w 3 ≠ 0 := fun h => norm_pos_iff.mp (by linarith [h3l h])
  have h2ne : c₁.2 ≠ c₂.2 → w 4 ≠ 0 := fun h => norm_pos_iff.mp (by linarith [h4l h])
  have hlam1 : 1 / 2 < ‖if c₁.1 = c₂.1 then (1 : ℂ) else w 3‖ := by split_ifs with h <;> [norm_num; exact h3l h]
  have hlam2 : 1 / 2 < ‖if c₁.2 = c₂.2 then (1 : ℂ) else w 4‖ := by split_ifs with h <;> [norm_num; exact h4l h]
  have hlam_gt : 1 / 4 < ‖lam‖ := by show 1 / 4 < ‖_ * _‖; rw [norm_mul]; nlinarith
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  set x : Point := hitBase c₁ w
  have hxδ : ‖x‖ < δ₁ := hw.1
  have hδ₁0 : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg x) hxδ
  have hx5 : ‖x‖ < R_hit / 5 := lt_trans hxδ (by linarith)
  have hxR : ‖x‖ < R_hit := lt_of_lt_of_le hxδ hδ₁R
  have hsky := (sbr g F γ ρ₀ R_hit 5 T_hit R_hit T_hit hflow hflow.1 le_rfl hflow.2.1 le_rfl).1 x c₂ (ζ₁, ζ₂) hx5 hζ1 hζ2
  set w' := (skyBranch F γ T_hit R_hit x c₂ (ζ₁, ζ₂)).1
  set s_sky := (skyBranch F γ T_hit R_hit x c₂ (ζ₁, ζ₂)).2.1
  set τ_sky := (skyBranch F γ T_hit R_hit x c₂ (ζ₁, ζ₂)).2.2
  obtain ⟨hw', hs_sky, hτ_sky, hγ_hit, hγ_vel⟩ := hsky.1
  set k₀ : Point := (F x).mulVec (nullDir c₂ (ζ₁, ζ₂))
  have hk₀_K : ‖k₀‖ < 5 := hflow.2.2.2.2.2.2.2.1 c₂ x (ζ₁, ζ₂) hxR (by linarith) (by linarith)
  have hk_eq : canonDir F c₁ w = lam • k₀ := by
    show (F x).mulVec (nullDir c₁ (w 3, w 4)) = lam • (F x).mulVec (nullDir c₂ (ζ₁, ζ₂))
    rw [c4_nullDir_scale c₁ c₂ (w 3) (w 4) h1ne h2ne, Matrix.mulVec_smul]
  have hk_K : ‖lam • k₀‖ < 5 := by rw [← hk_eq]; exact hflow.2.2.2.2.2.2.2.1 c₁ x (hitDir w) hxR hw.2.1 hw.2.2
  let ν : Index := (p1Hat c₂.1, p1Hat c₂.2)
  have hnd_le : ∀ b : Index, ‖nullDir c₂ (ζ₁, ζ₂) b‖ ≤ 25 / 16 := fun b => by
    show ‖p1Spinor c₂.1 ζ₁ b.1 * p1Spinor c₂.2 ζ₂ b.2‖ ≤ 25 / 16
    rw [norm_mul]
    have h1 : ‖p1Spinor c₂.1 ζ₁ b.1‖ ≤ 5 / 4 := by unfold p1Spinor; split_ifs <;> [norm_num; exact hζ1.le]
    have h2 : ‖p1Spinor c₂.2 ζ₂ b.2‖ ≤ 5 / 4 := by unfold p1Spinor; split_ifs <;> [norm_num; exact hζ2.le]
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hnd_ν : nullDir c₂ (ζ₁, ζ₂) ν = 1 := by cases c₂.1 <;> cases c₂.2 <;> simp [ν, nullDir, p1Spinor, p1Hat]
  have hF_bd := hflow.2.2.2.2.2.2.2.2.2.2.1 x hxR
  have hk₀_ν : 15 / 16 ≤ ‖k₀ ν‖ := by
    have hdiff : ‖k₀ ν - 1‖ ≤ 1 / 16 := by
      have hm : k₀ ν - 1 = ∑ b : Index, (F x ν b - (1 : Matrix Index Index ℂ) ν b) * nullDir c₂ (ζ₁, ζ₂) b := by
        have h1 : (1 : ℂ) = ∑ b : Index, (1 : Matrix Index Index ℂ) ν b * nullDir c₂ (ζ₁, ζ₂) b := by
          rw [← hnd_ν]; exact (congrFun (Matrix.one_mulVec (nullDir c₂ (ζ₁, ζ₂))) ν).symm
        show ∑ b : Index, F x ν b * nullDir c₂ (ζ₁, ζ₂) b - 1 = _
        rw [h1, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [hm]
      calc ‖∑ b : Index, (F x ν b - (1 : Matrix Index Index ℂ) ν b) * nullDir c₂ (ζ₁, ζ₂) b‖
          ≤ ∑ b : Index, ‖(F x ν b - (1 : Matrix Index Index ℂ) ν b) * nullDir c₂ (ζ₁, ζ₂) b‖ := norm_sum_le _ _
        _ ≤ ∑ _b : Index, ((1 / 100 : ℝ) * (25 / 16)) := Finset.sum_le_sum fun b _ => by
            rw [norm_mul]; exact mul_le_mul (hF_bd ν b).1 (hnd_le b) (norm_nonneg _) (by norm_num)
        _ = 1 / 16 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; have h4 : Fintype.card Index = 4 := by decide
                         rw [h4]; norm_num
    have hsub := norm_sub_norm_le (1 : ℂ) (k₀ ν); rw [norm_sub_rev, norm_one] at hsub; linarith
  have hrem := (est g F γ ρ₀ R_hit 5 T_hit hflow).2.1 x k₀ τ_sky hxR hk₀_K hτ_sky
  have hγ_ν : γ x k₀ τ_sky ν = 0 := by rw [hγ_hit]; simp [hitBase, ν]
  have hτ_le : ‖τ_sky‖ < 2 * δ₁ := by
    have hrem_ν : ‖-x ν - τ_sky * k₀ ν‖ ≤ ‖τ_sky‖ / 100 := by
      have h1 := (norm_le_pi_norm (γ x k₀ τ_sky - x - τ_sky • k₀) ν).trans hrem
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hγ_ν, zero_sub] using h1
    have htri := norm_sub_norm_le (τ_sky * k₀ ν) (-x ν); rw [norm_sub_rev, norm_neg, norm_mul] at htri
    have hxν : ‖x ν‖ < δ₁ := (norm_le_pi_norm x ν).trans_lt hxδ
    have hmul : ‖τ_sky‖ * (15 / 16) ≤ ‖τ_sky‖ * ‖k₀ ν‖ := mul_le_mul_of_nonneg_left hk₀_ν (norm_nonneg τ_sky)
    nlinarith
  have hτ_div : ‖τ_sky / lam‖ < T_hit := by
    rw [norm_div]; have h1 : ‖τ_sky‖ / ‖lam‖ < 8 * δ₁ := by rw [div_lt_iff₀ (by linarith : 0 < ‖lam‖)]; nlinarith
    linarith
  have hinit := hflow.2.2.2.2.2.2.1.2 x k₀ hxR hk₀_K
  have hrep := reparam g γ ρ₀ R_hit 5 T_hit (fun y hy => ⟨(hflow.2.2.2.2.1 y hy).1, (hflow.2.2.2.2.1 y hy).2.2⟩)
    hflow.2.2.2.2.2.2.1 hflow.2.2.2.2.2.2.2.2.1 x k₀ 0 lam hxR hk₀_K (by rw [norm_zero]; linarith [hflow.1, hflow.2.1])
    (by rw [hinit.1]; exact hxR) (by rw [hinit.2.1]; exact hk_K) (τ_sky / lam) hτ_div
    (by rw [zero_add, mul_div_cancel₀ _ hlam_ne]; exact hτ_sky)
  rw [hinit.1, hinit.2.1, zero_add, mul_div_cancel₀ _ hlam_ne] at hrep
  refine ⟨⟨hxR, hw.2.1, hw.2.2⟩, w', hw', lam * s_sky, τ_sky / lam, hτ_div, ?_, ?_⟩
  · rw [hk_eq, hrep.1, hγ_hit]
  · rw [hk_eq, hrep.2, hγ_vel, smul_smul]



private theorem c4_norm_wronskian_deriv_zero
    (resPot : T_5_3_density_residual_of_physical_potential)
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (hTimeClock : T_6_2_an32_time_clock)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {P : GenerationPresentation} {N : ℕ} {Λ : ℂ}
    {η_5b ρ₀ R_hit T_hit δ Rd δ₁ R₁ ρX ρ_jac r_ode ρE η_s : ℝ}
    {g_off : ℂ → MetricField}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {E4 : ℂ × MPt → MPt} {dens : ℂ × MPt → ℂ}
    {Y_j Z_j F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ}
    (hη_5b : 0 < η_5b) (hη_s : 0 < η_s) (hη_s_le : η_s ≤ η_5b) (hρX_jac : ρX ≤ ρ_jac)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀))
    (hRicCong : ∀ x ∈ ball (0 : MPt) ρ₀, ∀ a b : Index,
      jetTrunc N (fun ε => generationRicci (g_off ε) x a b) = jetTrunc N (fun ε => (ε * Λ) * g_off ε x a b))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit)
    (hMjacA : ∀ l a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => ((Y_j l v)⁻¹ * Z_j l v) a' b')
      ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) ρ_jac))
    (hPhysAll : ∀ l, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      let η_p := fun t => γ (q.1, hitBase (P.physicalChart l) q.2, canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t)
      let Φ_p := fun t => dens (q.1, E4 (q.1, η_p t))
      let M_j := fun t => (Y_j l (q, t))⁻¹ * Z_j l (q, t)
      (∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖η_p t‖ < ρ₀ ∧ ‖η_p t‖ < ρE ∧ ‖E4 (q.1, η_p t)‖ < ρE ∧
        AnalyticAt ℂ Φ_p t ∧ ‖(Φ_p t) ^ 2 - 1‖ ≤ 1 / 2 ∧
        (Y_j l (q, t)).det ≠ 0 ∧ (matDeriv 1 M_j t).det ≠ 0 ∧
        metricPair (g_off q.1 (η_p t)) (deriv η_p t) (deriv η_p t) = 0 ∧
        opticalPotential M_j t =
          (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g_off q.1)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g_off q.1)) (η_p t)))
            (deriv η_p t) (deriv η_p t)) ∧
      (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (r_u : ℝ), 0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 →
        IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
          (opticalPotential (fun u => M_j (an32Time Φ_p ρX a_u u)))
          (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 l (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u])))
    (i : K5Chart) (w_phys_i sz_i : ℂ → P9Pt)
    (hwi0_tube : w_phys_i 0 ∈ launchPhysicalTube δ₁ R₁)
    (hai_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) 0)
    (hai_ne0 : an20ChartUnit (Y_base 0) i (sz_i 0) ≠ 0)
    (hr_u : 0 < 2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁)
    (hε_good : ∀ ε ∈ ball (0 : ℂ) η_s,
      AnalyticAt ℂ w_phys_i ε ∧ AnalyticAt ℂ (fun e => an20ChartUnit (Y_base e) i (sz_i e)) ε ∧
      w_phys_i ε ∈ launchPhysicalTube δ₁ R₁ ∧ sz_i ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz_i ε) = w_phys_i ε ∧
      an20ChartUnit (Y_base ε) i (sz_i ε) ≠ 0 ∧
      2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁ ≤ ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ * ρX / 2 ∧
      2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁ < ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ * r_ode)
    (hηi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => γ (w.1, hitBase (P.physicalChart i) (w_phys_i w.1),
      canonDir (fun x => F (w.1, x)) (P.physicalChart i) (w_phys_i w.1), w.2)) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX))
    (hrate_b : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ t ∈ ball (0 : ℂ) ρX,
      ‖dens (ε, E4 (ε, γ (ε, hitBase (P.physicalChart i) (w_phys_i ε),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), t))) ^ 2 - 1‖ ≤ 1 / 2)
    (hfi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => an32Time (fun t => dens (w.1, E4 (w.1, γ (w.1, hitBase (P.physicalChart i) (w_phys_i w.1),
      canonDir (fun x => F (w.1, x)) (P.physicalChart i) (w_phys_i w.1), t)))) ρX (an20ChartUnit (Y_base w.1) i (sz_i w.1)) w.2)
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁)))
    (hfi_mem : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ u ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁),
      an32Time (fun t => dens (ε, E4 (ε, γ (ε, hitBase (P.physicalChart i) (w_phys_i ε),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), t)))) ρX (an20ChartUnit (Y_base ε) i (sz_i ε)) u ∈ ball (0 : ℂ) ρX)
    (hσi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => dens (w.1, E4 (w.1, γ (w.1, hitBase (P.physicalChart i) (w_phys_i w.1),
      canonDir (fun x => F (w.1, x)) (P.physicalChart i) (w_phys_i w.1),
      an32Time (fun t => dens (w.1, E4 (w.1, γ (w.1, hitBase (P.physicalChart i) (w_phys_i w.1),
        canonDir (fun x => F (w.1, x)) (P.physicalChart i) (w_phys_i w.1), t)))) ρX (an20ChartUnit (Y_base w.1) i (sz_i w.1)) w.2))))
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁)))
    (hFu_an : ∀ a' b', AnalyticOnNhd ℂ (fun w : ℂ × ℂ =>
      (!![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base w.1) i (sz_i w.1))⁻¹] *
        F_0 i ((w.1, w_phys_i w.1), w.2 / an20ChartUnit (Y_base w.1) i (sz_i w.1)) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base w.1) i (sz_i w.1)]) a' b')
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁)))
    (r' : Fin 2) {u : ℂ} (hu : u ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁)) :
    let η_i : ℂ → ℂ → Point := fun ε t => γ (ε, hitBase (P.physicalChart i) (w_phys_i ε), canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), t)
    let Φ_i : ℂ → ℂ → ℂ := fun ε t => dens (ε, E4 (ε, η_i ε t))
    let fi : ℂ → ℂ → ℂ := fun ε u => an32Time (Φ_i ε) ρX (an20ChartUnit (Y_base ε) i (sz_i ε)) u
    let σ_i : ℂ → ℂ → ℂ := fun ε u => Φ_i ε (fi ε u)
    let Fu_i : ℂ → ℂ → P57Matrix ℂ := fun ε u =>
      !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹] *
        F_0 i ((ε, w_phys_i ε), u / an20ChartUnit (Y_base ε) i (sz_i ε)) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i (sz_i ε)]
    jetTrunc N (fun ε => deriv (fun s => c4_wronskianVec (Fu_i ε) (σ_i ε) s r') u) = 0 := by
  intro η_i Φ_i fi σ_i Fu_i
  set r_u : ℝ := 2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁
  let M_jac_i : ℂ → ℂ → Fin 2 → Fin 2 → ℂ := fun ε t => (Y_j i ((ε, w_phys_i ε), t))⁻¹ * Z_j i ((ε, w_phys_i ε), t)
  let V : ℂ × ℂ → Fin 2 → ℂ := fun w => c4_wronskianVec (Fu_i w.1) (σ_i w.1) w.2
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) η_5b := mem_ball_self hη_5b
  have hpot_zero : jetTrunc N (fun ε => opticalPotential (M_jac_i ε) (fi ε u)) = 0 := by
    let Y_pt : ℂ → Point := fun ε => η_i ε (fi ε u)
    let η_vel : ℂ → Point := fun ε => deriv (η_i ε) (fi ε u)
    have hfi_u : AnalyticAt ℂ (fun ε => fi ε u) 0 := c4_slice_eps (hfi_an (0, u) ⟨mem_ball_self hη_s, hu⟩)
    have hYpt_an : AnalyticAt ℂ Y_pt 0 := (hηi_an (0, fi 0 u) ⟨mem_ball_self hη_s, hfi_mem 0 (mem_ball_self hη_s) u hu⟩).comp_of_eq (analyticAt_id.prod hfi_u) rfl
    have hvel_an : ∀ a' : Index, AnalyticAt ℂ (fun ε => η_vel ε a') 0 := fun a' => by
      have hd := c4_slice_curve (jetCalc.2.1.2.1 (c4_proj_comp a' (hηi_an (0, fi 0 u) ⟨mem_ball_self hη_s, hfi_mem 0 (mem_ball_self hη_s) u hu⟩))) hfi_u rfl
      refine hd.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
      have hd_pt : DifferentiableAt ℂ (η_i ε) (fi ε u) :=
        (c4_comp (hηi_an (ε, fi ε u) ⟨hε, hfi_mem ε hε u hu⟩) (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a').hasFDerivAt.comp_hasDerivAt _ hd_pt.hasDerivAt).deriv
    have hYpt0_mem : Y_pt 0 ∈ ball (0 : Point) ρ₀ := mem_ball_zero_iff.mpr
      ((hPhysAll i (0, w_phys_i 0) ⟨h0b, hwi0_tube⟩).1 (fi 0 u) (ball_subset_ball hρX_jac (hfi_mem 0 (mem_ball_self hη_s) u hu))).1
    have hric_cong : ∀ a' b' : Index, jetTrunc N (fun ε => generationRicci (g_off ε) (Y_pt ε) a' b') =
        jetTrunc N (fun ε => (ε * Λ) * g_off ε (Y_pt ε) a' b') := fun a' b' =>
      c4_comp_congr_fg compCong N (fun w : ℂ × Point => generationRicci (g_off w.1) w.2 a' b')
        (fun w : ℂ × Point => (w.1 * Λ) * g_off w.1 w.2 a' b') Y_pt (Y_pt 0) rfl (fun a => c4_proj_comp a hYpt_an)
        (c4_joint_ricci_analyticAt g_off (0, Y_pt 0) (fun r' c' => hgA r' c' (0, Y_pt 0) ⟨h0b, hYpt0_mem⟩)
          ((hHitAt 0 h0b).2.2.2.2.1 (Y_pt 0) (mem_ball_zero_iff.mp hYpt0_mem)).2.2 a' b')
        ((analyticAt_fst.fun_mul analyticAt_const).fun_mul (hgA a' b' (0, Y_pt 0) ⟨h0b, hYpt0_mem⟩))
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hYpt0_mem) fun x hx => hRicCong x hx a' b')
    have hpair_eq : (fun ε => opticalPotential (M_jac_i ε) (fi ε u)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (1 / 2 : ℂ) * ∑ a' : Index, ∑ b' : Index, generationRicci (g_off ε) (Y_pt ε) a' b' * (η_vel ε a' * η_vel ε b') := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
      have hp := (hPhysAll i (ε, w_phys_i ε) ⟨ball_subset_ball hη_s_le hε, (hε_good ε hε).2.2.1⟩).1 (fi ε u) (ball_subset_ball hρX_jac (hfi_mem ε hε u hu))
      rw [hp.2.2.2.2.2.2.2.2]; congr 1
      unfold metricPair Matrix.mulVec dotProduct generationRicci; simp only [Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
    have hric_an : ∀ a' b' : Index, AnalyticAt ℂ (fun ε => generationRicci (g_off ε) (Y_pt ε) a' b') 0 := fun a' b' =>
      c4_slice_curve (c4_joint_ricci_analyticAt g_off (0, Y_pt 0) (fun r' c' => hgA r' c' (0, Y_pt 0) ⟨h0b, hYpt0_mem⟩)
        ((hHitAt 0 h0b).2.2.2.2.1 (Y_pt 0) (mem_ball_zero_iff.mp hYpt0_mem)).2.2 a' b') hYpt_an rfl
    have hg_an : ∀ a' b' : Index, AnalyticAt ℂ (fun ε => (ε * Λ) * g_off ε (Y_pt ε) a' b') 0 := fun a' b' =>
      (analyticAt_id.fun_mul analyticAt_const).fun_mul (c4_slice_curve (hgA a' b' (0, Y_pt 0) ⟨h0b, hYpt0_mem⟩) hYpt_an rfl)
    have hnull_ev : (fun ε => (1 / 2 : ℂ) * ∑ a' : Index, ∑ b' : Index, ((ε * Λ) * g_off ε (Y_pt ε) a' b') * (η_vel ε a' * η_vel ε b')) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
      have hnull := ((hPhysAll i (ε, w_phys_i ε) ⟨ball_subset_ball hη_s_le hε, (hε_good ε hε).2.2.1⟩).1 (fi ε u) (ball_subset_ball hρX_jac (hfi_mem ε hε u hu))).2.2.2.2.2.2.2.1
      have hs : ∑ a' : Index, ∑ b' : Index, ((ε * Λ) * g_off ε (Y_pt ε) a' b') * (η_vel ε a' * η_vel ε b') =
          (ε * Λ) * metricPair (g_off ε (Y_pt ε)) (η_vel ε) (η_vel ε) := by
        unfold metricPair Matrix.mulVec dotProduct; simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      rw [hs, hnull, mul_zero, mul_zero]
    rw [c4_jt_congr jetCalc N hpair_eq,
        c4_jt_mul jetCalc N analyticAt_const (Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ => (hric_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b'))),
        c4_jt_sum jetCalc N Finset.univ _ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ => (hric_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b'))]
    have hterm : ∀ a' : Index, jetTrunc N (fun ε => ∑ b' : Index, generationRicci (g_off ε) (Y_pt ε) a' b' * (η_vel ε a' * η_vel ε b')) =
        jetTrunc N (fun ε => ∑ b' : Index, ((ε * Λ) * g_off ε (Y_pt ε) a' b') * (η_vel ε a' * η_vel ε b')) := fun a' => by
      rw [c4_jt_sum jetCalc N Finset.univ _ fun b' _ => (hric_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b')),
          c4_jt_sum jetCalc N Finset.univ _ fun b' _ => (hg_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b'))]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [c4_jt_mul jetCalc N (hric_an a' b') ((hvel_an a').fun_mul (hvel_an b')),
          c4_jt_mul jetCalc N (hg_an a' b') ((hvel_an a').fun_mul (hvel_an b')), hric_cong a' b']
    simp_rw [hterm]
    rw [← c4_jt_sum jetCalc N Finset.univ _ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ => (hg_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b')),
        ← c4_jt_mul jetCalc N analyticAt_const (Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ => (hg_an a' b').fun_mul ((hvel_an a').fun_mul (hvel_an b'))),
        c4_jt_congr jetCalc N hnull_ev, c4_jt_zero jetCalc N]
  have hV_eq : (fun ε => deriv (fun s => V (ε, s) r') u) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ((if r' = 0 then -(Fu_i ε u 0 1) else Fu_i ε u 0 0) * ((an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3)) *
        opticalPotential (M_jac_i ε) (fi ε u) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
    have hε5 := ball_subset_ball hη_s_le hε
    have hane := (hε_good ε hε).2.2.2.2.2.1
    have hMt := (hε_good ε hε).2.2.1
    have hF_ode := (hPhysAll i (ε, w_phys_i ε) ⟨hε5, hMt⟩).2 (an20ChartUnit (Y_base ε) i (sz_i ε)) hane r_u hr_u (hε_good ε hε).2.2.2.2.2.2.1
    have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs => (hσi_an (ε, s) ⟨hε, hs⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hW := (c4_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).2.2 u hu
    have hσ_ne : σ_i ε u ≠ 0 := fun h0 => by have hb := hrate_b ε hε (fi ε u) (hfi_mem ε hε u hu); change ‖σ_i ε u ^ 2 - 1‖ ≤ 1 / 2 at hb; rw [h0] at hb; norm_num at hb
    have hfi_d : deriv (fi ε) =ᶠ[𝓝 u] fun s => (an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹ * (σ_i ε s)⁻¹ ^ 2 := by
      have ha0 : 0 < ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ := norm_pos_iff.mpr hane
      have htc := hTimeClock (Φ := Φ_i ε) hane (by positivity : 0 < r_u / (2 * ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖))
        (by have h4 : 4 * (r_u / (2 * ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖)) = 2 * r_u / ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ := by ring
            rw [h4, div_le_iff₀ ha0]; linarith [(hε_good ε hε).2.2.2.2.2.2.1])
        (fun t ht => ((hPhysAll i (ε, w_phys_i ε) ⟨hε5, hMt⟩).1 t (ball_subset_ball hρX_jac ht)).2.2.2.1) (hrate_b ε hε)
      have hu_tc : u ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ * (r_u / (2 * ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖))) := by
        have ha0' : ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ ≠ 0 := ha0.ne'
        have h2r : 2 * ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ * (r_u / (2 * ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖)) = r_u := by field_simp
        rw [h2r]; exact hu
      filter_upwards [(htc.2.2.2.2.2.2.2.2.1 u hu_tc).2.2.2] with s hs; rw [hs.deriv, mul_inv, inv_pow]
    have hM_a : AnalyticAt ℂ (M_jac_i ε) (fi ε u) :=
      analyticAt_pi_iff.mpr fun a' => analyticAt_pi_iff.mpr fun b' =>
        c4_comp (hMjacA i a' b' ((ε, w_phys_i ε), fi ε u) ⟨⟨hε5, hMt⟩, ball_subset_ball hρX_jac (hfi_mem ε hε u hu)⟩) (analyticAt_const.prod analyticAt_id) rfl
    have hres := resPot (fun s => M_jac_i ε (fi ε s)) (M_jac_i ε) (fi ε) (σ_i ε) u (an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹
      (hσ_u u hu) hσ_ne (inv_ne_zero hane) ((hfi_an (ε, u) ⟨hε, hu⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) hfi_d hM_a
      ((hPhysAll i (ε, w_phys_i ε) ⟨hε5, hMt⟩).1 (fi ε u) (ball_subset_ball hρX_jac (hfi_mem ε hε u hu))).2.2.2.2.2.2.1 rfl
    fin_cases r'
    · change deriv (fun s => c4_wronskianVec (Fu_i ε) (σ_i ε) s 0) u =
        -(Fu_i ε u 0 1) * ((an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3) * opticalPotential (M_jac_i ε) (fi ε u)
      rw [hW.1.deriv, hres]; ring
    · change deriv (fun s => c4_wronskianVec (Fu_i ε) (σ_i ε) s 1) u =
        Fu_i ε u 0 0 * ((an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3) * opticalPotential (M_jac_i ε) (fi ε u)
      rw [hW.2.deriv, hres]; ring
  have hcoeff_an : AnalyticAt ℂ (fun ε => (if r' = 0 then -(Fu_i ε u 0 1) else Fu_i ε u 0 0) *
      ((an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹ ^ 2 * (σ_i ε u)⁻¹ ^ 3)) 0 := by
    have hFu0 : AnalyticAt ℂ (fun ε => if r' = 0 then -(Fu_i ε u 0 1) else Fu_i ε u 0 0) 0 := by
      fin_cases r'
      · exact (c4_slice_eps (hFu_an 0 1 (0, u) ⟨mem_ball_self hη_s, hu⟩)).neg
      · exact c4_slice_eps (hFu_an 0 0 (0, u) ⟨mem_ball_self hη_s, hu⟩)
    have hσ0_ne : σ_i 0 u ≠ 0 := fun h0 => by have hb := hrate_b 0 (mem_ball_self hη_s) (fi 0 u) (hfi_mem 0 (mem_ball_self hη_s) u hu); change ‖σ_i 0 u ^ 2 - 1‖ ≤ 1 / 2 at hb; rw [h0] at hb; norm_num at hb
    exact hFu0.fun_mul (((hai_an.inv hai_ne0).pow 2).fun_mul (((c4_slice_eps (hσi_an (0, u) ⟨mem_ball_self hη_s, hu⟩)).inv hσ0_ne).pow 3))
  have hpot_an : AnalyticAt ℂ (fun ε => opticalPotential (M_jac_i ε) (fi ε u)) 0 := by
    have hfi_u := c4_slice_eps (hfi_an (0, u) ⟨mem_ball_self hη_s, hu⟩)
    have hYpt_an : AnalyticAt ℂ (fun ε => η_i ε (fi ε u)) 0 := (hηi_an (0, fi 0 u) ⟨mem_ball_self hη_s, hfi_mem 0 (mem_ball_self hη_s) u hu⟩).comp_of_eq (analyticAt_id.prod hfi_u) rfl
    have hYpt0_mem : η_i 0 (fi 0 u) ∈ ball (0 : Point) ρ₀ := mem_ball_zero_iff.mpr
      ((hPhysAll i (0, w_phys_i 0) ⟨h0b, hwi0_tube⟩).1 (fi 0 u) (ball_subset_ball hρX_jac (hfi_mem 0 (mem_ball_self hη_s) u hu))).1
    have hvel_an : ∀ a' : Index, AnalyticAt ℂ (fun ε => deriv (η_i ε) (fi ε u) a') 0 := fun a' => by
      have hd := c4_slice_curve (jetCalc.2.1.2.1 (c4_proj_comp a' (hηi_an (0, fi 0 u) ⟨mem_ball_self hη_s, hfi_mem 0 (mem_ball_self hη_s) u hu⟩))) hfi_u rfl
      refine hd.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
      have hd_pt : DifferentiableAt ℂ (η_i ε) (fi ε u) :=
        (c4_comp (hηi_an (ε, fi ε u) ⟨hε, hfi_mem ε hε u hu⟩) (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a').hasFDerivAt.comp_hasDerivAt _ hd_pt.hasDerivAt).deriv
    have hsum_an : AnalyticAt ℂ (fun ε => (1 / 2 : ℂ) * ∑ a' : Index, ∑ b' : Index,
        generationRicci (g_off ε) (η_i ε (fi ε u)) a' b' * (deriv (η_i ε) (fi ε u) a' * deriv (η_i ε) (fi ε u) b')) 0 :=
      analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ => Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
        (c4_slice_curve (c4_joint_ricci_analyticAt g_off (0, η_i 0 (fi 0 u)) (fun r' c' => hgA r' c' (0, η_i 0 (fi 0 u)) ⟨h0b, hYpt0_mem⟩)
          ((hHitAt 0 h0b).2.2.2.2.1 _ (mem_ball_zero_iff.mp hYpt0_mem)).2.2 a' b') hYpt_an rfl).fun_mul ((hvel_an a').fun_mul (hvel_an b')))
    refine hsum_an.congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_s)] with ε hε
    have hp := (hPhysAll i (ε, w_phys_i ε) ⟨ball_subset_ball hη_s_le hε, (hε_good ε hε).2.2.1⟩).1 (fi ε u) (ball_subset_ball hρX_jac (hfi_mem ε hε u hu))
    rw [hp.2.2.2.2.2.2.2.2]; congr 1
    unfold metricPair Matrix.mulVec dotProduct generationRicci; simp only [Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
  rw [c4_jt_congr jetCalc N hV_eq, c4_jt_mul jetCalc N hcoeff_an hpot_an, hpot_zero, mul_zero]

private theorem c4_wronskian_alpha_val0
    (hClock1 : T_6_2_an20_clock1) {ρX r_u : ℝ} (hρX0 : 0 < ρX)
    {a_e : ℂ} {Φ_e fi_e σ_e : ℂ → ℂ} {Fu_e : ℂ → P57Matrix ℂ} {q_pot : ℂ → ℂ}
    (hfi0_def : fi_e 0 = an32Time Φ_e ρX a_e 0)
    (hF_ode : IsOpticalFundamentalOn (ball (0 : ℂ) r_u) q_pot Fu_e)
    (hΦ_e : ∀ s ∈ ball (0 : ℂ) ρX, AnalyticAt ℂ Φ_e s)
    (hrate : ∀ t ∈ ball (0 : ℂ) ρX, ‖Φ_e t ^ 2 - 1‖ ≤ 1 / 2) :
    Fu_e 0 0 1 / (σ_e 0 * σ_e 0) - a_e * fi_e 0 = 0 := by
  have hC1 := hClock1 (f := fun s => Φ_e s ^ 2) hρX0
    (fun s hs => (((hΦ_e s hs).fun_mul (hΦ_e s hs)).congr
      (Filter.Eventually.of_forall fun x => (sq (Φ_e x)).symm)).differentiableAt.differentiableWithinAt)
    hrate
  have h0_eq : (0 : ℂ) / a_e = an20Clock1 (fun s => Φ_e s ^ 2) 0 := by rw [zero_div, hC1.1]
  have hfi0 : fi_e 0 = 0 := by
    rw [hfi0_def]; show an20ClockInv1 (fun s => Φ_e s ^ 2) ρX (0 / a_e) = 0
    rw [h0_eq]; exact (hC1.2.2.2.2.2 0 (mem_ball_self (by linarith))).2
  rw [hF_ode.2.2.1, hfi0]; simp

private theorem c4_wronskian_alpha_deriv_pt
    (hTimeClock : T_6_2_an32_time_clock) {ρX r_u : ℝ} (hr_u : 0 < r_u)
    {a_e : ℂ} {Φ_e fi_e σ_e : ℂ → ℂ} {Fu_e : ℂ → P57Matrix ℂ} {q_pot : ℂ → ℂ}
    (hane : a_e ≠ 0) (hru_le : r_u ≤ ‖a_e‖ * ρX / 2)
    (hfi_def : ∀ u, fi_e u = an32Time Φ_e ρX a_e u)
    (hσ_def : ∀ u, σ_e u = Φ_e (fi_e u))
    (hF_ode : IsOpticalFundamentalOn (ball (0 : ℂ) r_u) q_pot Fu_e)
    (hΦ_e : ∀ t ∈ ball (0 : ℂ) ρX, AnalyticAt ℂ Φ_e t)
    (hrate : ∀ t ∈ ball (0 : ℂ) ρX, ‖Φ_e t ^ 2 - 1‖ ≤ 1 / 2)
    (hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ σ_e s)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) r_u) (hσ0_ne : σ_e 0 ≠ 0) (hσu_ne : σ_e u ≠ 0) :
    deriv (fun s => Fu_e s 0 1 / (σ_e 0 * σ_e s) - a_e * fi_e s) u =
      (c4_wronskianVec Fu_e σ_e u 0 - c4_wronskianVec Fu_e σ_e 0 0) / (σ_e 0 * σ_e u ^ 2) := by
  have hF01_d : HasDerivAt (fun s => Fu_e s 0 1) (Fu_e u 1 1) u := (hF_ode.2.2.2 u hu 1).1
  have hα_d : HasDerivAt (fun s => Fu_e s 0 1 / (σ_e 0 * σ_e s))
      (c4_wronskianVec Fu_e σ_e u 0 / (σ_e 0 * σ_e u ^ 2)) u := by
    have hq := hF01_d.div ((hσ_u u hu).differentiableAt.hasDerivAt.const_mul (σ_e 0)) (mul_ne_zero hσ0_ne hσu_ne)
    convert hq using 1; simp only [c4_wronskianVec, Matrix.cons_val_zero]; field_simp
  have hfi_d : HasDerivAt (fun s => a_e * fi_e s) ((σ_e u ^ 2)⁻¹) u := by
    have ha0 : 0 < ‖a_e‖ := norm_pos_iff.mpr hane
    have htc := hTimeClock (Φ := Φ_e) hane (by positivity : 0 < r_u / (2 * ‖a_e‖))
      (by have h4 : 4 * (r_u / (2 * ‖a_e‖)) = 2 * r_u / ‖a_e‖ := by ring
          rw [h4, div_le_iff₀ ha0]; linarith)
      hΦ_e hrate
    have hu_tc : u ∈ ball (0 : ℂ) (2 * ‖a_e‖ * (r_u / (2 * ‖a_e‖))) := by
      have ha0' : ‖a_e‖ ≠ 0 := ha0.ne'
      have h2r : 2 * ‖a_e‖ * (r_u / (2 * ‖a_e‖)) = r_u := by field_simp
      rw [h2r]; exact hu
    have h1 := ((htc.2.2.2.2.2.2.2.2.1 u hu_tc).2.2.2.self_of_nhds).const_mul a_e
    have hfn_eq : (fun s => a_e * an32Time Φ_e ρX a_e s) = fun s => a_e * fi_e s :=
      funext fun s => by rw [hfi_def s]
    rw [hfn_eq] at h1
    convert h1 using 1; rw [hσ_def u, hfi_def u]; field_simp
  rw [(hα_d.fun_sub hfi_d).deriv]
  have hV0_eq : c4_wronskianVec Fu_e σ_e 0 0 = σ_e 0 :=
    congrFun (c4_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).1 0
  rw [hV0_eq]; field_simp

private theorem c4_norm_wronskian_alpha_ball
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hClock1 : T_6_2_an20_clock1) (hTimeClock : T_6_2_an32_time_clock)
    {N : ℕ} {ρX η_s r_u : ℝ}
    (a_i : ℂ → ℂ) (Φ_i fi σ_i : ℂ → ℂ → ℂ) (Fu_i : ℂ → ℂ → P57Matrix ℂ)
    (hη_s : 0 < η_s) (hρX0 : 0 < ρX) (hr_u : 0 < r_u)
    (hai_an : AnalyticAt ℂ a_i 0)
    (ha_good : ∀ ε ∈ ball (0 : ℂ) η_s, a_i ε ≠ 0 ∧ r_u ≤ ‖a_i ε‖ * ρX / 2)
    (hfi_def : ∀ ε u, fi ε u = an32Time (Φ_i ε) ρX (a_i ε) u)
    (hσi_def : ∀ ε u, σ_i ε u = Φ_i ε (fi ε u))
    (hF_ode_all : ∀ ε ∈ ball (0 : ℂ) η_s, ∃ q_pot : ℂ → ℂ, IsOpticalFundamentalOn (ball (0 : ℂ) r_u) q_pot (Fu_i ε))
    (hΦi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Φ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX))
    (hrate_b : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ t ∈ ball (0 : ℂ) ρX, ‖Φ_i ε t ^ 2 - 1‖ ≤ 1 / 2)
    (hfi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => fi w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hfi_mem : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ u ∈ ball (0 : ℂ) r_u, fi ε u ∈ ball (0 : ℂ) ρX)
    (hσi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => σ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hFu_an : ∀ a' b', AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Fu_i w.1 w.2 a' b') (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hV_an : ∀ r' : Fin 2, AnalyticOnNhd ℂ (fun w : ℂ × ℂ => c4_wronskianVec (Fu_i w.1) (σ_i w.1) w.2 r')
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hV_ball : ∀ r' : Fin 2, ∀ u ∈ ball (0 : ℂ) r_u,
      jetTrunc N (fun ε => c4_wronskianVec (Fu_i ε) (σ_i ε) u r') =
        jetTrunc N (fun ε => c4_wronskianVec (Fu_i ε) (σ_i ε) 0 r')) :
    AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Fu_i w.1 w.2 0 1 / (σ_i w.1 0 * σ_i w.1 w.2))
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) ∧
    ∀ u ∈ ball (0 : ℂ) r_u,
      jetTrunc N (fun ε => Fu_i ε u 0 1 / (σ_i ε 0 * σ_i ε u) - a_i ε * fi ε u) = 0 := by
  have hσ_ne : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ u ∈ ball (0 : ℂ) r_u, σ_i ε u ≠ 0 := fun ε hε u hu h0 => by
    have hb := hrate_b ε hε (fi ε u) (hfi_mem ε hε u hu)
    rw [← hσi_def ε u, h0] at hb; norm_num at hb
  have hα_norm_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Fu_i w.1 w.2 0 1 / (σ_i w.1 0 * σ_i w.1 w.2))
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) := fun w ⟨hw1, hw2⟩ =>
    (hFu_an 0 1 w ⟨hw1, hw2⟩).fun_div
      (((hσi_an (w.1, 0) ⟨hw1, mem_ball_self hr_u⟩).comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl).fun_mul
        (hσi_an w ⟨hw1, hw2⟩))
      (mul_ne_zero (hσ_ne w.1 hw1 0 (mem_ball_self hr_u)) (hσ_ne w.1 hw1 w.2 hw2))
  refine ⟨hα_norm_an, ?_⟩
  have hD_an : ∀ t ∈ ball (0 : ℂ) r_u,
      AnalyticAt ℂ (fun w : ℂ × ℂ => Fu_i w.1 w.2 0 1 / (σ_i w.1 0 * σ_i w.1 w.2) - a_i w.1 * fi w.1 w.2) (0, t) :=
    fun t ht => (hα_norm_an (0, t) ⟨mem_ball_self hη_s, ht⟩).fun_sub
      ((hai_an.comp_of_eq analyticAt_fst rfl).fun_mul (hfi_an (0, t) ⟨mem_ball_self hη_s, ht⟩))
  have hD0 : jetTrunc N (fun ε => Fu_i ε 0 0 1 / (σ_i ε 0 * σ_i ε 0) - a_i ε * fi ε 0) = 0 := by
    refine (c4_jt_congr jetCalc N ?_).trans (c4_jt_zero jetCalc N)
    filter_upwards [(isOpen_ball (ε := η_s)).mem_nhds (mem_ball_self hη_s)] with ε hε
    obtain ⟨_, hF_ode⟩ := hF_ode_all ε hε
    exact c4_wronskian_alpha_val0 hClock1 hρX0 (hfi_def ε 0) hF_ode
      (fun s hs => (hΦi_an (ε, s) ⟨hε, hs⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) (hrate_b ε hε)
  have hDd : ∀ u ∈ ball (0 : ℂ) r_u,
      jetTrunc N (fun ε => deriv (fun s => Fu_i ε s 0 1 / (σ_i ε 0 * σ_i ε s) - a_i ε * fi ε s) u) = 0 := fun u hu => by
    have hd_ev : (fun ε => deriv (fun s => Fu_i ε s 0 1 / (σ_i ε 0 * σ_i ε s) - a_i ε * fi ε s) u) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (c4_wronskianVec (Fu_i ε) (σ_i ε) u 0 - c4_wronskianVec (Fu_i ε) (σ_i ε) 0 0) / (σ_i ε 0 * σ_i ε u ^ 2) := by
      filter_upwards [(isOpen_ball (ε := η_s)).mem_nhds (mem_ball_self hη_s)] with ε hε
      obtain ⟨hane, hru_le⟩ := ha_good ε hε
      obtain ⟨_, hF_ode⟩ := hF_ode_all ε hε
      exact c4_wronskian_alpha_deriv_pt hTimeClock hr_u hane hru_le (hfi_def ε) (hσi_def ε) hF_ode
        (fun t ht => (hΦi_an (ε, t) ⟨hε, ht⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) (hrate_b ε hε)
        (fun s hs => (hσi_an (ε, s) ⟨hε, hs⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
        hu (hσ_ne ε hε 0 (mem_ball_self hr_u)) (hσ_ne ε hε u hu)
    have hσ0_a : AnalyticAt ℂ (fun ε => σ_i ε 0) 0 := c4_slice_eps (hσi_an (0, 0) ⟨mem_ball_self hη_s, mem_ball_self hr_u⟩)
    have hσu_a : AnalyticAt ℂ (fun ε => σ_i ε u) 0 := c4_slice_eps (hσi_an (0, u) ⟨mem_ball_self hη_s, hu⟩)
    have hσu_sq : AnalyticAt ℂ (fun ε => σ_i ε u ^ 2) 0 :=
      (hσu_a.fun_mul hσu_a).congr (Filter.Eventually.of_forall fun ε => (sq _).symm)
    have hVu_a : AnalyticAt ℂ (fun ε => c4_wronskianVec (Fu_i ε) (σ_i ε) u 0) 0 := c4_slice_eps (hV_an 0 (0, u) ⟨mem_ball_self hη_s, hu⟩)
    have hV0_a : AnalyticAt ℂ (fun ε => c4_wronskianVec (Fu_i ε) (σ_i ε) 0 0) 0 := c4_slice_eps (hV_an 0 (0, 0) ⟨mem_ball_self hη_s, mem_ball_self hr_u⟩)
    have hden_ne : σ_i 0 0 * σ_i 0 u ^ 2 ≠ 0 :=
      mul_ne_zero (hσ_ne 0 (mem_ball_self hη_s) 0 (mem_ball_self hr_u)) (pow_ne_zero 2 (hσ_ne 0 (mem_ball_self hη_s) u hu))
    rw [c4_jt_congr jetCalc N hd_ev, c4_jt_div jetCalc N (hVu_a.fun_sub hV0_a) (hσ0_a.fun_mul hσu_sq) hden_ne,
        c4_jt_sub jetCalc N hVu_a hV0_a, hV_ball 0 u hu, sub_self, zero_mul]
  exact c4_jt_ball_const jetCalc N hr_u
    (F := fun w : ℂ × ℂ => Fu_i w.1 w.2 0 1 / (σ_i w.1 0 * σ_i w.1 w.2) - a_i w.1 * fi w.1 w.2) hD_an hD0 hDd

private theorem c4_norm_wronskian_alpha
    (resPot : T_5_3_density_residual_of_physical_potential)
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1) (hTimeClock : T_6_2_an32_time_clock)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {P : GenerationPresentation} {N : ℕ} {Λ : ℂ}
    {η_5b ρ₀ R_hit T_hit δ Rd δ₁ R₁ ρX ρ_jac r_ode ρE : ℝ}
    {g_off : ℂ → MetricField}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {E4 : ℂ × MPt → MPt} {dens : ℂ × MPt → ℂ}
    {Y_j Z_j F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ}
    (hη_5b : 0 < η_5b) (hδ₁ : 0 < δ₁)
    (hρ_jacT : ρ_jac ≤ T_hit) (hρX_eq : ρX = 600 * δ₁)
    (hρX_jac : ρX ≤ ρ_jac) (h300 : 300 * δ₁ ≤ r_ode)
    (hcanonR : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀))
    (hRicCong : ∀ x ∈ ball (0 : MPt) ρ₀, ∀ a b : Index,
      jetTrunc N (fun ε => generationRicci (g_off ε) x a b) = jetTrunc N (fun ε => (ε * Λ) * g_off ε x a b))
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit)
    (hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hdensA : AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hMjacA : ∀ l a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => ((Y_j l v)⁻¹ * Z_j l v) a' b')
      ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) ρ_jac))
    (hF0A : ∀ l a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => F_0 l v a' b')
      ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) r_ode))
    (hPhysAll : ∀ l, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      let η_p := fun t => γ (q.1, hitBase (P.physicalChart l) q.2, canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t)
      let Φ_p := fun t => dens (q.1, E4 (q.1, η_p t))
      let M_j := fun t => (Y_j l (q, t))⁻¹ * Z_j l (q, t)
      (∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖η_p t‖ < ρ₀ ∧ ‖η_p t‖ < ρE ∧ ‖E4 (q.1, η_p t)‖ < ρE ∧
        AnalyticAt ℂ Φ_p t ∧ ‖(Φ_p t) ^ 2 - 1‖ ≤ 1 / 2 ∧
        (Y_j l (q, t)).det ≠ 0 ∧ (matDeriv 1 M_j t).det ≠ 0 ∧
        metricPair (g_off q.1 (η_p t)) (deriv η_p t) (deriv η_p t) = 0 ∧
        opticalPotential M_j t =
          (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g_off q.1)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g_off q.1)) (η_p t)))
            (deriv η_p t) (deriv η_p t)) ∧
      (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (r_u : ℝ), 0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 →
        IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
          (opticalPotential (fun u => M_j (an32Time Φ_p ρX a_u u)))
          (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 l (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u])))
    (i : K5Chart) (w_phys_i sz_i : ℂ → P9Pt)
    (hwi_an : ∀ q, AnalyticAt ℂ (fun ε => w_phys_i ε q) 0)
    (hwi0_tube : w_phys_i 0 ∈ launchPhysicalTube δ₁ R₁)
    (hai_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) 0)
    (hai_ne0 : an20ChartUnit (Y_base 0) i (sz_i 0) ≠ 0)
    (hwi_ov_sub : ∀ᶠ ε in 𝓝 (0 : ℂ),
      w_phys_i ε ∈ launchPhysicalTube δ₁ R₁ ∧ sz_i ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz_i ε) = w_phys_i ε) :
    let r_u : ℝ := 2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁
    let η_i : ℂ → ℂ → Point := fun ε t => γ (ε, hitBase (P.physicalChart i) (w_phys_i ε), canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), t)
    let Φ_i : ℂ → ℂ → ℂ := fun ε t => dens (ε, E4 (ε, η_i ε t))
    let fi : ℂ → ℂ → ℂ := fun ε u => an32Time (Φ_i ε) ρX (an20ChartUnit (Y_base ε) i (sz_i ε)) u
    let σ_i : ℂ → ℂ → ℂ := fun ε u => Φ_i ε (fi ε u)
    let Fu_i : ℂ → ℂ → P57Matrix ℂ := fun ε u =>
      !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹] *
        F_0 i ((ε, w_phys_i ε), u / an20ChartUnit (Y_base ε) i (sz_i ε)) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i (sz_i ε)]
    let V : ℂ × ℂ → Fin 2 → ℂ := fun w => c4_wronskianVec (Fu_i w.1) (σ_i w.1) w.2
    let α_norm : ℂ × ℂ → ℂ := fun w => Fu_i w.1 w.2 0 1 / (σ_i w.1 0 * σ_i w.1 w.2)
    ∃ η_s : ℝ, 0 < η_s ∧ η_s ≤ η_5b ∧
      (∀ ε ∈ ball (0 : ℂ) η_s,
        AnalyticAt ℂ w_phys_i ε ∧ AnalyticAt ℂ (fun e => an20ChartUnit (Y_base e) i (sz_i e)) ε ∧
        w_phys_i ε ∈ launchPhysicalTube δ₁ R₁ ∧ sz_i ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz_i ε) = w_phys_i ε ∧
        an20ChartUnit (Y_base ε) i (sz_i ε) ≠ 0 ∧ r_u ≤ ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ * ρX / 2 ∧
        r_u < ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ * r_ode) ∧
      AnalyticOnNhd ℂ (fun w : ℂ × ℂ => η_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX) ∧
      AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Φ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX) ∧
      (∀ ε ∈ ball (0 : ℂ) η_s, ∀ t ∈ ball (0 : ℂ) ρX, ‖Φ_i ε t ^ 2 - 1‖ ≤ 1 / 2) ∧
      AnalyticOnNhd ℂ (fun w : ℂ × ℂ => fi w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) ∧
      (∀ ε ∈ ball (0 : ℂ) η_s, ∀ u ∈ ball (0 : ℂ) r_u, fi ε u ∈ ball (0 : ℂ) ρX) ∧
      AnalyticOnNhd ℂ (fun w : ℂ × ℂ => σ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) ∧
      (∀ a' b', AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Fu_i w.1 w.2 a' b') (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u)) ∧
      (∀ r' : Fin 2, AnalyticOnNhd ℂ (fun w : ℂ × ℂ => V w r') (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u)) ∧
      (∀ r' : Fin 2, ∀ u ∈ ball (0 : ℂ) r_u, jetTrunc N (fun ε => V (ε, u) r') = jetTrunc N (fun ε => V (ε, 0) r')) ∧
      AnalyticOnNhd ℂ α_norm (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) ∧
      ∀ u ∈ ball (0 : ℂ) r_u, jetTrunc N (fun ε => α_norm (ε, u) - an20ChartUnit (Y_base ε) i (sz_i ε) * fi ε u) = 0 := by
  intro r_u η_i Φ_i fi σ_i Fu_i V α_norm
  have hρX0 : 0 < ρX := by linarith
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) η_5b := mem_ball_self hη_5b
  have hr_u : 0 < r_u := by have := norm_pos_iff.mpr hai_ne0; positivity
  obtain ⟨η_s, hη_s, hη_s_le, hε_good⟩ : ∃ η_s : ℝ, 0 < η_s ∧ η_s ≤ η_5b ∧
      ∀ ε ∈ ball (0 : ℂ) η_s,
        AnalyticAt ℂ w_phys_i ε ∧ AnalyticAt ℂ (fun e => an20ChartUnit (Y_base e) i (sz_i e)) ε ∧
        w_phys_i ε ∈ launchPhysicalTube δ₁ R₁ ∧ sz_i ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz_i ε) = w_phys_i ε ∧
        an20ChartUnit (Y_base ε) i (sz_i ε) ≠ 0 ∧ r_u ≤ ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ * ρX / 2 ∧
        r_u < ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ * r_ode := by
    have hnorm0 : ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ / 2 < ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ := by
      have := norm_pos_iff.mpr hai_ne0; linarith
    have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) η_5b ∧ AnalyticAt ℂ w_phys_i ε ∧
        AnalyticAt ℂ (fun e => an20ChartUnit (Y_base e) i (sz_i e)) ε ∧
        w_phys_i ε ∈ launchPhysicalTube δ₁ R₁ ∧ sz_i ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz_i ε) = w_phys_i ε ∧
        ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ / 2 < ‖an20ChartUnit (Y_base ε) i (sz_i ε)‖ := by
      filter_upwards [isOpen_ball.mem_nhds h0b, (AnalyticAt.pi hwi_an).eventually_analyticAt,
        hai_an.eventually_analyticAt, hwi_ov_sub, continuousAt_const.eventually_lt hai_an.continuousAt.norm hnorm0]
        with ε h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4.1, h4.2.1, h4.2.2, h5⟩
    obtain ⟨η_s₀, hη_s₀, hsub⟩ := Metric.eventually_nhds_iff_ball.mp hev
    refine ⟨min η_s₀ η_5b, lt_min hη_s₀ hη_5b, min_le_right _ _, fun ε hε => ?_⟩
    obtain ⟨_, h1, h2, h3, h4, h5, hgt⟩ := hsub ε (ball_subset_ball (min_le_left _ _) hε)
    have hane : an20ChartUnit (Y_base ε) i (sz_i ε) ≠ 0 := norm_pos_iff.mp (by have := norm_pos_iff.mpr hai_ne0; linarith)
    exact ⟨h1, h2, h3, h4, h5, hane, by nlinarith [norm_pos_iff.mpr hai_ne0], by nlinarith [norm_pos_iff.mpr hai_ne0]⟩
  let M_jac_i : ℂ → ℂ → Fin 2 → Fin 2 → ℂ := fun ε t => (Y_j i ((ε, w_phys_i ε), t))⁻¹ * Z_j i ((ε, w_phys_i ε), t)
  have hηi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => η_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX) := by
    intro w ⟨hw1, hw2⟩
    have hε5 := ball_subset_ball hη_s_le hw1
    obtain ⟨hMa, _, hMt, _, _, _, _, _⟩ := hε_good w.1 hw1
    have hcc := hcanonR (P.physicalChart i) hMt
    have hkK := (hHitAt w.1 hε5).2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir _) hcc.1 hcc.2.1 hcc.2.2
    have hbaseA : AnalyticAt ℂ (fun e => hitBase (P.physicalChart i) (w_phys_i e)) w.1 :=
      AnalyticAt.pi fun p => by unfold hitBase; split_ifs <;> [exact analyticAt_const; exact c4_proj_comp (0 : Fin 5) hMa; exact c4_proj_comp (1 : Fin 5) hMa; exact c4_proj_comp (2 : Fin 5) hMa]
    have hkA : AnalyticAt ℂ (fun e => canonDir (fun x => F (e, x)) (P.physicalChart i) (w_phys_i e)) w.1 := by
      refine AnalyticAt.pi fun a' => ?_

      simp only [canonDir, Matrix.mulVec, dotProduct]

      refine Finset.analyticAt_fun_sum Finset.univ fun b' _ => ?_
      have hFa := c4_comp (hFA a' b' (w.1, hitBase (P.physicalChart i) (w_phys_i w.1)) ⟨hε5, mem_ball_zero_iff.mpr hcc.1⟩) (analyticAt_id.prod hbaseA) rfl
      have hnd : AnalyticAt ℂ (fun e => nullDir (P.physicalChart i) (hitDir (w_phys_i e)) b') w.1 := by
        have h1 : AnalyticAt ℂ (fun e => p1Spinor (P.physicalChart i).1 (w_phys_i e 3) b'.1) w.1 := by
          unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact c4_proj_comp (3 : Fin 5) hMa]
        have h2 : AnalyticAt ℂ (fun e => p1Spinor (P.physicalChart i).2 (w_phys_i e 4) b'.2) w.1 := by
          unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact c4_proj_comp (4 : Fin 5) hMa]
        exact h1.fun_mul h2
      exact hFa.fun_mul hnd
    exact c4_comp (hγA _ ⟨hε5, hcc.1, hkK, (mem_ball_zero_iff.mp hw2).trans_le (hρX_jac.trans hρ_jacT)⟩)
      (analyticAt_fst.prod ((c4_comp hbaseA analyticAt_fst rfl).prod ((c4_comp hkA analyticAt_fst rfl).prod analyticAt_snd))) rfl
  have hΦi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Φ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX) := by
    intro w ⟨hw1, hw2⟩
    have hε5 := ball_subset_ball hη_s_le hw1
    have hp := (hPhysAll i (w.1, w_phys_i w.1) ⟨hε5, (hε_good w.1 hw1).2.2.1⟩).1 w.2 (ball_subset_ball hρX_jac hw2)
    have hE4_c := c4_comp (hE4A (w.1, η_i w.1 w.2) ⟨hε5, mem_ball_zero_iff.mpr hp.2.1⟩) (analyticAt_fst.prod (hηi_an w ⟨hw1, hw2⟩)) rfl
    exact c4_comp (hdensA (w.1, E4 (w.1, η_i w.1 w.2)) ⟨hε5, mem_ball_zero_iff.mpr hp.2.2.1⟩) (analyticAt_fst.prod hE4_c) rfl
  have hrate_b : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ t ∈ ball (0 : ℂ) ρX, ‖Φ_i ε t ^ 2 - 1‖ ≤ 1 / 2 := fun ε hε t ht =>
    ((hPhysAll i (ε, w_phys_i ε) ⟨ball_subset_ball hη_s_le hε, (hε_good ε hε).2.2.1⟩).1 t (ball_subset_ball hρX_jac ht)).2.2.2.2.1
  obtain ⟨_, _, _, _, Tinv, hTinv_an, hTinv_mem, hTinv_uniq, _, _⟩ :=
    hClockFam.2 isOpen_ball hρX0 (fun w : ℂ × ℂ => Φ_i w.1 w.2 ^ 2)
      (fun w hw => ((hΦi_an w hw).pow 2).differentiableAt.differentiableWithinAt) hrate_b
  have hTinv_eq : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ v ∈ ball (0 : ℂ) (ρX / 2), Tinv (ε, v) = an20ClockInv1 (fun t => Φ_i ε t ^ 2) ρX v := by
    intro ε hε v hv
    have hcl := hClock1 hρX0 (fun t ht => (((hΦi_an (ε, t) ⟨hε, ht⟩).pow 2).comp (f := fun s : ℂ => (ε, s))
      (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt) (hrate_b ε hε)
    obtain ⟨hm1, hm2⟩ := hcl.2.2.2.2.1 v hv; exact (hTinv_uniq ε hε v hv _ hm1 hm2).symm
  have hfi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => fi w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) := by
    intro w ⟨hw1, hw2⟩
    have hane := (hε_good w.1 hw1).2.2.2.2.2.1
    have hdiv_mem : w.2 / an20ChartUnit (Y_base w.1) i (sz_i w.1) ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hane)]
      exact (mem_ball_zero_iff.mp hw2).trans_le (by linarith [(hε_good w.1 hw1).2.2.2.2.2.2.1])
    have hT_a := (hTinv_an (w.1, w.2 / an20ChartUnit (Y_base w.1) i (sz_i w.1)) ⟨hw1, hdiv_mem⟩).comp_of_eq
      (analyticAt_fst.prod (analyticAt_snd.div ((hε_good w.1 hw1).2.1.comp_of_eq analyticAt_fst rfl) hane)) rfl
    refine hT_a.congr ?_
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨hw1, hw2⟩] with v ⟨hv1, hv2⟩
    have hv_ne := (hε_good v.1 hv1).2.2.2.2.2.1
    exact hTinv_eq v.1 hv1 _ (by dsimp only [Pi.div_apply, Function.comp_apply]; rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hv_ne)]; exact (mem_ball_zero_iff.mp hv2).trans_le (by linarith [(hε_good v.1 hv1).2.2.2.2.2.2.1]))
  have hfi_mem : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ u ∈ ball (0 : ℂ) r_u, fi ε u ∈ ball (0 : ℂ) ρX := fun ε hε u hu => by
    have hane := (hε_good ε hε).2.2.2.2.2.1
    have hdiv : u / an20ChartUnit (Y_base ε) i (sz_i ε) ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hane)]
      exact (mem_ball_zero_iff.mp hu).trans_le (by linarith [(hε_good ε hε).2.2.2.2.2.2.1])
    show an20ClockInv1 (fun t => Φ_i ε t ^ 2) ρX _ ∈ ball (0 : ℂ) ρX
    rw [← hTinv_eq ε hε _ hdiv]; exact (hTinv_mem ε hε _ hdiv).1
  have hσi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => σ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) := fun w hw =>
    (hΦi_an (w.1, fi w.1 w.2) ⟨hw.1, hfi_mem w.1 hw.1 w.2 hw.2⟩).comp_of_eq (analyticAt_fst.prod (hfi_an w hw)) rfl
  have hFu_an : ∀ a' b', AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Fu_i w.1 w.2 a' b') (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) := by
    intro a' b' w ⟨hw1, hw2⟩
    have hε5 := ball_subset_ball hη_s_le hw1
    obtain ⟨hMa, haa, hMt, _, _, hane, _, hr_ode_lt⟩ := hε_good w.1 hw1
    have hdiv_r : w.2 / an20ChartUnit (Y_base w.1) i (sz_i w.1) ∈ ball (0 : ℂ) r_ode := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hane)]
      exact (mem_ball_zero_iff.mp hw2).trans (by rw [mul_comm]; exact hr_ode_lt)
    have hF0_c : ∀ r' c', AnalyticAt ℂ (fun v : ℂ × ℂ => F_0 i ((v.1, w_phys_i v.1), v.2 / an20ChartUnit (Y_base v.1) i (sz_i v.1)) r' c') w := fun r' c' =>
      c4_comp (hF0A i r' c' _ ⟨⟨hε5, hMt⟩, hdiv_r⟩)
        ((analyticAt_fst.prod (c4_comp hMa analyticAt_fst rfl)).prod (analyticAt_snd.div (haa.comp_of_eq analyticAt_fst rfl) hane)) rfl
    have ha_a : AnalyticAt ℂ (fun v : ℂ × ℂ => an20ChartUnit (Y_base v.1) i (sz_i v.1)) w := haa.comp_of_eq analyticAt_fst rfl
    have hE : ∀ v : ℂ × ℂ,
        Fu_i v.1 v.2 0 0 = F_0 i ((v.1, w_phys_i v.1), v.2 / an20ChartUnit (Y_base v.1) i (sz_i v.1)) 0 0 ∧
        Fu_i v.1 v.2 0 1 = F_0 i ((v.1, w_phys_i v.1), v.2 / an20ChartUnit (Y_base v.1) i (sz_i v.1)) 0 1 * an20ChartUnit (Y_base v.1) i (sz_i v.1) ∧
        Fu_i v.1 v.2 1 0 = (an20ChartUnit (Y_base v.1) i (sz_i v.1))⁻¹ * F_0 i ((v.1, w_phys_i v.1), v.2 / an20ChartUnit (Y_base v.1) i (sz_i v.1)) 1 0 ∧
        Fu_i v.1 v.2 1 1 = (an20ChartUnit (Y_base v.1) i (sz_i v.1))⁻¹ * F_0 i ((v.1, w_phys_i v.1), v.2 / an20ChartUnit (Y_base v.1) i (sz_i v.1)) 1 1 * an20ChartUnit (Y_base v.1) i (sz_i v.1) := fun v => by
      dsimp only [Fu_i]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact ⟨by ring, by ring, by ring, by ring⟩
    fin_cases a' <;> fin_cases b'
    · exact (hF0_c 0 0).congr (Filter.Eventually.of_forall fun v => (hE v).1.symm)
    · exact ((hF0_c 0 1).fun_mul ha_a).congr (Filter.Eventually.of_forall fun v => (hE v).2.1.symm)
    · exact ((ha_a.inv hane).fun_mul (hF0_c 1 0)).congr (Filter.Eventually.of_forall fun v => (hE v).2.2.1.symm)
    · exact (((ha_a.inv hane).fun_mul (hF0_c 1 1)).fun_mul ha_a).congr (Filter.Eventually.of_forall fun v => (hE v).2.2.2.symm)
  -- Wronskian vector V(ε, u) = c4_wronskianVec (Fu_i ε) (σ_i ε) u is constant mod ε^(N+1) on ball 0 r_u
  have hV_an : ∀ r' : Fin 2, AnalyticOnNhd ℂ (fun w : ℂ × ℂ => V w r') (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u) := fun r' w hw => by
    have hσd := jetCalc.2.1.2.1 (hσi_an w hw)
    fin_cases r'
    · exact ((hFu_an 1 1 w hw).fun_mul (hσi_an w hw)).fun_sub ((hFu_an 0 1 w hw).fun_mul hσd)
    · exact ((hFu_an 1 0 w hw).neg.fun_mul (hσi_an w hw)).fun_add ((hFu_an 0 0 w hw).fun_mul hσd)
  have hV_deriv_zero : ∀ r' : Fin 2, ∀ u ∈ ball (0 : ℂ) r_u,
      jetTrunc N (fun ε => deriv (fun s => V (ε, s) r') u) = 0 := fun r' u hu =>
    c4_norm_wronskian_deriv_zero resPot jetCalc hTimeClock compCong hη_5b hη_s hη_s_le hρX_jac
      hgA hRicCong hHitAt hMjacA hPhysAll i w_phys_i sz_i hwi0_tube hai_an hai_ne0 hr_u hε_good
      hηi_an hrate_b hfi_an hfi_mem hσi_an hFu_an r' hu
  have hV_ball : ∀ r' : Fin 2, ∀ u ∈ ball (0 : ℂ) r_u, jetTrunc N (fun ε => V (ε, u) r') = jetTrunc N (fun ε => V (ε, 0) r') := by
    intro r' u hu
    let W : ℂ × ℂ → ℂ := fun w => V w r' - V (w.1, 0) r'
    have hW_an : ∀ t ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ W (0, t) := fun t ht =>
      (hV_an r' (0, t) ⟨mem_ball_self hη_s, ht⟩).fun_sub
        (c4_comp (hV_an r' (0, 0) ⟨mem_ball_self hη_s, mem_ball_self hr_u⟩) (analyticAt_fst.prod analyticAt_const) rfl)
    have hW0 : jetTrunc N (fun ε => W (ε, 0)) = 0 := by rw [show (fun ε => W (ε, 0)) = fun _ => 0 from funext fun _ => sub_self _]; exact c4_jt_zero jetCalc N
    have hWd : ∀ t ∈ ball (0 : ℂ) r_u, jetTrunc N (fun ε => deriv (fun s => W (ε, s)) t) = 0 := fun t ht => by
      rw [show (fun ε => deriv (fun s => W (ε, s)) t) = fun ε => deriv (fun s => V (ε, s) r') t from funext fun ε => deriv_sub_const (V (ε, 0) r')]; exact hV_deriv_zero r' t ht
    have hWu := c4_jt_ball_const jetCalc N hr_u hW_an hW0 hWd u hu
    rw [c4_jt_sub jetCalc N (c4_slice_eps (hV_an r' (0, u) ⟨mem_ball_self hη_s, hu⟩))
      (c4_slice_eps (hV_an r' (0, 0) ⟨mem_ball_self hη_s, mem_ball_self hr_u⟩))] at hWu
    exact sub_eq_zero.mp hWu
  obtain ⟨hα_norm_an, hα_ball⟩ := c4_norm_wronskian_alpha_ball jetCalc hClock1 hTimeClock
    (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) Φ_i fi σ_i Fu_i
    hη_s hρX0 hr_u hai_an
    (fun ε hε => ⟨(hε_good ε hε).2.2.2.2.2.1, (hε_good ε hε).2.2.2.2.2.2.1⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ε hε => ⟨_, (hPhysAll i (ε, w_phys_i ε) ⟨ball_subset_ball hη_s_le hε, (hε_good ε hε).2.2.1⟩).2
      (an20ChartUnit (Y_base ε) i (sz_i ε)) (hε_good ε hε).2.2.2.2.2.1 r_u hr_u (hε_good ε hε).2.2.2.2.2.2.1⟩)
    hΦi_an hrate_b hfi_an hfi_mem hσi_an hFu_an hV_an hV_ball
  exact ⟨η_s, hη_s, hη_s_le, hε_good, hηi_an, hΦi_an, hrate_b, hfi_an, hfi_mem, hσi_an,
    hFu_an, hV_an, hV_ball, hα_norm_an, hα_ball⟩



private theorem c4_norm_stepB_pos_invert
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {T_hit : ℝ} (G : ℂ × ℂ → ℂ) (a_fn b_fn : ℂ → ℂ)
    (hG_an : AnalyticAt ℂ G (0, b_fn 0))
    (hG0_id : ∀ u ∈ ball (0 : ℂ) T_hit, G (0, u) = u)
    (ha0_lt : ‖a_fn 0‖ < T_hit) (hb0_lt : ‖b_fn 0‖ < T_hit)
    (ha_an : AnalyticAt ℂ a_fn 0) (hb_an : AnalyticAt ℂ b_fn 0)
    (hGe : jetTrunc N (fun ε => G (ε, a_fn ε)) = jetTrunc N (fun ε => G (ε, b_fn ε))) :
    jetTrunc N a_fn = jetTrunc N b_fn := by
  have hab0 : a_fn 0 = b_fn 0 := by
    have h0 := c4_jt_eval_zero jetCalc N hGe
    rw [hG0_id _ (mem_ball_zero_iff.mpr ha0_lt), hG0_id _ (mem_ball_zero_iff.mpr hb0_lt)] at h0; exact h0
  have hG_d : HasFDerivAt (fun u => G (0, u)) (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) (b_fn 0) :=
    (hasFDerivAt_id (b_fn 0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_ball (ε := T_hit)).mem_nhds (mem_ball_zero_iff.mpr hb0_lt)) hG0_id)
  obtain ⟨U_g, V_g, J_g, hUo, hCU, _, hCV, _, hJU, _, hJA⟩ :=
    compInv (E := ℂ) (X := ℂ) G {(0, b_fn 0)} isCompact_singleton (Set.injOn_singleton _ _)
      (fun p hp => by rw [mem_singleton_iff.mp hp]; exact hG_an)
      (fun p hp => by rw [mem_singleton_iff.mp hp]; exact ⟨ContinuousLinearEquiv.refl ℂ ℂ, hG_d⟩)
  have hG0 : G (0, b_fn 0) = b_fn 0 := hG0_id _ (mem_ball_zero_iff.mpr hb0_lt)
  have hpV : ((0 : ℂ), b_fn 0) ∈ V_g := hCV ⟨(0, b_fn 0), mem_singleton _, Prod.ext rfl hG0⟩
  have hJL : (fun ε => J_g (ε, G (ε, a_fn ε))) =ᶠ[𝓝 (0 : ℂ)] a_fn :=
    (((continuousAt_id.prodMk ha_an.continuousAt).tendsto.mono_right (by rw [hab0]; exact le_rfl)).eventually
      (hUo.mem_nhds (hCU (mem_singleton _)))).mono fun ε hε => hJU _ hε
  have hJR : (fun ε => J_g (ε, G (ε, b_fn ε))) =ᶠ[𝓝 (0 : ℂ)] b_fn :=
    ((continuousAt_id.prodMk hb_an.continuousAt).tendsto.eventually
      (hUo.mem_nhds (hCU (mem_singleton _)))).mono fun ε hε => hJU _ hε
  have hG_cong := c4_comp_congr compCong N (fun p : ℂ × (Unit → ℂ) => J_g (p.1, p.2 ()))
    (fun ε _ => G (ε, a_fn ε)) (fun ε _ => G (ε, b_fn ε))
    (fun _ => b_fn 0) (funext fun _ => by rw [hab0]; exact hG0)
    (fun _ => c4_slice_curve hG_an ha_an hab0)
    (fun _ => c4_slice_curve hG_an hb_an rfl)
    (c4_comp (hJA _ hpV) (analyticAt_fst.prod (c4_proj_comp () analyticAt_snd)) rfl)
    (fun _ => hGe)
  rw [← c4_jt_congr jetCalc N hJL, ← c4_jt_congr jetCalc N hJR]; exact hG_cong

private theorem c4_norm_stepB_γ_an
    {P : GenerationPresentation} {η_5b R_hit T_hit δ₁ R₁ : ℝ}
    {g_off : ℂ → MetricField} {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {ρ₀ : ℝ}
    (hη_5b : 0 < η_5b) (hT_hit : 0 < T_hit)
    (hcanonR : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b, IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit)
    (l : K5Chart) {w_fn : ℂ × P9Pt → P9Pt} {w₀ : P9Pt}
    (hw0_tube : w_fn (0, w₀) ∈ launchPhysicalTube δ₁ R₁)
    (hw_an : ∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => w_fn v q) (0, w₀)) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => γ (v.1, hitBase (P.physicalChart l) (w_fn (v.1, v.2.1)),
      canonDir (fun x => F (v.1, x)) (P.physicalChart l) (w_fn (v.1, v.2.1)), v.2.2)) (0, w₀, 0) := by
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) η_5b := mem_ball_self hη_5b
  have hcc := hcanonR (P.physicalChart l) hw0_tube
  have hk5 := (hHitAt 0 h0b).2.2.2.2.2.2.2.1 (P.physicalChart l) _ (hitDir _) hcc.1 hcc.2.1 hcc.2.2
  have hba : AnalyticAt ℂ (fun v : ℂ × P9Pt => hitBase (P.physicalChart l) (w_fn v)) (0, w₀) :=
    AnalyticAt.pi fun q => by unfold hitBase; split_ifs <;> [exact analyticAt_const; exact hw_an 0; exact hw_an 1; exact hw_an 2]
  have hka : AnalyticAt ℂ (fun v : ℂ × P9Pt => canonDir (fun x => F (v.1, x)) (P.physicalChart l) (w_fn v)) (0, w₀) := by
    refine AnalyticAt.pi fun a' => ?_
    simp only [canonDir, Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum Finset.univ fun b' _ => ?_
    have hFa := c4_comp (hFA a' b' (0, hitBase (P.physicalChart l) (w_fn (0, w₀))) ⟨h0b, mem_ball_zero_iff.mpr hcc.1⟩) (analyticAt_fst.prod hba) rfl
    have hnd : AnalyticAt ℂ (fun v : ℂ × P9Pt => nullDir (P.physicalChart l) (hitDir (w_fn v)) b') (0, w₀) := by
      have h1 : AnalyticAt ℂ (fun v : ℂ × P9Pt => p1Spinor (P.physicalChart l).1 (w_fn v 3) b'.1) (0, w₀) := by
        unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact hw_an 3]
      have h2 : AnalyticAt ℂ (fun v : ℂ × P9Pt => p1Spinor (P.physicalChart l).2 (w_fn v 4) b'.2) (0, w₀) := by
        unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact hw_an 4]
      exact h1.fun_mul h2
    exact hFa.fun_mul hnd
  exact c4_comp (hγA _ ⟨h0b, hcc.1, hk5, by rw [norm_zero]; exact hT_hit⟩)
    (analyticAt_fst.prod ((c4_comp hba (analyticAt_fst.prod (c4_snd_fst _)) rfl).prod
      ((c4_comp hka (analyticAt_fst.prod (c4_snd_fst _)) rfl).prod (c4_snd_snd _)))) rfl

private theorem c4_norm_stepB_pos
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {P : GenerationPresentation} {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac δ_sm R_sm rPt ρ_ray η_s : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {M : K5Chart → ℂ × P9Pt → P9Pt} {F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (hC : IsFiniteContactStage C) (hSrc : IsSourceStageReadout C R)
    (hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (hSel : IsSourceSelectedTractor Λ C R)
    (hη_5b : 0 < η_5b) (hRρ : R_hit < ρ₀) (hm : 0 < m)
    (hρ_jacT : ρ_jac ≤ T_hit) (hρX_jac : ρX ≤ ρ_jac) (hδ₁R : δ₁ ≤ R_hit)
    (hcanonR : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hρ₀rPt : ρ₀ ≤ rPt) (hrPtR : rPt ≤ R.pointRadius) (hρray : 0 < ρ_ray)
    (htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2) (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit, γ (0, x, v, t) = x + t • v)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit)
    (hLraw : L.toRawSourceOpticalLift = R.lift) (hAch : A.chartRadius = R_hit) (hAtm : A.timeRadius = T_hit)
    (hAfr : A.frame = fun ε x => F (ε, x)) (hAgeo : A.geodesic = fun ε x v t => γ (ε, x, v, t))
    (hTr : IsFinitePhysicalRayTransport P Λ C (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m) L A R)
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z)⁻¹] *
          F_0 l ((ε, M l (ε, z)), u / an20ChartUnit (Y_base ε) l z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (hPush : ∀ l, ∀ y ∈ C.chart l,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l y τ
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε l y t) a) =
            jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
              canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε l y τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
                canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), u)) (s ε t) a))
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) (hz_ch : z ∈ C.chart i)
    (hT_hit : 0 < T_hit) (hη_s : 0 < η_s)
    (hOv_z : R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < min ρ_ray (T_hit / 4) ∧
      z ∈ launchOverlapCore δ Rd η_ov i j ∧ k5Transition i j z ∈ k5Tube δ_sm R_sm)
    (hwj0_D : (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) ∈ k5Tube δ Rd)
    (hwj0_ov : (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) ∈ C.overlap j i)
    (hFi : ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, z, t)) ∧
        R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, z, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2 q) (0, z)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      L.physicalHitTime 0 i z = 0 ∧
      L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      L.affineSlope 0 i z = generationHilbertFrameSign i)
    (hFj : let w0 := match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain j w0 ∧
      ‖ft2RayBase j w0‖ + (2 * ρ_ray) * ‖ft2RayDir j w0‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2 b) (0, w0, t)) ∧
        R.lift.rayPoint 0 j w0 t = ft2RayPoint j w0 t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 j v.2.2 v.2.1 a' b') (0, w0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 j v.2) (0, w0) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 j v.2 q) (0, w0)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 j v.2) (0, w0) ∧
      L.physicalHitTime 0 j w0 = 0 ∧
      L.chartToPhysical 0 j w0 = generationFlatToPhysical w0 ∧
      L.affineSlope 0 j w0 = generationHilbertFrameSign j)
    (hτ0_ray : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ_ray)
    (hτ_src_an : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0)
    (hwj_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z : P9Pt) q) 0)
    (hwj_pi : AnalyticAt ℂ (fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 0)
    (_hc_an : AnalyticAt ℂ (fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) 0)
    (hwi_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => L.chartToPhysical ε i z q) 0)
    (hwj_p_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => L.chartToPhysical ε j (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) q) 0)
    (hwi0_tube : L.chartToPhysical 0 i z ∈ launchPhysicalTube δ₁ R₁)
    (hwj0_tube : L.chartToPhysical 0 j (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) ∈ launchPhysicalTube δ₁ R₁)
    (sz_i : ℂ → P9Pt) (τ₁_fn s1inv_fn : ℂ → ℂ)
    (hsp_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => storedPoint (Y_base ε) i j (sz_i ε) q) 0)
    (hsp0_eq : storedPoint (Y_base 0) i j (sz_i 0) = match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z)
    (hφ0_ev_eq : (fun ε => hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => storedMoser (Y_base ε) j false (storedPoint (Y_base ε) i j (sz_i ε)))
    (hηi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => γ (w.1, hitBase (P.physicalChart i) (L.chartToPhysical w.1 i z),
      canonDir (fun x => F (w.1, x)) (P.physicalChart i) (L.chartToPhysical w.1 i z), w.2)) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX))
    (hτ1_0_mem : τ₁_fn 0 ∈ ball (0 : ℂ) ρX)
    (hτ1_an : AnalyticAt ℂ τ₁_fn 0) (hs1inv_an : AnalyticAt ℂ s1inv_fn 0)
    (hRep_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ u ∈ ball (0 : ℂ) (T_hit / 12),
      γ (ε, hitBase (P.physicalChart j) (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)),
        canonDir (fun x => F (ε, x)) (P.physicalChart j) (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)), u) =
      γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), τ₁_fn ε + s1inv_fn ε * u) ∧
      deriv (fun s => γ (ε, hitBase (P.physicalChart j) (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)),
        canonDir (fun x => F (ε, x)) (P.physicalChart j) (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)), s)) u =
      s1inv_fn ε • deriv (fun s => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), s)) (τ₁_fn ε + s1inv_fn ε * u))
    (_hVelRatio : ∀ a : Index,
      jetTrunc N (fun ε => deriv (R.lift.rayPoint ε j (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z)) 0 a) =
        jetTrunc N (fun ε => (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) *
          deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) a)) :
    let w_j : ℂ → P9Pt := fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
    let s_i : ℂ → ℂ → ℂ := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ
    let s_j : ℂ → P9Pt → ℂ → ℂ := fun ε y τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε j y τ
    AnalyticAt ℂ (fun v : ℂ × ℂ => s_i v.1 v.2) (0, R.lift.hitTime 0 i j z) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => s_j v.1 v.2.1 v.2.2) (0, w_j 0, 0) ∧
    AnalyticAt ℂ (fun ε => s_j ε (w_j ε) 0) 0 ∧
    jetTrunc N (fun ε => s_i ε (R.lift.hitTime ε i j z)) =
      jetTrunc N (fun ε => τ₁_fn ε + s1inv_fn ε * s_j ε (w_j ε) 0) := by
  intro w_j s_i s_j
  set φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
    hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
  set w_phys_i : ℂ → P9Pt := fun ε => L.chartToPhysical ε i z
  set w_phys_j : ℂ → P9Pt := fun ε => L.chartToPhysical ε j (w_j ε)
  let η_i : ℂ → ℂ → Point := fun ε t => γ (ε, hitBase (P.physicalChart i) (w_phys_i ε), canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), t)
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) η_5b := mem_ball_self hη_5b
  have hsi_an : AnalyticAt ℂ (fun v : ℂ × ℂ => s_i v.1 v.2) (0, R.lift.hitTime 0 i j z) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hSelRay⟩ := hSel i z hz_ch
    have h1 := (hSelRay _ (hFi.1 hτ0_ray)).1
    have h0 := (hSelRay 0 (hFi.1 (mem_ball_self hρray))).1
    have hFτ := (hSelRay _ (hFi.1 hτ0_ray)).2.1 0 1
    have hF0 := (hSelRay 0 (hFi.1 (mem_ball_self hρray))).2.1 0 1
    have hσ0_ne : sourceRayDensity R.lift 0 i z 0 ≠ 0 := (hSelRay 0 (hFi.1 (mem_ball_self hρray))).2.2.1
    have hστ_ne : sourceRayDensity R.lift 0 i z (R.lift.hitTime 0 i j z) ≠ 0 := (hSelRay _ (hFi.1 hτ0_ray)).2.2.1
    have hoff_τ : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2) (0, R.lift.hitTime 0 i j z) :=
      hFτ.fun_div ((c4_comp (c4_slice_eps h0) analyticAt_fst rfl).fun_mul h1) (mul_ne_zero hσ0_ne hστ_ne)
    have hoff_0 : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2) (0, 0) :=
      hF0.fun_div ((c4_comp (c4_slice_eps h0) analyticAt_fst rfl).fun_mul h0) (mul_ne_zero hσ0_ne hσ0_ne)
    have ht_i_an : AnalyticAt ℂ (fun ε => L.physicalHitTime ε i z) 0 := c4_slice_eps hFi.2.2.2.1
    exact (c4_comp (c4_slice_eps hFi.2.2.2.2.2.1) analyticAt_fst rfl).fun_mul
      (hoff_τ.fun_sub (c4_comp (c4_slice_curve hoff_0 ht_i_an hFi.2.2.2.2.2.2.1) analyticAt_fst rfl))
  have hsj_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => s_j v.1 v.2.1 v.2.2) (0, w_j 0, 0) := by
    have hrp_j_3an := AnalyticAt.pi fun b => (hFj.2.2.1 0 (mem_ball_self hρray)).1 b
    have hrp_j0_R : ‖R.lift.rayPoint 0 j (w_j 0) 0‖ < R_hit := by
      rw [(hFj.2.2.1 0 (mem_ball_self hρray)).2.1]; simp only [ft2RayPoint, zero_smul, add_zero]
      have hnn : 0 ≤ (2 * ρ_ray) * ‖ft2RayDir j (w_j 0)‖ := mul_nonneg (by linarith) (norm_nonneg _); linarith [hFj.2.1]
    have hσj_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceRayDensity R.lift v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
      c4_comp (hSrc.2.2.2.1 _ (mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_trans hrp_j0_R hRρ) (hρ₀rPt.trans hrPtR)))).1
        (analyticAt_fst.prod hrp_j_3an) rfl
    have hσj00 : sourceRayDensity R.lift 0 j (w_j 0) 0 = 1 := (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans hrp_j0_R hRρ))).2.2
    have hoff_j_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceReadoutAffineOffset R v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
      ((hFj.2.2.1 0 (mem_ball_self hρray)).2.2 0 1).fun_div
        ((c4_comp hσj_3an (analyticAt_fst.prod ((c4_snd_fst _).prod analyticAt_const)) rfl).fun_mul hσj_3an)
        (by rw [hσj00, mul_one]; exact one_ne_zero)
    have h1 : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => L.affineSlope v.1 j v.2.1) (0, w_j 0, 0) :=
      c4_comp hFj.2.2.2.2.2.1 (analyticAt_fst.prod (c4_snd_fst (0, w_j 0, (0 : ℂ)))) rfl
    have h2 : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceReadoutAffineOffset R v.1 j v.2.1 (L.physicalHitTime v.1 j v.2.1)) (0, w_j 0, 0) :=
      c4_comp hoff_j_3an (analyticAt_fst.prod ((c4_snd_fst (0, w_j 0, (0 : ℂ))).prod
        (c4_comp hFj.2.2.2.1 (analyticAt_fst.prod (c4_snd_fst (0, w_j 0, (0 : ℂ)))) rfl))) (Prod.ext rfl (Prod.ext rfl hFj.2.2.2.2.2.2.1))
    exact h1.fun_mul (hoff_j_3an.fun_sub h2)
  have hsi_τ_an : AnalyticAt ℂ (fun ε => s_i ε (R.lift.hitTime ε i j z)) 0 := c4_slice_curve hsi_an hτ_src_an rfl
  have hsj_0_an : AnalyticAt ℂ (fun ε => s_j ε (w_j ε) 0) 0 := c4_comp hsj_3an (analyticAt_id.prod (hwj_pi.prod analyticAt_const)) rfl
  have hsj_00 : s_j 0 (w_j 0) 0 = 0 := by unfold s_j p59PhysicalAffineParam; rw [hFj.2.2.2.2.2.2.1, sub_self, mul_zero]
  -- Pushforward position equality at landing point: γ_i(ε, s_i(ε, τ_src ε)) ≡ γ_j(ε, s_j(ε, w_j ε, 0)) ≡ γ_i(ε, τ₁_fn ε + s1inv_fn ε * s_j(ε, w_j ε, 0))
  have hPos_gi_eq_gj : ∀ a : Index,
      jetTrunc N (fun ε => η_i ε (s_i ε (R.lift.hitTime ε i j z)) a) =
        jetTrunc N (fun ε => η_i ε (τ₁_fn ε + s1inv_fn ε * s_j ε (w_j ε) 0) a) := by
    have hrp_i_2an : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, R.lift.hitTime 0 i j z) :=
      AnalyticAt.pi fun b => c4_comp ((hFi.2.2.1 _ hτ0_ray).1 b) (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
    have hrp_j_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
      AnalyticAt.pi fun b => (hFj.2.2.1 0 (mem_ball_self hρray)).1 b
    have hrp_iτ_R : ‖R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)‖ < R_hit := by
      rw [(hFi.2.2.1 _ hτ0_ray).2.1]
      calc ‖ft2RayBase i z + R.lift.hitTime 0 i j z • ft2RayDir i z‖
          ≤ ‖ft2RayBase i z‖ + ‖R.lift.hitTime 0 i j z‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by linarith [mul_le_mul_of_nonneg_right (by linarith [mem_ball_zero_iff.mp hτ0_ray] : ‖R.lift.hitTime 0 i j z‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
        _ < R_hit := hFi.2.1
    have hsi_0_lt : ‖s_i 0 (R.lift.hitTime 0 i j z)‖ < T_hit := by
      have h1 : s_i 0 (R.lift.hitTime 0 i j z) = generationHilbertFrameSign i * R.lift.hitTime 0 i j z := by
        have hfl := c4_flat_offset_eq_id jetCalc hSel hRρ hρray (fun x hx => (hFlat0 x hx).2.2) hz_ch hFi.1
          (fun t ht => (hFi.2.2.1 t ht).2.1) hFi.2.1
        unfold s_i p59PhysicalAffineParam; rw [hFi.2.2.2.2.2.2.1, hFi.2.2.2.2.2.2.2.2, (hfl _ hτ0_ray).2, (hfl 0 (mem_ball_self hρray)).2, sub_zero]
      rw [h1, norm_mul, c4_sign_norm, one_mul, hOv_z.1]
      exact lt_of_lt_of_le hOv_z.2.1 ((min_le_right _ _).trans (by linarith))
    have hηi_si_an : AnalyticAt ℂ (fun v : ℂ × ℂ => η_i v.1 v.2) (0, s_i 0 (R.lift.hitTime 0 i j z)) := by
      have hcc := hcanonR (P.physicalChart i) hwi0_tube
      have hk5 := (hHitAt 0 h0b).2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir _) hcc.1 hcc.2.1 hcc.2.2
      have hba : AnalyticAt ℂ (fun e => hitBase (P.physicalChart i) (w_phys_i e)) 0 :=
        AnalyticAt.pi fun q => by unfold hitBase; split_ifs <;> [exact analyticAt_const; exact hwi_an 0; exact hwi_an 1; exact hwi_an 2]
      have hka : AnalyticAt ℂ (fun e => canonDir (fun x => F (e, x)) (P.physicalChart i) (w_phys_i e)) 0 := by
        refine AnalyticAt.pi fun a' => ?_

        simp only [canonDir, Matrix.mulVec, dotProduct]

        refine Finset.analyticAt_fun_sum Finset.univ fun b' _ => ?_
        have hFa := c4_comp (hFA a' b' (0, hitBase (P.physicalChart i) (w_phys_i 0)) ⟨h0b, mem_ball_zero_iff.mpr hcc.1⟩) (analyticAt_id.prod hba) rfl
        have hnd : AnalyticAt ℂ (fun e => nullDir (P.physicalChart i) (hitDir (w_phys_i e)) b') 0 := by
          have h1 : AnalyticAt ℂ (fun e => p1Spinor (P.physicalChart i).1 (w_phys_i e 3) b'.1) 0 := by
            unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact hwi_an 3]
          have h2 : AnalyticAt ℂ (fun e => p1Spinor (P.physicalChart i).2 (w_phys_i e 4) b'.2) 0 := by
            unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact hwi_an 4]
          exact h1.fun_mul h2
        exact hFa.fun_mul hnd
      exact c4_comp (hγA _ ⟨h0b, hcc.1, hk5, hsi_0_lt⟩) (analyticAt_fst.prod ((c4_comp hba analyticAt_fst rfl).prod ((c4_comp hka analyticAt_fst rfl).prod analyticAt_snd))) rfl
    have hγj_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => γ (v.1, hitBase (P.physicalChart j) (L.chartToPhysical v.1 j v.2.1),
        canonDir (fun x => F (v.1, x)) (P.physicalChart j) (L.chartToPhysical v.1 j v.2.1), v.2.2)) (0, w_j 0, 0) :=
      c4_norm_stepB_γ_an hη_5b hT_hit hcanonR hFA hγA hHitAt j (w_fn := fun v => L.chartToPhysical v.1 j v.2) hwj0_tube hFj.2.2.2.2.1
    intro a
    -- Step B1: toNormal(rayPoint_i(τ_src)) ≡ η_i(s_i(τ_src))
    have h1 : jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) a) =
        jetTrunc N (fun ε => η_i ε (s_i ε (R.lift.hitTime ε i j z)) a) :=
      c4_jt_comp_eq_1d jetCalc N
        (F := fun v : ℂ × ℂ => toNormal v.1 (R.lift.rayPoint v.1 i z v.2) a)
        (G := fun v : ℂ × ℂ => η_i v.1 (s_i v.1 v.2) a)
        (c4_proj_comp a (c4_comp (htoNormalA _ ⟨h0b, mem_ball_zero_iff.mpr (lt_trans hrp_iτ_R hRρ)⟩) (analyticAt_fst.prod hrp_i_2an) rfl))
        ((c4_proj_comp a hηi_si_an).comp_of_eq (analyticAt_fst.prod hsi_an) rfl) hτ_src_an
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_ray) fun t ht => ((hPush i z hz_ch).2 t ht a).1)
    -- Step B2: toNormal(rayPoint_i(τ_src)) ≡ toNormal(rayPoint_j(w_j, 0))
    have hy_eq_xj := (hRawOpt.1.2.2.2.2.2 i j z hz).2.2.2.2.1
    have h2 : jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) a) =
        jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε j (w_j ε) 0) a) :=
      c4_comp_congr compCong N (fun p : ℂ × MPt => toNormal p.1 p.2 a)
        (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) (fun ε => R.lift.rayPoint ε j (w_j ε) 0) _ rfl
        (fun b => c4_slice_curve (c4_proj_comp b hrp_i_2an) hτ_src_an rfl)
        (fun b => c4_comp (c4_proj_comp b hrp_j_3an) (analyticAt_id.prod (hwj_pi.prod analyticAt_const)) rfl)
        (c4_proj_comp a (htoNormalA _ ⟨h0b, mem_ball_zero_iff.mpr (lt_trans hrp_iτ_R hRρ)⟩)) hy_eq_xj
    -- Step B3: toNormal(rayPoint_j(w_j, 0)) ≡ γ_j(w_phys_j, s_j(w_j, 0))
    have h3 : jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε j (w_j ε) 0) a) =
        jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart j) (w_phys_j ε),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (w_phys_j ε), s_j ε (w_j ε) 0) a) := by
      have hrp_j0_eq : R.lift.rayPoint 0 j (w_j 0) 0 = R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z) :=
        funext fun b => (c4_jt_eval_zero jetCalc N (hy_eq_xj b)).symm
      exact c4_comp_congr_fg compCong N
        (fun p : ℂ × P9Pt => toNormal p.1 (R.lift.rayPoint p.1 j p.2 0) a)
        (fun p : ℂ × P9Pt => γ (p.1, hitBase (P.physicalChart j) (L.chartToPhysical p.1 j p.2),
          canonDir (fun x => F (p.1, x)) (P.physicalChart j) (L.chartToPhysical p.1 j p.2), s_j p.1 p.2 0) a)
        w_j (w_j 0) rfl hwj_an
        (c4_proj_comp a (c4_comp (htoNormalA _ ⟨h0b, mem_ball_zero_iff.mpr (by rw [hrp_j0_eq]; exact lt_trans hrp_iτ_R hRρ)⟩)
          (analyticAt_fst.prod (c4_comp hrp_j_3an (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl)) rfl))
        (c4_comp (c4_proj_comp a hγj_3an) (analyticAt_fst.prod (analyticAt_snd.prod
          (c4_comp hsj_3an (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl))) (Prod.ext rfl (Prod.ext rfl hsj_00)))
        (Filter.eventually_of_mem ((hC.2.1 j i).1.mem_nhds hwj0_ov) fun y hy => ((hPush j y ((hC.2.1 j i).2 hy)).2 0 (mem_ball_self hρray) a).1)
    -- Step B4: replace w_phys_j by φ₀(w_phys_i) and apply hRep_u!
    have h4 : jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart j) (w_phys_j ε),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (w_phys_j ε), s_j ε (w_j ε) 0) a) =
        jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)), s_j ε (w_j ε) 0) a) := by
      have hcc := hcanonR (P.physicalChart j) hwj0_tube
      have hk5 := (hHitAt 0 h0b).2.2.2.2.2.2.2.1 (P.physicalChart j) _ (hitDir _) hcc.1 hcc.2.1 hcc.2.2
      have hγ_w3 : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => γ (v.1, hitBase (P.physicalChart j) v.2.1,
          canonDir (fun x => F (v.1, x)) (P.physicalChart j) v.2.1, v.2.2)) (0, w_phys_j 0, 0) :=
        c4_norm_stepB_γ_an (P := P) hη_5b hT_hit hcanonR hFA hγA hHitAt j (w_fn := Prod.snd) hwj0_tube
          (fun q => c4_proj_comp q analyticAt_snd)
      have hγ_w : AnalyticAt ℂ (fun p : ℂ × P9Pt => γ (p.1, hitBase (P.physicalChart j) p.2,
          canonDir (fun x => F (p.1, x)) (P.physicalChart j) p.2, s_j p.1 (w_j p.1) 0) a) (0, w_phys_j 0) :=
        c4_proj_comp a (hγ_w3.comp_of_eq
          (analyticAt_fst.prod (analyticAt_snd.prod (hsj_0_an.comp_of_eq analyticAt_fst rfl)))
          (Prod.ext rfl (Prod.ext rfl hsj_00)))
      have hφ_an : ∀ s, AnalyticAt ℂ (fun ε => φ₀ ε i j (w_phys_i ε) s) 0 := fun s =>
        (c4_slice_curve (c4_stored_an_moser hAn j false s (self_subset_thickening hm _ hwj0_D)) (AnalyticAt.pi hsp_an) hsp0_eq).congr
          (hφ0_ev_eq.mono fun ε hε => congrFun hε.symm s)
      have htr_w : ∀ s : Fin 5, jetTrunc N (fun ε => w_phys_j ε s) = jetTrunc N (fun ε => φ₀ ε i j (w_phys_i ε) s) := fun s => by
        simpa only [hLraw, generationPhysicalRay, generationRayTupleWithFrame, hAfr, hAgeo, hAch, hAtm, φ₀, w_j, w_phys_j, w_phys_i] using hTr.2.2.2.1 i j z hz s
      exact c4_comp_congr compCong N
        (fun p : ℂ × P9Pt => γ (p.1, hitBase (P.physicalChart j) p.2,
          canonDir (fun x => F (p.1, x)) (P.physicalChart j) p.2, s_j p.1 (w_j p.1) 0) a)
        w_phys_j (fun ε => φ₀ ε i j (w_phys_i ε)) (w_phys_j 0) rfl hwj_p_an hφ_an hγ_w htr_w
    have h5 : (fun ε => γ (ε, hitBase (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)), s_j ε (w_j ε) 0) a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => η_i ε (τ₁_fn ε + s1inv_fn ε * s_j ε (w_j ε) 0) a := by
      filter_upwards [hRep_ev, hsj_0_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hsj_00]; exact mem_ball_self (by linarith : (0 : ℝ) < T_hit / 12)))]
        with ε hR hsjb
      exact congrFun (hR _ hsjb).1 a
    rw [← h1, h2, h3, h4, c4_jt_congr jetCalc N h5]
  -- Invert u ↦ η_i ε u (p1Hat c_i.1, p1Hat c_i.2) at (0, τ₁_fn 0) to get jt (s_i(τ_src)) = jt (τ₁_fn + s1inv_fn * s_j(0))!
  have hsi_eq_τ1 : jetTrunc N (fun ε => s_i ε (R.lift.hitTime ε i j z)) =
      jetTrunc N (fun ε => τ₁_fn ε + s1inv_fn ε * s_j ε (w_j ε) 0) := by
    set ν_i : Index := (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)
    have hcc0 := hcanonδ (P.physicalChart i) hwi0_tube
    have hF0_base : F (0, hitBase (P.physicalChart i) (w_phys_i 0)) = 1 := hF0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R))
    have hnd_lt : ‖nullDir (P.physicalChart i) (hitDir (w_phys_i 0))‖ < 5 := by
      have h1 : ‖(F (0, hitBase (P.physicalChart i) (w_phys_i 0))).mulVec (nullDir (P.physicalChart i) (hitDir (w_phys_i 0)))‖ < 5 :=
        (hHitAt 0 h0b).2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir _) (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
      rwa [hF0_base, Matrix.one_mulVec] at h1
    have hη0_ν : ∀ u ∈ ball (0 : ℂ) T_hit, η_i 0 u ν_i = u := fun u hu => by
      show γ (0, hitBase (P.physicalChart i) (w_phys_i 0), canonDir (fun x => F (0, x)) (P.physicalChart i) (w_phys_i 0), u) ν_i = u
      rw [canonDir, hF0_base, Matrix.one_mulVec, hγ0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)) _ (mem_ball_zero_iff.mpr hnd_lt) u hu]
      have h1 : nullDir (P.physicalChart i) (hitDir (w_phys_i 0)) ν_i = 1 := by
        cases (P.physicalChart i).1 <;> cases (P.physicalChart i).2 <;> simp [ν_i, nullDir, p1Spinor, p1Hat]
      simp [hitBase, ν_i, h1]
    have hτ10_lt : ‖τ₁_fn 0‖ < T_hit := (mem_ball_zero_iff.mp hτ1_0_mem).trans_le (hρX_jac.trans hρ_jacT)
    have hsi0_lt : ‖s_i 0 (R.lift.hitTime 0 i j z)‖ < T_hit := by
      have hfl := c4_flat_offset_eq_id jetCalc hSel hRρ hρray (fun x hx => (hFlat0 x hx).2.2) hz_ch hFi.1 (fun t ht => (hFi.2.2.1 t ht).2.1) hFi.2.1
      have h1 : s_i 0 (R.lift.hitTime 0 i j z) = generationHilbertFrameSign i * R.lift.hitTime 0 i j z := by
        unfold s_i p59PhysicalAffineParam; rw [hFi.2.2.2.2.2.2.1, hFi.2.2.2.2.2.2.2.2, (hfl _ hτ0_ray).2, (hfl 0 (mem_ball_self hρray)).2, sub_zero]
      rw [h1, norm_mul, c4_sign_norm, one_mul, hOv_z.1]; exact lt_of_lt_of_le hOv_z.2.1 ((min_le_right _ _).trans (by linarith))
    exact c4_norm_stepB_pos_invert jetCalc compInv compCong (fun p : ℂ × ℂ => η_i p.1 p.2 ν_i)
      (fun ε => s_i ε (R.lift.hitTime ε i j z)) (fun ε => τ₁_fn ε + s1inv_fn ε * s_j ε (w_j ε) 0)
      (by rw [hsj_00, mul_zero, add_zero]; exact c4_proj_comp ν_i (hηi_an (0, τ₁_fn 0) ⟨mem_ball_self hη_s, hτ1_0_mem⟩))
      hη0_ν hsi0_lt (by rw [hsj_00, mul_zero, add_zero]; exact hτ10_lt)
      hsi_τ_an (hτ1_an.fun_add (hs1inv_an.fun_mul hsj_0_an)) (hPos_gi_eq_gj ν_i)
  exact ⟨hsi_an, hsj_3an, hsj_0_an, hsi_eq_τ1⟩

private theorem c4_norm_stepB_vel
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (_compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {P : GenerationPresentation} {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac δ_sm R_sm rPt ρ_ray η_s : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {M : K5Chart → ℂ × P9Pt → P9Pt} {F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (hC : IsFiniteContactStage C) (hSrc : IsSourceStageReadout C R)
    (hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (hSel : IsSourceSelectedTractor Λ C R)
    (hη_5b : 0 < η_5b) (hRρ : R_hit < ρ₀) (hm : 0 < m)
    (hρ_jacT : ρ_jac ≤ T_hit) (hρX_jac : ρX ≤ ρ_jac) (hδ₁R : δ₁ ≤ R_hit)
    (hcanonR : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hρ₀rPt : ρ₀ ≤ rPt) (hrPtR : rPt ≤ R.pointRadius) (hρray : 0 < ρ_ray)
    (htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2) (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit, γ (0, x, v, t) = x + t • v)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit)
    (hLraw : L.toRawSourceOpticalLift = R.lift) (hAch : A.chartRadius = R_hit) (hAtm : A.timeRadius = T_hit)
    (hAfr : A.frame = fun ε x => F (ε, x)) (hAgeo : A.geodesic = fun ε x v t => γ (ε, x, v, t))
    (hTr : IsFinitePhysicalRayTransport P Λ C (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m) L A R)
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z)⁻¹] *
          F_0 l ((ε, M l (ε, z)), u / an20ChartUnit (Y_base ε) l z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (hPush : ∀ l, ∀ y ∈ C.chart l,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l y τ
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε l y t) a) =
            jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
              canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε l y τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
                canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), u)) (s ε t) a))
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) (hz_ch : z ∈ C.chart i)
    (hT_hit : 0 < T_hit) (hη_s : 0 < η_s)
    (_hOv_z : R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < min ρ_ray (T_hit / 4) ∧
      z ∈ launchOverlapCore δ Rd η_ov i j ∧ k5Transition i j z ∈ k5Tube δ_sm R_sm)
    (hwj0_D : (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) ∈ k5Tube δ Rd)
    (hwj0_ov : (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) ∈ C.overlap j i)
    (hFi : ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, z, t)) ∧
        R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, z, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2 q) (0, z)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      L.physicalHitTime 0 i z = 0 ∧
      L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      L.affineSlope 0 i z = generationHilbertFrameSign i)
    (hFj : let w0 := match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain j w0 ∧
      ‖ft2RayBase j w0‖ + (2 * ρ_ray) * ‖ft2RayDir j w0‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2 b) (0, w0, t)) ∧
        R.lift.rayPoint 0 j w0 t = ft2RayPoint j w0 t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 j v.2.2 v.2.1 a' b') (0, w0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 j v.2) (0, w0) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 j v.2 q) (0, w0)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 j v.2) (0, w0) ∧
      L.physicalHitTime 0 j w0 = 0 ∧
      L.chartToPhysical 0 j w0 = generationFlatToPhysical w0 ∧
      L.affineSlope 0 j w0 = generationHilbertFrameSign j)
    (hτ0_ray : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ_ray)
    (hτ_src_an : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0)
    (hwj_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z : P9Pt) q) 0)
    (hwj_pi : AnalyticAt ℂ (fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 0)
    (hc_an : AnalyticAt ℂ (fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) 0)
    (_hwi_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => L.chartToPhysical ε i z q) 0)
    (hwj_p_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => L.chartToPhysical ε j (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) q) 0)
    (hwi0_tube : L.chartToPhysical 0 i z ∈ launchPhysicalTube δ₁ R₁)
    (hwj0_tube : L.chartToPhysical 0 j (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) ∈ launchPhysicalTube δ₁ R₁)
    (sz_i : ℂ → P9Pt) (τ₁_fn s1inv_fn : ℂ → ℂ)
    (hsp_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => storedPoint (Y_base ε) i j (sz_i ε) q) 0)
    (hsp0_eq : storedPoint (Y_base 0) i j (sz_i 0) = match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z)
    (hφ0_ev_eq : (fun ε => hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => storedMoser (Y_base ε) j false (storedPoint (Y_base ε) i j (sz_i ε)))
    (hηi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => γ (w.1, hitBase (P.physicalChart i) (L.chartToPhysical w.1 i z),
      canonDir (fun x => F (w.1, x)) (P.physicalChart i) (L.chartToPhysical w.1 i z), w.2)) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) ρX))
    (hτ1_0_mem : τ₁_fn 0 ∈ ball (0 : ℂ) ρX)
    (hτ1_an : AnalyticAt ℂ τ₁_fn 0) (hs1inv_an : AnalyticAt ℂ s1inv_fn 0)
    (hRep_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ u ∈ ball (0 : ℂ) (T_hit / 12),
      γ (ε, hitBase (P.physicalChart j) (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)),
        canonDir (fun x => F (ε, x)) (P.physicalChart j) (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)), u) =
      γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), τ₁_fn ε + s1inv_fn ε * u) ∧
      deriv (fun s => γ (ε, hitBase (P.physicalChart j) (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)),
        canonDir (fun x => F (ε, x)) (P.physicalChart j) (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (L.chartToPhysical ε i z)), s)) u =
      s1inv_fn ε • deriv (fun s => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
        canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), s)) (τ₁_fn ε + s1inv_fn ε * u))
    (hVelRatio : ∀ a : Index,
      jetTrunc N (fun ε => deriv (R.lift.rayPoint ε j (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z)) 0 a) =
        jetTrunc N (fun ε => (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) *
          deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) a))
    (hsi_an : AnalyticAt ℂ (fun v : ℂ × ℂ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 i z v.2) (0, R.lift.hitTime 0 i j z))
    (hsj_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 j v.2.1 v.2.2)
      (0, (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z : P9Pt), 0))
    (hsj_0_an : AnalyticAt ℂ (fun ε => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε j
      (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z : P9Pt) 0) 0)
    (hsi_eq_τ1 : jetTrunc N (fun ε => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z (R.lift.hitTime ε i j z)) =
      jetTrunc N (fun ε => τ₁_fn ε + s1inv_fn ε * p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε j
        (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z : P9Pt) 0)) :
    let w_j : ℂ → P9Pt := fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
    let c_src : ℂ → ℂ := fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z
    jetTrunc N (fun ε => L.affineSlope ε j (w_j ε) * s1inv_fn ε) =
      jetTrunc N (fun ε => c_src ε * L.affineSlope ε i z) := by
  intro w_j c_src
  let s_i : ℂ → ℂ → ℂ := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ
  let s_j : ℂ → P9Pt → ℂ → ℂ := fun ε y τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε j y τ
  set φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
    hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
  set w_phys_i : ℂ → P9Pt := fun ε => L.chartToPhysical ε i z
  set w_phys_j : ℂ → P9Pt := fun ε => L.chartToPhysical ε j (w_j ε)
  let η_i : ℂ → ℂ → Point := fun ε t => γ (ε, hitBase (P.physicalChart i) (w_phys_i ε), canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), t)
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) η_5b := mem_ball_self hη_5b
  have hsi_τ_an : AnalyticAt ℂ (fun ε => s_i ε (R.lift.hitTime ε i j z)) 0 := c4_slice_curve hsi_an hτ_src_an rfl
  have hsj_00 : s_j 0 (w_j 0) 0 = 0 := by unfold s_j p59PhysicalAffineParam; rw [hFj.2.2.2.2.2.2.1, sub_self, mul_zero]
  have hsl_ratio : jetTrunc N (fun ε => L.affineSlope ε j (w_j ε) * s1inv_fn ε) =
      jetTrunc N (fun ε => c_src ε * L.affineSlope ε i z) := by
    -- Pushforward hVelRatio through fderiv toNormal to compare deriv (toNormal (rayPoint_j)) 0 and c_src * deriv (toNormal (rayPoint_i)) (τ_src)
    set ν_i : Index := (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)
    have hrp_i_2an : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, R.lift.hitTime 0 i j z) :=
      AnalyticAt.pi fun b => c4_comp ((hFi.2.2.1 _ hτ0_ray).1 b) (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
    have hrp_j_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
      AnalyticAt.pi fun b => (hFj.2.2.1 0 (mem_ball_self hρray)).1 b
    have hrp_iτ_R : ‖R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)‖ < R_hit := by
      rw [(hFi.2.2.1 _ hτ0_ray).2.1]
      calc ‖ft2RayBase i z + R.lift.hitTime 0 i j z • ft2RayDir i z‖
          ≤ ‖ft2RayBase i z‖ + ‖R.lift.hitTime 0 i j z‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by linarith [mul_le_mul_of_nonneg_right (by linarith [mem_ball_zero_iff.mp hτ0_ray] : ‖R.lift.hitTime 0 i j z‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
        _ < R_hit := hFi.2.1
    have hy_eq_xj := (hRawOpt.1.2.2.2.2.2 i j z hz).2.2.2.2.1
    have hy0_eq_xj0 : R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z) = R.lift.rayPoint 0 j (w_j 0) 0 :=
      funext fun b => c4_jt_eval_zero jetCalc N (hy_eq_xj b)
    have htn_vel_ratio : jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε j (w_j ε) τ)) 0 ν_i) =
        jetTrunc N (fun ε => c_src ε * deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) (R.lift.hitTime ε i j z) ν_i) := by
      have htn_an := htoNormalA (0, R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)) ⟨h0b, mem_ball_zero_iff.mpr (lt_trans hrp_iτ_R hRρ)⟩
      have hJ_an : ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun y => toNormal p.1 y ν_i) p.2 (Pi.single b 1))
          (0, R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)) := fun b => c4_partial_snd_analyticAt (c4_proj_comp ν_i htn_an) (Pi.single b 1)
      have hy_an : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) 0 := c4_slice_curve hrp_i_2an hτ_src_an rfl
      have hxj_an : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε j (w_j ε) 0) 0 := c4_comp hrp_j_3an (analyticAt_id.prod (hwj_pi.prod analyticAt_const)) rfl
      have hvi_an : ∀ b : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) b) 0 := fun b => by
        refine (c4_slice_curve (jetCalc.2.1.2.1 (c4_proj_comp b hrp_i_2an)) hτ_src_an rfl).congr ?_
        filter_upwards [c4_ev_an_tendsto hrp_i_2an (continuousAt_id.prodMk hτ_src_an.continuousAt).tendsto] with ε hε
        have hd := (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
        exact ((ContinuousLinearMap.proj b).hasFDerivAt.comp_hasDerivAt _ hd).deriv
      have hvj_an : ∀ b : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε j (w_j ε)) 0 b) 0 := fun b => by
        let G : (ℂ × P9Pt) × ℂ → ℂ := fun p => R.lift.rayPoint p.1.1 j p.1.2 p.2 b
        have hG : AnalyticAt ℂ G ((0, w_j 0), 0) := c4_comp (c4_proj_comp b hrp_j_3an) ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
        refine (c4_comp (jetCalc.2.1.2.1 hG) ((analyticAt_id.prod hwj_pi).prod analyticAt_const) rfl).congr ?_
        filter_upwards [c4_ev_an_tendsto hrp_j_3an (continuousAt_id.prodMk (hwj_pi.continuousAt.prodMk continuousAt_const)).tendsto] with ε hε
        have hd := (c4_comp hε (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt.hasDerivAt
        exact ((ContinuousLinearMap.proj b).hasFDerivAt.comp_hasDerivAt _ hd).deriv
      have hL_ev : (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε j (w_j ε) τ)) 0 ν_i) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ b : Index, fderiv ℂ (fun y => toNormal ε y ν_i) (R.lift.rayPoint ε j (w_j ε) 0) (Pi.single b 1) * deriv (R.lift.rayPoint ε j (w_j ε)) 0 b := by
        filter_upwards [c4_ev_an_tendsto hrp_j_3an (continuousAt_id.prodMk (hwj_pi.continuousAt.prodMk continuousAt_const)).tendsto,
          c4_ev_an_tendsto htn_an ((continuousAt_id.prodMk hxj_an.continuousAt).tendsto.mono_right (by rw [← hy0_eq_xj0]; exact le_rfl))] with ε hrpε htnε
        have hd1 : DifferentiableAt ℂ (R.lift.rayPoint ε j (w_j ε)) 0 :=
          (hrpε.comp_of_eq (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
        have hd2 : DifferentiableAt ℂ (fun y => toNormal ε y) (R.lift.rayPoint ε j (w_j ε) 0) :=
          (htnε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
        have hd2a : DifferentiableAt ℂ (fun y => toNormal ε y ν_i) (R.lift.rayPoint ε j (w_j ε) 0) :=
          (c4_proj_comp ν_i (htnε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).differentiableAt
        have hproj := ((ContinuousLinearMap.proj ν_i).hasFDerivAt.comp_hasDerivAt 0 (hd2.comp 0 hd1).hasDerivAt).deriv
        have hstep : deriv (fun τ => toNormal ε (R.lift.rayPoint ε j (w_j ε) τ)) 0 ν_i =
            deriv (fun τ => toNormal ε (R.lift.rayPoint ε j (w_j ε) τ) ν_i) 0 := hproj.symm
        rw [hstep, show (fun τ => toNormal ε (R.lift.rayPoint ε j (w_j ε) τ) ν_i) =
            (fun y => toNormal ε y ν_i) ∘ R.lift.rayPoint ε j (w_j ε) from rfl,
            (hd2a.hasFDerivAt.comp_hasDerivAt 0 hd1.hasDerivAt).deriv]
        have hsplit : deriv (R.lift.rayPoint ε j (w_j ε)) 0 = ∑ b : Index, deriv (R.lift.rayPoint ε j (w_j ε)) 0 b • Pi.single b 1 := by
          funext d; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hsplit, map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hR_ev : (fun ε => c_src ε * deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) (R.lift.hitTime ε i j z) ν_i) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ b : Index, fderiv ℂ (fun y => toNormal ε y ν_i) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) (Pi.single b 1) *
            (c_src ε * deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) b) := by
        filter_upwards [c4_ev_an_tendsto hrp_i_2an (continuousAt_id.prodMk hτ_src_an.continuousAt).tendsto,
          c4_ev_an_tendsto htn_an (continuousAt_id.prodMk hy_an.continuousAt).tendsto] with ε hrpε htnε
        have hd1 : DifferentiableAt ℂ (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) :=
          (hrpε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
        have hd2 : DifferentiableAt ℂ (fun y => toNormal ε y) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) :=
          (htnε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
        have hd2a : DifferentiableAt ℂ (fun y => toNormal ε y ν_i) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) :=
          (c4_proj_comp ν_i (htnε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).differentiableAt
        have hproj := ((ContinuousLinearMap.proj ν_i).hasFDerivAt.comp_hasDerivAt _ (hd2.comp _ hd1).hasDerivAt).deriv
        have hstep : deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) (R.lift.hitTime ε i j z) ν_i =
            deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ) ν_i) (R.lift.hitTime ε i j z) := hproj.symm
        rw [hstep, show (fun τ => toNormal ε (R.lift.rayPoint ε i z τ) ν_i) =
            (fun y => toNormal ε y ν_i) ∘ R.lift.rayPoint ε i z from rfl,
            (hd2a.hasFDerivAt.comp_hasDerivAt _ hd1.hasDerivAt).deriv]
        have hsplit : deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) = ∑ b : Index, deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) b • Pi.single b 1 := by
          funext d; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hsplit, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]; ring
      rw [c4_jt_congr jetCalc N hL_ev, c4_jt_congr jetCalc N hR_ev,
          c4_jt_sum jetCalc N Finset.univ _ fun b _ => (c4_slice_curve (hJ_an b) hxj_an hy0_eq_xj0.symm).fun_mul (hvj_an b),
          c4_jt_sum jetCalc N Finset.univ _ fun b _ => (c4_slice_curve (hJ_an b) hy_an rfl).fun_mul (hc_an.fun_mul (hvi_an b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [c4_jt_mul jetCalc N (c4_slice_curve (hJ_an b) hxj_an hy0_eq_xj0.symm) (hvj_an b),
          c4_jt_mul jetCalc N (c4_slice_curve (hJ_an b) hy_an rfl) (hc_an.fun_mul (hvi_an b)),
          c4_comp_congr compCong N (fun p : ℂ × MPt => fderiv ℂ (fun y => toNormal p.1 y ν_i) p.2 (Pi.single b 1))
            (fun ε => R.lift.rayPoint ε j (w_j ε) 0) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) _ hy0_eq_xj0.symm
            (fun d => c4_proj_comp d hxj_an) (fun d => c4_proj_comp d hy_an) (hJ_an b) (fun d => (hy_eq_xj d).symm),
          hVelRatio b]
    -- Rewrite LHS and RHS via hPush + hRep_u + deriv(s_i) / deriv(s_j)
    have hsi_0_eq_τ10 : s_i 0 (R.lift.hitTime 0 i j z) = τ₁_fn 0 := by
      have h0 : s_i 0 (R.lift.hitTime 0 i j z) = τ₁_fn 0 + s1inv_fn 0 * s_j 0 (w_j 0) 0 :=
        c4_jt_eval_zero jetCalc N hsi_eq_τ1
      rwa [hsj_00, mul_zero, add_zero] at h0
    have hηi_d_an : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (η_i p.1) p.2 ν_i) (0, τ₁_fn 0) := by
      have h1 := jetCalc.2.1.2.1 (c4_proj_comp ν_i (hηi_an (0, τ₁_fn 0) ⟨mem_ball_self hη_s, hτ1_0_mem⟩))
      refine h1.congr ?_
      filter_upwards [(hηi_an (0, τ₁_fn 0) ⟨mem_ball_self hη_s, hτ1_0_mem⟩).eventually_analyticAt] with p hp
      have hd := (c4_comp hp (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
      exact ((ContinuousLinearMap.proj ν_i).hasFDerivAt.comp_hasDerivAt _ hd).deriv
    have hηi_d0 : deriv (η_i 0) (τ₁_fn 0) ν_i = 1 := by
      have hcc0 := hcanonδ (P.physicalChart i) hwi0_tube
      have hF0_base : F (0, hitBase (P.physicalChart i) (w_phys_i 0)) = 1 := hF0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R))
      have hnd_lt : ‖nullDir (P.physicalChart i) (hitDir (w_phys_i 0))‖ < 5 := by
        have h1 : ‖(F (0, hitBase (P.physicalChart i) (w_phys_i 0))).mulVec (nullDir (P.physicalChart i) (hitDir (w_phys_i 0)))‖ < 5 :=
          (hHitAt 0 h0b).2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir _) (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
        rwa [hF0_base, Matrix.one_mulVec] at h1
      have hτ10_lt : ‖τ₁_fn 0‖ < T_hit := (mem_ball_zero_iff.mp (hτ1_0_mem)).trans_le (hρX_jac.trans hρ_jacT)
      have hev : η_i 0 =ᶠ[𝓝 (τ₁_fn 0)] fun u => hitBase (P.physicalChart i) (w_phys_i 0) + u • nullDir (P.physicalChart i) (hitDir (w_phys_i 0)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hτ10_lt)) fun u hu => by
          show γ (0, hitBase (P.physicalChart i) (w_phys_i 0), canonDir (fun x => F (0, x)) (P.physicalChart i) (w_phys_i 0), u) = _
          rw [canonDir, hF0_base, Matrix.one_mulVec, hγ0 _ (mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)) _ (mem_ball_zero_iff.mpr hnd_lt) u hu]
      have hd_lin : HasDerivAt (fun u : ℂ => hitBase (P.physicalChart i) (w_phys_i 0) + u • nullDir (P.physicalChart i) (hitDir (w_phys_i 0)))
          (0 + (1 : ℂ) • nullDir (P.physicalChart i) (hitDir (w_phys_i 0))) (τ₁_fn 0) :=
        (hasDerivAt_const (τ₁_fn 0) _).fun_add ((hasDerivAt_id' (τ₁_fn 0)).smul_const (nullDir (P.physicalChart i) (hitDir (w_phys_i 0))))
      rw [hev.deriv_eq, hd_lin.deriv]
      simp only [zero_add, one_smul]
      cases (P.physicalChart i).1 <;> cases (P.physicalChart i).2 <;> simp [ν_i, nullDir, p1Spinor, p1Hat]
    have hPush_i_vel : jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) (R.lift.hitTime ε i j z) ν_i) =
        jetTrunc N (fun ε => deriv (s_i ε) (R.lift.hitTime ε i j z) * deriv (η_i ε) (s_i ε (R.lift.hitTime ε i j z)) ν_i) := by
      have htn_i_2an := c4_comp (htoNormalA _ ⟨h0b, mem_ball_zero_iff.mpr (lt_trans hrp_iτ_R hRρ)⟩) (analyticAt_fst.prod hrp_i_2an) rfl
      have hL_an : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (fun τ => toNormal p.1 (R.lift.rayPoint p.1 i z τ)) p.2 ν_i) (0, R.lift.hitTime 0 i j z) := by
        refine (jetCalc.2.1.2.1 (c4_proj_comp ν_i htn_i_2an)).congr ?_
        filter_upwards [htn_i_2an.eventually_analyticAt] with p hp
        have hd := (c4_comp hp (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
        exact ((ContinuousLinearMap.proj ν_i).hasFDerivAt.comp_hasDerivAt _ hd).deriv
      have hR_an : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (s_i p.1) p.2 * deriv (η_i p.1) (s_i p.1 p.2) ν_i) (0, R.lift.hitTime 0 i j z) :=
        (jetCalc.2.1.2.1 hsi_an).fun_mul (c4_comp hηi_d_an (analyticAt_fst.prod hsi_an) (Prod.ext rfl hsi_0_eq_τ10))
      exact c4_jt_comp_eq_1d jetCalc N
        (F := fun p : ℂ × ℂ => deriv (fun τ => toNormal p.1 (R.lift.rayPoint p.1 i z τ)) p.2 ν_i)
        (G := fun p : ℂ × ℂ => deriv (s_i p.1) p.2 * deriv (η_i p.1) (s_i p.1 p.2) ν_i)
        hL_an hR_an hτ_src_an
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_ray) fun t ht => ((hPush i z hz_ch).2 t ht ν_i).2)
    have hPush_j_vel : jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε j (w_j ε) τ)) 0 ν_i) =
        jetTrunc N (fun ε => deriv (s_j ε (w_j ε)) 0 * (s1inv_fn ε * deriv (η_i ε) (s_i ε (R.lift.hitTime ε i j z)) ν_i)) := by
      have htn_j_3an := c4_comp (htoNormalA _ ⟨h0b, mem_ball_zero_iff.mpr (by rw [← hy0_eq_xj0]; exact lt_trans hrp_iτ_R hRρ)⟩)
        (analyticAt_fst.prod hrp_j_3an) rfl
      have hL_an : AnalyticAt ℂ (fun p : ℂ × P9Pt => deriv (fun τ => toNormal p.1 (R.lift.rayPoint p.1 j p.2 τ)) 0 ν_i) (0, w_j 0) := by
        let G : (ℂ × P9Pt) × ℂ → ℂ := fun q => toNormal q.1.1 (R.lift.rayPoint q.1.1 j q.1.2 q.2) ν_i
        have hG : AnalyticAt ℂ G ((0, w_j 0), 0) := c4_comp (c4_proj_comp ν_i htn_j_3an) ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
        refine (c4_comp (jetCalc.2.1.2.1 hG) (analyticAt_id.prod analyticAt_const) rfl).congr ?_
        filter_upwards [c4_ev_an_tendsto htn_j_3an (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)).tendsto] with p hp
        have hd := (c4_comp hp (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt.hasDerivAt
        exact ((ContinuousLinearMap.proj ν_i).hasFDerivAt.comp_hasDerivAt _ hd).deriv
      have hsj_d_an : AnalyticAt ℂ (fun p : ℂ × P9Pt => deriv (s_j p.1 p.2) 0) (0, w_j 0) := by
        let G : (ℂ × P9Pt) × ℂ → ℂ := fun q => s_j q.1.1 q.1.2 q.2
        have hG : AnalyticAt ℂ G ((0, w_j 0), 0) := c4_comp hsj_3an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
        exact c4_comp (jetCalc.2.1.2.1 hG) (analyticAt_id.prod analyticAt_const) rfl
      have hcc := hcanonR (P.physicalChart j) hwj0_tube
      have hk5 := (hHitAt 0 h0b).2.2.2.2.2.2.2.1 (P.physicalChart j) _ (hitDir _) hcc.1 hcc.2.1 hcc.2.2
      have hγj_w_an : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => γ (p.1.1, hitBase (P.physicalChart j) p.1.2,
          canonDir (fun x => F (p.1.1, x)) (P.physicalChart j) p.1.2, p.2)) ((0, w_phys_j 0), 0) := by
        have hba : AnalyticAt ℂ (fun p : ℂ × P9Pt => hitBase (P.physicalChart j) p.2) (0, w_phys_j 0) :=
          AnalyticAt.pi fun q => by unfold hitBase; split_ifs <;> [exact analyticAt_const; exact c4_proj_comp (0 : Fin 5) analyticAt_snd; exact c4_proj_comp (1 : Fin 5) analyticAt_snd; exact c4_proj_comp (2 : Fin 5) analyticAt_snd]
        have hka : AnalyticAt ℂ (fun p : ℂ × P9Pt => canonDir (fun x => F (p.1, x)) (P.physicalChart j) p.2) (0, w_phys_j 0) := by
          refine AnalyticAt.pi fun a' => ?_

          simp only [canonDir, Matrix.mulVec, dotProduct]

          refine Finset.analyticAt_fun_sum Finset.univ fun b' _ => ?_
          have hFa := c4_comp (hFA a' b' (0, hitBase (P.physicalChart j) (w_phys_j 0)) ⟨h0b, mem_ball_zero_iff.mpr hcc.1⟩) (analyticAt_fst.prod hba) rfl
          have hnd : AnalyticAt ℂ (fun p : ℂ × P9Pt => nullDir (P.physicalChart j) (hitDir p.2) b') (0, w_phys_j 0) := by
            have h1 : AnalyticAt ℂ (fun p : ℂ × P9Pt => p1Spinor (P.physicalChart j).1 (p.2 3) b'.1) (0, w_phys_j 0) := by
              unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact c4_proj_comp (3 : Fin 5) analyticAt_snd]
            have h2 : AnalyticAt ℂ (fun p : ℂ × P9Pt => p1Spinor (P.physicalChart j).2 (p.2 4) b'.2) (0, w_phys_j 0) := by
              unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact c4_proj_comp (4 : Fin 5) analyticAt_snd]
            exact h1.fun_mul h2
          exact hFa.fun_mul hnd
        exact c4_comp (hγA _ ⟨h0b, hcc.1, hk5, by rw [norm_zero]; exact hT_hit⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod ((c4_comp hba analyticAt_fst rfl).prod ((c4_comp hka analyticAt_fst rfl).prod analyticAt_snd))) rfl
      have hdγj_w : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => deriv (fun u => γ (p.1.1, hitBase (P.physicalChart j) p.1.2,
          canonDir (fun x => F (p.1.1, x)) (P.physicalChart j) p.1.2, u)) p.2 ν_i) ((0, w_phys_j 0), 0) := by
        refine (jetCalc.2.1.2.1 (c4_proj_comp ν_i hγj_w_an)).congr ?_
        filter_upwards [hγj_w_an.eventually_analyticAt] with p hp
        have hd := (c4_comp hp (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
        exact ((ContinuousLinearMap.proj ν_i).hasFDerivAt.comp_hasDerivAt _ hd).deriv
      have hR1 := c4_comp_congr_fg compCong N
        (fun p : ℂ × P9Pt => deriv (fun τ => toNormal p.1 (R.lift.rayPoint p.1 j p.2 τ)) 0 ν_i)
        (fun p : ℂ × P9Pt => deriv (s_j p.1 p.2) 0 * deriv (fun u => γ (p.1, hitBase (P.physicalChart j) (L.chartToPhysical p.1 j p.2),
          canonDir (fun x => F (p.1, x)) (P.physicalChart j) (L.chartToPhysical p.1 j p.2), u)) (s_j p.1 p.2 0) ν_i)
        w_j (w_j 0) rfl hwj_an hL_an
        (hsj_d_an.fun_mul (c4_comp hdγj_w ((analyticAt_fst.prod (AnalyticAt.pi hFj.2.2.2.2.1)).prod
          (c4_comp hsj_3an (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl)) (Prod.ext rfl hsj_00)))
        (Filter.eventually_of_mem ((hC.2.1 j i).1.mem_nhds hwj0_ov) fun y hy => ((hPush j y ((hC.2.1 j i).2 hy)).2 0 (mem_ball_self hρray) ν_i).2)
      have hφ_an : ∀ s, AnalyticAt ℂ (fun ε => φ₀ ε i j (w_phys_i ε) s) 0 := fun s =>
        (c4_slice_curve (c4_stored_an_moser hAn j false s (self_subset_thickening hm _ hwj0_D)) (AnalyticAt.pi hsp_an) hsp0_eq).congr
          (hφ0_ev_eq.mono fun ε hε => congrFun hε.symm s)
      have htr_w : ∀ s : Fin 5, jetTrunc N (fun ε => w_phys_j ε s) = jetTrunc N (fun ε => φ₀ ε i j (w_phys_i ε) s) := fun s => by
        simpa only [hLraw, generationPhysicalRay, generationRayTupleWithFrame, hAfr, hAgeo, hAch, hAtm, φ₀, w_j, w_phys_j, w_phys_i] using hTr.2.2.2.1 i j z hz s
      have hR2 : jetTrunc N (fun ε => deriv (fun u => γ (ε, hitBase (P.physicalChart j) (w_phys_j ε),
            canonDir (fun x => F (ε, x)) (P.physicalChart j) (w_phys_j ε), u)) (s_j ε (w_j ε) 0) ν_i) =
          jetTrunc N (fun ε => s1inv_fn ε * deriv (η_i ε) (s_i ε (R.lift.hitTime ε i j z)) ν_i) := by
        have ha1 := c4_comp_congr compCong N
          (fun p : ℂ × P9Pt => deriv (fun u => γ (p.1, hitBase (P.physicalChart j) p.2,
            canonDir (fun x => F (p.1, x)) (P.physicalChart j) p.2, u)) (s_j p.1 (w_j p.1) 0) ν_i)
          w_phys_j (fun ε => φ₀ ε i j (w_phys_i ε)) (w_phys_j 0) rfl hwj_p_an hφ_an
          (c4_comp hdγj_w (analyticAt_id.prod (c4_comp hsj_0_an analyticAt_fst rfl)) (Prod.ext rfl hsj_00)) htr_w
        have ha2 : (fun ε => deriv (fun u => γ (ε, hitBase (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)),
              canonDir (fun x => F (ε, x)) (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)), u)) (s_j ε (w_j ε) 0) ν_i) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => s1inv_fn ε * deriv (η_i ε) (τ₁_fn ε + s1inv_fn ε * s_j ε (w_j ε) 0) ν_i := by
          filter_upwards [hRep_ev, hsj_0_an.continuousAt.preimage_mem_nhds ((isOpen_ball (ε := T_hit / 12)).mem_nhds
            (by change s_j 0 (w_j 0) 0 ∈ ball (0 : ℂ) (T_hit / 12); rw [hsj_00]; exact mem_ball_self (by linarith)))]
            with ε hR hsjb
          exact congrFun (hR _ hsjb).2 ν_i
        have ha3 := c4_comp_congr compCong N (fun p : ℂ × (Unit → ℂ) => deriv (η_i p.1) (p.2 ()) ν_i)
          (fun ε _ => τ₁_fn ε + s1inv_fn ε * s_j ε (w_j ε) 0) (fun ε _ => s_i ε (R.lift.hitTime ε i j z))
          (fun _ => τ₁_fn 0) (funext fun _ => by rw [hsj_00, mul_zero, add_zero])
          (fun _ => hτ1_an.fun_add (hs1inv_an.fun_mul hsj_0_an)) (fun _ => hsi_τ_an)
          (c4_comp hηi_d_an (analyticAt_fst.prod (c4_proj_comp () analyticAt_snd)) rfl) (fun _ => hsi_eq_τ1.symm)
        have hsum0 : τ₁_fn 0 + s1inv_fn 0 * s_j 0 (w_j 0) 0 = τ₁_fn 0 := by rw [hsj_00, mul_zero, add_zero]
        rw [ha1, c4_jt_congr jetCalc N ha2, c4_jt_mul jetCalc N hs1inv_an (c4_slice_curve hηi_d_an (hτ1_an.fun_add (hs1inv_an.fun_mul hsj_0_an)) hsum0),
            ha3, ← c4_jt_mul jetCalc N hs1inv_an (c4_slice_curve hηi_d_an hsi_τ_an hsi_0_eq_τ10)]
      have hdsj_0_an : AnalyticAt ℂ (fun ε => deriv (s_j ε (w_j ε)) 0) 0 := c4_slice_curve hsj_d_an hwj_pi rfl
      have hdγj_0_an : AnalyticAt ℂ (fun ε => deriv (fun u => γ (ε, hitBase (P.physicalChart j) (w_phys_j ε),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (w_phys_j ε), u)) (s_j ε (w_j ε) 0) ν_i) 0 :=
        c4_comp hdγj_w ((analyticAt_id.prod (AnalyticAt.pi hwj_p_an)).prod hsj_0_an) (Prod.ext rfl hsj_00)
      rw [hR1, c4_jt_mul jetCalc N hdsj_0_an hdγj_0_an, hR2,
          ← c4_jt_mul jetCalc N hdsj_0_an (hs1inv_an.fun_mul (c4_slice_curve hηi_d_an hsi_τ_an hsi_0_eq_τ10))]
    -- Compare deriv (s_j ε (w_j ε)) 0 ≡ slope_j * σ_j(0)⁻¹^2 and deriv (s_i ε) (τ_src ε) ≡ slope_i * σ_i(τ_src)⁻¹^2 with σ_i(τ_src) ≡ σ_j(0)!
    have hdsi_eq : jetTrunc N (fun ε => deriv (s_i ε) (R.lift.hitTime ε i j z)) =
        jetTrunc N (fun ε => L.affineSlope ε i z * (sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z))⁻¹ ^ 2) := by
      obtain ⟨hDom_open, _, _, _, _, _, _, _, _, hSelRay⟩ := hSel i z hz_ch
      have hσi_2an := (hSelRay _ (hFi.1 hτ0_ray)).1
      have hσi0 := (hSelRay 0 (hFi.1 (mem_ball_self hρray))).1
      have hσi0_ne := (hSelRay 0 (hFi.1 (mem_ball_self hρray))).2.2.1
      have hσiτ_ne := (hSelRay _ (hFi.1 hτ0_ray)).2.2.1
      have hoff_2an : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2) (0, R.lift.hitTime 0 i j z) :=
        ((hSelRay _ (hFi.1 hτ0_ray)).2.1 0 1).fun_div
          ((c4_comp (c4_slice_eps hσi0) analyticAt_fst rfl).fun_mul hσi_2an) (mul_ne_zero hσi0_ne hσiτ_ne)
      have h1 := c4_jt_comp_eq_1d jetCalc N
        (F := fun v : ℂ × ℂ => deriv (sourceReadoutAffineOffset R v.1 i z) v.2)
        (G := fun v : ℂ × ℂ => (sourceRayDensity R.lift v.1 i z v.2)⁻¹ ^ 2)
        (jetCalc.2.1.2.1 hoff_2an) ((hσi_2an.inv hσiτ_ne).pow 2) hτ_src_an
        (Filter.eventually_of_mem (hDom_open.mem_nhds (hFi.1 hτ0_ray)) fun t ht =>
          (hSelRay t ht).2.2.2.2.2.1)
      have hev : (fun ε => deriv (s_i ε) (R.lift.hitTime ε i j z)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => L.affineSlope ε i z * deriv (sourceReadoutAffineOffset R ε i z) (R.lift.hitTime ε i j z) := by
        filter_upwards [c4_ev_an_tendsto hoff_2an (continuousAt_id.prodMk hτ_src_an.continuousAt).tendsto] with ε hε
        have hd : DifferentiableAt ℂ (sourceReadoutAffineOffset R ε i z) (R.lift.hitTime ε i j z) :=
          (hε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
        show deriv (fun τ => L.affineSlope ε i z * (sourceReadoutAffineOffset R ε i z τ - sourceReadoutAffineOffset R ε i z (L.physicalHitTime ε i z))) _ = _
        rw [deriv_const_mul _ (hd.sub_const _), deriv_sub_const]
      have hsl_i : AnalyticAt ℂ (fun ε => L.affineSlope ε i z) 0 := c4_slice_eps hFi.2.2.2.2.2.1
      have hdoff_i : AnalyticAt ℂ (fun ε => deriv (sourceReadoutAffineOffset R ε i z) (R.lift.hitTime ε i j z)) 0 :=
        c4_slice_curve (jetCalc.2.1.2.1 hoff_2an) hτ_src_an rfl
      have hσi_inv2 : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z))⁻¹ ^ 2) 0 :=
        ((c4_slice_curve hσi_2an hτ_src_an rfl).fun_inv hσiτ_ne).pow 2
      rw [c4_jt_congr jetCalc N hev, c4_jt_mul jetCalc N hsl_i hdoff_i, h1, ← c4_jt_mul jetCalc N hsl_i hσi_inv2]
    have hdsj_eq : jetTrunc N (fun ε => deriv (s_j ε (w_j ε)) 0) =
        jetTrunc N (fun ε => L.affineSlope ε j (w_j ε) * (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹ ^ 2) := by
      have hrp_j0_R : ‖R.lift.rayPoint 0 j (w_j 0) 0‖ < R_hit := by rw [← hy0_eq_xj0]; exact hrp_iτ_R
      have hσj_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceRayDensity R.lift v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
        c4_comp (hSrc.2.2.2.1 _ (mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_trans hrp_j0_R hRρ) (hρ₀rPt.trans hrPtR)))).1
          (analyticAt_fst.prod hrp_j_3an) rfl
      have hσj00 : sourceRayDensity R.lift 0 j (w_j 0) 0 = 1 := (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans hrp_j0_R hRρ))).2.2
      have hoff_j_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceReadoutAffineOffset R v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
        ((hFj.2.2.1 0 (mem_ball_self hρray)).2.2 0 1).fun_div
          ((c4_comp hσj_3an (analyticAt_fst.prod ((c4_snd_fst _).prod analyticAt_const)) rfl).fun_mul hσj_3an)
          (by rw [hσj00, mul_one]; exact one_ne_zero)
      let Gj : (ℂ × P9Pt) × ℂ → ℂ := fun p => sourceReadoutAffineOffset R p.1.1 j p.1.2 p.2
      have hGj : AnalyticAt ℂ Gj ((0, w_j 0), 0) := c4_comp hoff_j_3an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
      have h1 := c4_comp_congr_fg compCong N (fun p : ℂ × P9Pt => deriv (sourceReadoutAffineOffset R p.1 j p.2) 0)
        (fun p : ℂ × P9Pt => (sourceRayDensity R.lift p.1 j p.2 0)⁻¹ ^ 2) w_j (w_j 0) rfl hwj_an
        (c4_comp (jetCalc.2.1.2.1 hGj) (analyticAt_id.prod analyticAt_const) rfl)
        (((c4_comp hσj_3an (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl).inv (by rw [hσj00]; exact one_ne_zero)).pow 2)
        (Filter.eventually_of_mem ((hC.2.1 j i).1.mem_nhds hwj0_ov) fun y hy =>
          ((hSel j y ((hC.2.1 j i).2 hy)).2.2.2.2.2.2.2.2.2 0 ((hSel j y ((hC.2.1 j i).2 hy)).2.2.1)).2.2.2.2.2.1)
      have hev : (fun ε => deriv (s_j ε (w_j ε)) 0) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => L.affineSlope ε j (w_j ε) * deriv (sourceReadoutAffineOffset R ε j (w_j ε)) 0 := by
        filter_upwards [c4_ev_an_tendsto hoff_j_3an (continuousAt_id.prodMk (hwj_pi.continuousAt.prodMk continuousAt_const)).tendsto] with ε hε
        have hd : DifferentiableAt ℂ (sourceReadoutAffineOffset R ε j (w_j ε)) 0 :=
          (hε.comp_of_eq (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
        show deriv (fun τ => L.affineSlope ε j (w_j ε) * (sourceReadoutAffineOffset R ε j (w_j ε) τ - sourceReadoutAffineOffset R ε j (w_j ε) (L.physicalHitTime ε j (w_j ε)))) 0 = _
        rw [deriv_const_mul _ (hd.sub_const _), deriv_sub_const]
      have hsl_j : AnalyticAt ℂ (fun ε => L.affineSlope ε j (w_j ε)) 0 := c4_slice_curve hFj.2.2.2.2.2.1 hwj_pi rfl
      have hdoff_j : AnalyticAt ℂ (fun ε => deriv (sourceReadoutAffineOffset R ε j (w_j ε)) 0) 0 :=
        (jetCalc.2.1.2.1 hGj).comp_of_eq ((analyticAt_id.prod hwj_pi).prod analyticAt_const) rfl
      have hσj_0_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε j (w_j ε) 0) 0 :=
        hσj_3an.comp_of_eq (analyticAt_id.prod (hwj_pi.prod analyticAt_const)) rfl
      have hσj_inv_an : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹) 0 :=
        hσj_0_an.fun_inv (by rw [hσj00]; exact one_ne_zero)
      have hσj_inv2 : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹ ^ 2) 0 :=
        (hσj_inv_an.fun_mul hσj_inv_an).congr (Filter.Eventually.of_forall fun ε => (sq _).symm)
      rw [c4_jt_congr jetCalc N hev, c4_jt_mul jetCalc N hsl_j hdoff_j, h1, ← c4_jt_mul jetCalc N hsl_j hσj_inv2]
    have hσ_eq : jetTrunc N (fun ε => sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z)) =
        jetTrunc N (fun ε => sourceRayDensity R.lift ε j (w_j ε) 0) :=
      c4_comp_congr compCong N (fun p : ℂ × MPt => R.lift.density p.1 p.2)
        (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) (fun ε => R.lift.rayPoint ε j (w_j ε) 0) _ rfl
        (fun b => c4_slice_curve (c4_proj_comp b hrp_i_2an) hτ_src_an rfl)
        (fun b => c4_comp (c4_proj_comp b hrp_j_3an) (analyticAt_id.prod (hwj_pi.prod analyticAt_const)) rfl)
        (hSrc.2.2.2.1 _ (mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_trans hrp_iτ_R hRρ) (hρ₀rPt.trans hrPtR)))).1 hy_eq_xj
    have hσiτ_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z)) 0 :=
      c4_slice_curve ((hSel i z hz_ch).2.2.2.2.2.2.2.2.2 _ (hFi.1 hτ0_ray)).1 hτ_src_an rfl
    have hσj0_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε j (w_j ε) 0) 0 :=
      c4_comp (hSrc.2.2.2.1 _ (mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_trans hrp_iτ_R hRρ) (hρ₀rPt.trans hrPtR)))).1
        (analyticAt_id.prod (c4_comp hrp_j_3an (analyticAt_id.prod (hwj_pi.prod analyticAt_const)) rfl)) (Prod.ext rfl hy0_eq_xj0.symm)
    have hσiτ_0 : sourceRayDensity R.lift 0 i z (R.lift.hitTime 0 i j z) = 1 := (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans hrp_iτ_R hRρ))).2.2
    have hσj_inv_an : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹) 0 :=
      hσj0_an.fun_inv (by rw [← c4_jt_eval_zero jetCalc N hσ_eq, hσiτ_0]; exact one_ne_zero)
    have hσi_inv_an : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z))⁻¹) 0 :=
      hσiτ_an.fun_inv (by rw [hσiτ_0]; exact one_ne_zero)
    have hσj_inv2_an : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹ ^ 2) 0 :=
      (hσj_inv_an.fun_mul hσj_inv_an).congr (Filter.Eventually.of_forall fun ε => (sq _).symm)
    have hσi_inv2_an : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z))⁻¹ ^ 2) 0 :=
      (hσi_inv_an.fun_mul hσi_inv_an).congr (Filter.Eventually.of_forall fun ε => (sq _).symm)
    have hσ_inv2_eq : jetTrunc N (fun ε => (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹ ^ 2) =
        jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z))⁻¹ ^ 2) := by
      rw [c4_jt_pow2 jetCalc N hσj_inv_an, c4_jt_pow2 jetCalc N hσi_inv_an,
          c4_jt_inv_congr jetCalc N hσj0_an hσiτ_an (by rw [← c4_jt_eval_zero jetCalc N hσ_eq, hσiτ_0]; exact one_ne_zero) hσ_eq.symm]
    -- Combine and cancel units deriv (η_i ε) (s_i ε (τ_src ε)) ν_i (= 1 at 0) and σ_i(τ_src)⁻¹^2 (= 1 at 0)!
    have hcomb := htn_vel_ratio
    have hdsj_0_an : AnalyticAt ℂ (fun ε => deriv (s_j ε (w_j ε)) 0) 0 := by
      let G : (ℂ × P9Pt) × ℂ → ℂ := fun q => s_j q.1.1 q.1.2 q.2
      have hG : AnalyticAt ℂ G ((0, w_j 0), 0) := c4_comp hsj_3an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
      exact c4_comp (jetCalc.2.1.2.1 hG) ((analyticAt_id.prod hwj_pi).prod analyticAt_const) rfl
    have hdsi_τ_an : AnalyticAt ℂ (fun ε => deriv (s_i ε) (R.lift.hitTime ε i j z)) 0 := c4_slice_curve (jetCalc.2.1.2.1 hsi_an) hτ_src_an rfl
    have hηd_an : AnalyticAt ℂ (fun ε => deriv (η_i ε) (s_i ε (R.lift.hitTime ε i j z)) ν_i) 0 := c4_slice_curve hηi_d_an hsi_τ_an hsi_0_eq_τ10
    have htn_i_d_an : AnalyticAt ℂ (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) (R.lift.hitTime ε i j z) ν_i) 0 := by
      have htn_i_2an := c4_comp (htoNormalA _ ⟨h0b, mem_ball_zero_iff.mpr (lt_trans hrp_iτ_R hRρ)⟩) (analyticAt_fst.prod hrp_i_2an) rfl
      refine (c4_slice_curve (jetCalc.2.1.2.1 (c4_proj_comp ν_i htn_i_2an)) hτ_src_an rfl).congr ?_
      filter_upwards [c4_ev_an_tendsto htn_i_2an (continuousAt_id.prodMk hτ_src_an.continuousAt).tendsto] with ε hε
      have hd := (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
      exact ((ContinuousLinearMap.proj ν_i).hasFDerivAt.comp_hasDerivAt _ hd).deriv
    have hsl_j : AnalyticAt ℂ (fun ε => L.affineSlope ε j (w_j ε)) 0 := c4_slice_curve hFj.2.2.2.2.2.1 hwj_pi rfl
    have hsl_i : AnalyticAt ℂ (fun ε => L.affineSlope ε i z) 0 := c4_slice_eps hFi.2.2.2.2.2.1
    rw [hPush_j_vel, c4_jt_mul jetCalc N hc_an htn_i_d_an, hPush_i_vel,
        c4_jt_mul jetCalc N hdsj_0_an (hs1inv_an.fun_mul hηd_an), c4_jt_mul jetCalc N hs1inv_an hηd_an,
        c4_jt_mul jetCalc N hdsi_τ_an hηd_an, hdsj_eq, hdsi_eq,
        c4_jt_mul jetCalc N hsl_j hσj_inv2_an,
        c4_jt_mul jetCalc N hsl_i hσi_inv2_an,
        hσ_inv2_eq] at hcomb
    have hU1 := (c4_jt_inv_mul jetCalc N hηd_an (by rw [hsi_0_eq_τ10, hηi_d0]; exact one_ne_zero)).2
    have hU2 := (c4_jt_inv_mul jetCalc N hσi_inv2_an (by rw [hσiτ_0]; norm_num)).2
    rw [c4_jt_mul jetCalc N hsl_j hs1inv_an, c4_jt_mul jetCalc N hc_an hsl_i]
    set U1 := jetTrunc N (fun ε => deriv (η_i ε) (s_i ε (R.lift.hitTime ε i j z)) ν_i)
    set U1i := jetTrunc N (fun ε => (deriv (η_i ε) (s_i ε (R.lift.hitTime ε i j z)) ν_i)⁻¹)
    set U2 := jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z))⁻¹ ^ 2)
    set U2i := jetTrunc N (fun ε => ((sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z))⁻¹ ^ 2)⁻¹)
    set A := jetTrunc N (fun ε => L.affineSlope ε j (w_j ε)) * jetTrunc N s1inv_fn
    set B := jetTrunc N c_src * jetTrunc N (fun ε => L.affineSlope ε i z)
    have hAB : (A - B) * (U1 * U2) = 0 := by linear_combination hcomb
    have hInv : (U1 * U2) * (U1i * U2i) = 1 := by linear_combination U2 * U2i * hU1 + hU2
    linear_combination (U1i * U2i) * hAB - (A - B) * hInv
  exact hsl_ratio


private theorem c4_norm_stepA_factor
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {η_s r_u : ℝ}
    (a_i τ_fn cu_fn : ℂ → ℂ) (fi σ_i : ℂ → ℂ → ℂ) (Fu_i : ℂ → ℂ → P57Matrix ℂ)
    (s2_i s2_j s2_j' : Fin 2 → ℂ → ℂ) (O_ij : ℂ → P57Matrix ℂ)
    (hη_s : 0 < η_s) (hr_u : 0 < r_u)
    (hai_an : AnalyticAt ℂ a_i 0) (hτ_an0 : AnalyticAt ℂ τ_fn 0) (hτ0_mem : τ_fn 0 ∈ ball (0 : ℂ) r_u)
    (hcu_an : AnalyticAt ℂ cu_fn 0)
    (hs2i_an : ∀ q, AnalyticAt ℂ (s2_i q) 0)
    (hs2j_an : ∀ q, AnalyticAt ℂ (s2_j q) 0)
    (hs2j_eq_sp : ∀ q : Fin 2, jetTrunc N (s2_j q) = jetTrunc N (s2_j' q))
    (hσ_ne0 : σ_i 0 0 ≠ 0) (hσ_neτ : σ_i 0 (τ_fn 0) ≠ 0)
    (hF_ode_all : ∀ ε ∈ ball (0 : ℂ) η_s, ∃ q_pot : ℂ → ℂ, IsOpticalFundamentalOn (ball (0 : ℂ) r_u) q_pot (Fu_i ε))
    (hfi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => fi w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hσi_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => σ_i w.1 w.2) (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hFu_an : ∀ a' b', AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Fu_i w.1 w.2 a' b') (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hV_an : ∀ r' : Fin 2, AnalyticOnNhd ℂ (fun w : ℂ × ℂ => c4_wronskianVec (Fu_i w.1) (σ_i w.1) w.2 r')
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hV_ball : ∀ r' : Fin 2, ∀ u ∈ ball (0 : ℂ) r_u,
      jetTrunc N (fun ε => c4_wronskianVec (Fu_i ε) (σ_i ε) u r') =
        jetTrunc N (fun ε => c4_wronskianVec (Fu_i ε) (σ_i ε) 0 r'))
    (hα_norm_an : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => Fu_i w.1 w.2 0 1 / (σ_i w.1 0 * σ_i w.1 w.2))
      (ball (0 : ℂ) η_s ×ˢ ball (0 : ℂ) r_u))
    (hα_ball : ∀ u ∈ ball (0 : ℂ) r_u,
      jetTrunc N (fun ε => Fu_i ε u 0 1 / (σ_i ε 0 * σ_i ε u) - a_i ε * fi ε u) = 0)
    (hRehit_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      (∀ r' : Fin 2, s2_j' r' ε = ((O_ij ε).mulVec (c4_wronskianVec (Fu_i ε) (σ_i ε) (τ_fn ε))) r') ∧
      (∀ r' : Fin 2, c4_wronskianVec (Fu_i ε) (σ_i ε) 0 r' = s2_i r' ε) ∧
      (Fu_i ε (τ_fn ε)).det = 1 ∧
      O_ij ε = !![(1 : ℂ), 0; 0, cu_fn ε] * Fu_i ε (τ_fn ε)) :
    let s2i : JetAlgebra N := jetTrunc N (s2_i 0)
    let s2ii : JetAlgebra N := jetTrunc N (fun ε => (s2_i 0 ε)⁻¹)
    let ds2i : JetAlgebra N := jetTrunc N (s2_i 1)
    let s2j : JetAlgebra N := jetTrunc N (s2_j 0)
    let s2ji : JetAlgebra N := jetTrunc N (fun ε => (s2_j 0 ε)⁻¹)
    let ds2j : JetAlgebra N := jetTrunc N (s2_j 1)
    c4_jtMat N O_ij =
      !![s2j, 0; ds2j, s2ji] * !![1, jetTrunc N (fun ε => a_i ε * fi ε (τ_fn ε)); 0, jetTrunc N cu_fn] *
        !![s2ii, 0; -ds2i, s2i] := by
  intro s2i s2ii ds2i s2j s2ji ds2j
  let V : ℂ × ℂ → Fin 2 → ℂ := fun w => c4_wronskianVec (Fu_i w.1) (σ_i w.1) w.2
  let α_norm : ℂ × ℂ → ℂ := fun w => Fu_i w.1 w.2 0 1 / (σ_i w.1 0 * σ_i w.1 w.2)
  have hτ1_an : AnalyticAt ℂ (fun ε => fi ε (τ_fn ε)) 0 :=
    (hfi_an (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩).comp_of_eq (analyticAt_id.prod hτ_an0) rfl
  have hFu_τ_an : ∀ a b, AnalyticAt ℂ (fun ε => Fu_i ε (τ_fn ε) a b) 0 := fun a b =>
    (hFu_an a b (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩).comp_of_eq (analyticAt_id.prod hτ_an0) rfl
  have hσi_0_an : AnalyticAt ℂ (fun ε => σ_i ε 0) 0 := c4_slice_eps (hσi_an (0, 0) ⟨mem_ball_self hη_s, mem_ball_self hr_u⟩)
  have hσi_τ_an : AnalyticAt ℂ (fun ε => σ_i ε (τ_fn ε)) 0 :=
    (hσi_an (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩).comp_of_eq (analyticAt_id.prod hτ_an0) rfl
  have hdσi_τ_an : AnalyticAt ℂ (fun ε => deriv (σ_i ε) (τ_fn ε)) 0 :=
    (jetCalc.2.1.2.1 (hσi_an (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩)).comp_of_eq (analyticAt_id.prod hτ_an0) rfl
  have hs2i_eq_σ0 : s2i = jetTrunc N (fun ε => σ_i ε 0) := by
    refine c4_jt_congr jetCalc N ?_
    filter_upwards [hRehit_ev, (isOpen_ball (ε := η_s)).mem_nhds (mem_ball_self hη_s)] with ε hR hεs
    obtain ⟨_, hF_ode⟩ := hF_ode_all ε hεs
    have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs => (hσi_an (ε, s) ⟨hεs, hs⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    rw [← hR.2.1 0]; exact congrFun (c4_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).1 0
  have hVτ_eq_cauchy : ∀ r' : Fin 2, jetTrunc N (fun ε => V (ε, τ_fn ε) r') = jetTrunc N (s2_i r') := fun r' => by
    have h1 := c4_jt_comp_eq_1d jetCalc N
      (F := fun w : ℂ × ℂ => V w r') (G := fun w : ℂ × ℂ => V (w.1, 0) r')
      (hV_an r' (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩)
      ((hV_an r' (0, 0) ⟨mem_ball_self hη_s, mem_ball_self hr_u⟩).comp_of_eq (analyticAt_fst.prod (analyticAt_const (v := (0 : ℂ)))) rfl)
      hτ_an0 (Filter.eventually_of_mem ((isOpen_ball (ε := r_u)).mem_nhds hτ0_mem) (hV_ball r'))
    exact h1.trans (c4_jt_congr jetCalc N (hRehit_ev.mono fun ε hR => hR.2.1 r'))
  have hFu_mul_s2 : ∀ r' : Fin 2,
      jetTrunc N (fun ε => ((Fu_i ε (τ_fn ε)).mulVec (fun q => s2_i q ε)) r') =
        jetTrunc N (fun ε => opticalCauchyJet (σ_i ε) (τ_fn ε) r') := fun r' => by
    have hR_ev : (fun ε => ((Fu_i ε (τ_fn ε)).mulVec (V (ε, τ_fn ε))) r') =ᶠ[𝓝 (0 : ℂ)]
        fun ε => opticalCauchyJet (σ_i ε) (τ_fn ε) r' := by
      filter_upwards [(isOpen_ball (ε := η_s)).mem_nhds (mem_ball_self hη_s),
        hτ_an0.continuousAt.preimage_mem_nhds ((isOpen_ball (ε := r_u)).mem_nhds hτ0_mem)] with ε hεs hτb
      obtain ⟨_, hF_ode⟩ := hF_ode_all ε hεs
      have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs => (hσi_an (ε, s) ⟨hεs, hs⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      exact congrFun ((c4_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).2.1 _ hτb) r'
    rw [← c4_jt_congr jetCalc N hR_ev]
    have hVτ_an : ∀ q, AnalyticAt ℂ (fun ε => V (ε, τ_fn ε) q) 0 := fun q =>
      (hV_an q (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩).comp_of_eq (analyticAt_id.prod hτ_an0) rfl
    show jetTrunc N (fun ε => ∑ q : Fin 2, Fu_i ε (τ_fn ε) r' q * s2_i q ε) =
      jetTrunc N (fun ε => ∑ q : Fin 2, Fu_i ε (τ_fn ε) r' q * V (ε, τ_fn ε) q)
    rw [c4_jt_sum jetCalc N Finset.univ _ fun q _ => (hFu_τ_an r' q).fun_mul (hs2i_an q),
        c4_jt_sum jetCalc N Finset.univ _ fun q _ => (hFu_τ_an r' q).fun_mul (hVτ_an q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [c4_jt_mul jetCalc N (hFu_τ_an r' q) (hs2i_an q), c4_jt_mul jetCalc N (hFu_τ_an r' q) (hVτ_an q), hVτ_eq_cauchy q]
  have hs2j_eq_στ : s2j = jetTrunc N (fun ε => σ_i ε (τ_fn ε)) := by
    rw [show s2j = jetTrunc N (s2_j 0) from rfl, hs2j_eq_sp 0]
    have h1 : s2_j' 0 =ᶠ[𝓝 (0 : ℂ)] fun ε => σ_i ε (τ_fn ε) := by
      filter_upwards [hRehit_ev, (isOpen_ball (ε := η_s)).mem_nhds (mem_ball_self hη_s),
        hτ_an0.continuousAt.preimage_mem_nhds ((isOpen_ball (ε := r_u)).mem_nhds hτ0_mem)] with ε hR hεs hτb
      rw [hR.1 0, hR.2.2.2, ← Matrix.mulVec_mulVec]
      obtain ⟨_, hF_ode⟩ := hF_ode_all ε hεs
      have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs => (hσi_an (ε, s) ⟨hεs, hs⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      rw [(c4_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).2.1 _ hτb]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, opticalCauchyJet]
    exact c4_jt_congr jetCalc N h1
  have hds2j_eq_cu : ds2j = jetTrunc N cu_fn * jetTrunc N (fun ε => deriv (σ_i ε) (τ_fn ε)) := by
    rw [show ds2j = jetTrunc N (s2_j 1) from rfl, hs2j_eq_sp 1]
    have h1 : s2_j' 1 =ᶠ[𝓝 (0 : ℂ)] fun ε => cu_fn ε * deriv (σ_i ε) (τ_fn ε) := by
      filter_upwards [hRehit_ev, (isOpen_ball (ε := η_s)).mem_nhds (mem_ball_self hη_s),
        hτ_an0.continuousAt.preimage_mem_nhds ((isOpen_ball (ε := r_u)).mem_nhds hτ0_mem)] with ε hR hεs hτb
      rw [hR.1 1, hR.2.2.2, ← Matrix.mulVec_mulVec]
      obtain ⟨_, hF_ode⟩ := hF_ode_all ε hεs
      have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs => (hσi_an (ε, s) ⟨hεs, hs⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      rw [(c4_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u).2.1 _ hτb]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, opticalCauchyJet]
    exact (c4_jt_congr jetCalc N h1).trans (c4_jt_mul jetCalc N hcu_an hdσi_τ_an)
  have hFu01_eq : jetTrunc N (fun ε => Fu_i ε (τ_fn ε) 0 1) =
      s2i * s2j * jetTrunc N (fun ε => a_i ε * fi ε (τ_fn ε)) := by
    have hα_τ := c4_jt_comp_zero_1d jetCalc N (fun w => α_norm w - a_i w.1 * fi w.1 w.2) τ_fn
      ((hα_norm_an (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩).fun_sub
        ((hai_an.comp_of_eq analyticAt_fst rfl).fun_mul (hfi_an (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩)))
      hτ_an0 (Filter.eventually_of_mem ((isOpen_ball (ε := r_u)).mem_nhds hτ0_mem) hα_ball)
    have hα_an_τ : AnalyticAt ℂ (fun ε => α_norm (ε, τ_fn ε)) 0 :=
      (hα_norm_an (0, τ_fn 0) ⟨mem_ball_self hη_s, hτ0_mem⟩).comp_of_eq (analyticAt_id.prod hτ_an0) rfl
    rw [c4_jt_sub jetCalc N hα_an_τ (hai_an.fun_mul hτ1_an)] at hα_τ
    have hα_eq : jetTrunc N (fun ε => α_norm (ε, τ_fn ε)) = jetTrunc N (fun ε => a_i ε * fi ε (τ_fn ε)) :=
      sub_eq_zero.mp hα_τ
    have h01_ev : (fun ε => Fu_i ε (τ_fn ε) 0 1) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (σ_i ε 0 * σ_i ε (τ_fn ε)) * α_norm (ε, τ_fn ε) := by
      filter_upwards [hσi_0_an.continuousAt.eventually_ne hσ_ne0, hσi_τ_an.continuousAt.eventually_ne hσ_neτ] with ε h1 h2
      dsimp only [α_norm]; exact (mul_div_cancel₀ _ (mul_ne_zero h1 h2)).symm
    rw [c4_jt_congr jetCalc N h01_ev, c4_jt_mul jetCalc N (hσi_0_an.fun_mul hσi_τ_an) hα_an_τ,
        c4_jt_mul jetCalc N hσi_0_an hσi_τ_an, ← hs2i_eq_σ0, ← hs2j_eq_στ, hα_eq]
  have hs2i_0_ne : s2_i 0 0 ≠ 0 := by rw [c4_jt_eval_zero jetCalc N hs2i_eq_σ0]; exact hσ_ne0
  have hs2j_0_ne : s2_j 0 0 ≠ 0 := by rw [c4_jt_eval_zero jetCalc N hs2j_eq_στ]; exact hσ_neτ
  have hs2i_inv := c4_jt_inv_mul jetCalc N (hs2i_an 0) hs2i_0_ne
  have hs2j_inv := c4_jt_inv_mul jetCalc N (hs2j_an 0) hs2j_0_ne
  set ds2_τ : JetAlgebra N := jetTrunc N (fun ε => deriv (σ_i ε) (τ_fn ε))
  set aτ : JetAlgebra N := jetTrunc N (fun ε => a_i ε * fi ε (τ_fn ε))
  have hFu_fac : c4_jtMat N (fun ε => Fu_i ε (τ_fn ε)) =
      !![s2j, s2j * aτ; ds2_τ, ds2_τ * aτ + s2ji] * !![s2ii, 0; -ds2i, s2i] := by
    apply c4_mat_of_col0_entry01_det _ s2i s2ii ds2i s2j s2ji ds2_τ aτ hs2i_inv.2 hs2j_inv.2
    · have h1 := (c4_jt_congr jetCalc N (hRehit_ev.mono fun ε hR => hR.2.2.1)).trans (c4_jt_one jetCalc N)
      have e : (fun ε => (Fu_i ε (τ_fn ε)).det) = fun ε =>
          Fu_i ε (τ_fn ε) 0 0 * Fu_i ε (τ_fn ε) 1 1 - Fu_i ε (τ_fn ε) 0 1 * Fu_i ε (τ_fn ε) 1 0 := funext fun _ => Matrix.det_fin_two _
      rw [e, c4_jt_sub jetCalc N ((hFu_τ_an 0 0).fun_mul (hFu_τ_an 1 1)) ((hFu_τ_an 0 1).fun_mul (hFu_τ_an 1 0)),
          c4_jt_mul jetCalc N (hFu_τ_an 0 0) (hFu_τ_an 1 1), c4_jt_mul jetCalc N (hFu_τ_an 0 1) (hFu_τ_an 1 0)] at h1
      exact h1
    · have h1 := (hFu_mul_s2 0).trans hs2j_eq_στ.symm
      have e : (fun ε => ((Fu_i ε (τ_fn ε)).mulVec (fun q => s2_i q ε)) 0) =
          fun ε => Fu_i ε (τ_fn ε) 0 0 * s2_i 0 ε + Fu_i ε (τ_fn ε) 0 1 * s2_i 1 ε := funext fun _ => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [e, c4_jt_add jetCalc N ((hFu_τ_an 0 0).fun_mul (hs2i_an 0)) ((hFu_τ_an 0 1).fun_mul (hs2i_an 1)),
          c4_jt_mul jetCalc N (hFu_τ_an 0 0) (hs2i_an 0), c4_jt_mul jetCalc N (hFu_τ_an 0 1) (hs2i_an 1)] at h1
      exact h1
    · have h1 := hFu_mul_s2 1
      have e : (fun ε => ((Fu_i ε (τ_fn ε)).mulVec (fun q => s2_i q ε)) 1) =
          fun ε => Fu_i ε (τ_fn ε) 1 0 * s2_i 0 ε + Fu_i ε (τ_fn ε) 1 1 * s2_i 1 ε := funext fun _ => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [e, c4_jt_add jetCalc N ((hFu_τ_an 1 0).fun_mul (hs2i_an 0)) ((hFu_τ_an 1 1).fun_mul (hs2i_an 1)),
          c4_jt_mul jetCalc N (hFu_τ_an 1 0) (hs2i_an 0), c4_jt_mul jetCalc N (hFu_τ_an 1 1) (hs2i_an 1)] at h1
      exact h1
    · exact hFu01_eq
  have hdiag_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun ε => (!![(1 : ℂ), 0; 0, cu_fn ε] : Matrix (Fin 2) (Fin 2) ℂ) a b) 0 := fun a b => by
    fin_cases a <;> fin_cases b <;> [exact analyticAt_const; exact analyticAt_const; exact analyticAt_const; exact hcu_an]
  have hdiag_jt : c4_jtMat N (fun ε => (!![(1 : ℂ), 0; 0, cu_fn ε] : Matrix (Fin 2) (Fin 2) ℂ)) = !![1, 0; 0, jetTrunc N cu_fn] := by
    ext a b; fin_cases a <;> fin_cases b <;> [exact c4_jt_one jetCalc N; exact c4_jt_zero jetCalc N; exact c4_jt_zero jetCalc N; rfl]
  have hmat_eq : c4_jtMat N O_ij = c4_jtMat N (fun ε => !![(1 : ℂ), 0; 0, cu_fn ε] * Fu_i ε (τ_fn ε)) := by
    ext a b; exact c4_jt_congr jetCalc N (hRehit_ev.mono fun ε hR => congrFun (congrFun hR.2.2.2 a) b)
  rw [hmat_eq, c4_jtMat_mul jetCalc N hdiag_an hFu_τ_an, hdiag_jt, hFu_fac, ← Matrix.mul_assoc]
  congr 1; ext a b; fin_cases a <;> fin_cases b
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hds2j_eq_cu]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hds2j_eq_cu]; ring

private theorem c4_norm_optical_and_scalars
    (reparam : T_4_2_flow_reparam) (est : T_4_2_hit_estimates) (unique : T_4_2_hit_unique)
    (sbr : T_4_2_sky_branch) (rehit : T_5_3_density_at_selected_rehit)
    (resPot : T_5_3_density_residual_of_physical_potential)
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1) (hTimeClock : T_6_2_an32_time_clock)
    (compInv : T_6_2_compact_parameter_inverse) (compCong : T_6_jet_multivariate_comp_congruent)
    {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac r_ode ρE δ_sm R_sm rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {E4 : ℂ × MPt → MPt} {dens : ℂ × MPt → ℂ} {M : K5Chart → ℂ × P9Pt → P9Pt}
    {Y_j Z_j F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (hC : IsFiniteContactStage C) (hSrc : IsSourceStageReadout C R) (hAnSrc : IsAnalyticSourceReadout C R)
    (hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (hStrict : IsStrictSourceContactMultiplierV2 C R) (hSel : IsSourceSelectedTractor Λ C R)
    (hη_5b : 0 < η_5b) (_hR_hit : 0 < R_hit) (_h3RT : 3 * R_hit ≤ T_hit) (hRρ : R_hit < ρ₀)
    (hm : 0 < m) (hδ₁ : 0 < δ₁) (hR₁65 : R₁ ≤ 65 / 64)
    (hρ_jacT : ρ_jac ≤ T_hit) (hρ_eq : ρ = 200 * δ₁) (hρX_eq : ρX = 600 * δ₁)
    (hρX_jac : ρX ≤ ρ_jac) (h300 : 300 * δ₁ ≤ r_ode) (hδ₁R : δ₁ ≤ R_hit)
    (h18R : 18 * δ₁ < R_hit / 5) (h600T : 600 * δ₁ < T_hit)
    (hcanonR : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hρ₀rPt : ρ₀ ≤ rPt) (hrPtR : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hδsm_lt : δ_sm < min δ (min δ₁ (r / 4))) (hRsm_lt : R_sm < Rd) (hRsm_R1 : R_sm < R₁)
    (hChart : ∀ l, C.chart l ⊆ k5Tube δ_sm R_sm)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀))
    (htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2) (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (hRicCong : ∀ x ∈ ball (0 : MPt) ρ₀, ∀ a b : Index,
      jetTrunc N (fun ε => generationRicci (g_off ε) x a b) = jetTrunc N (fun ε => (ε * Λ) * g_off ε x a b))
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit, γ (0, x, v, t) = x + t • v)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
        (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart))
    (hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hdensA : AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hM0 : ∀ l, ∀ z ∈ k5Tube δ Rd, M l (0, z) = generationFlatToPhysical z)
    (hMjacA : ∀ l a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => ((Y_j l v)⁻¹ * Z_j l v) a' b')
      ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) ρ_jac))
    (hF0A : ∀ l a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => F_0 l v a' b')
      ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) r_ode))
    (hLraw : L.toRawSourceOpticalLift = R.lift) (_hLtn : L.toNormal = toNormal)
    (hAch : A.chartRadius = R_hit) (hAtm : A.timeRadius = T_hit)
    (hAfr : A.frame = fun ε x => F (ε, x)) (hAgeo : A.geodesic = fun ε x v t => γ (ε, x, v, t))
    (hTr : IsFinitePhysicalRayTransport P Λ C (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m) L A R)
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z)⁻¹] *
          F_0 l ((ε, M l (ε, z)), u / an20ChartUnit (Y_base ε) l z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (hPhysAll : ∀ l, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      let η_p := fun t => γ (q.1, hitBase (P.physicalChart l) q.2, canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t)
      let Φ_p := fun t => dens (q.1, E4 (q.1, η_p t))
      let M_j := fun t => (Y_j l (q, t))⁻¹ * Z_j l (q, t)
      (∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖η_p t‖ < ρ₀ ∧ ‖η_p t‖ < ρE ∧ ‖E4 (q.1, η_p t)‖ < ρE ∧
        AnalyticAt ℂ Φ_p t ∧ ‖(Φ_p t) ^ 2 - 1‖ ≤ 1 / 2 ∧
        (Y_j l (q, t)).det ≠ 0 ∧ (matDeriv 1 M_j t).det ≠ 0 ∧
        metricPair (g_off q.1 (η_p t)) (deriv η_p t) (deriv η_p t) = 0 ∧
        opticalPotential M_j t =
          (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g_off q.1)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g_off q.1)) (η_p t)))
            (deriv η_p t) (deriv η_p t)) ∧
      (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (r_u : ℝ), 0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 →
        IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
          (opticalPotential (fun u => M_j (an32Time Φ_p ρX a_u u)))
          (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 l (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u])))
    (hThk : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ l, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base ε) l false z = M l (ε, z) ∧
      storedMoser (Y_base ε) l false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base ε (.moserMultiplier l false) z ≠ 0 ∧
      Y_base ε (.moserMultiplier l false) z * Y_base ε (.moserMultiplier l true) z = 1)
    (hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) false x = E4 (ε, x) ∧ Y_base ε (.density false) x = dens (ε, x))
    (hOv : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η_ov i j),
      (i.2 ≠ j.2 → 1 / 2 < ‖M i (ε, z) 3‖) ∧
      (i.1 ≠ j.1 → 1 / 2 < ‖M i (ε, z) 4‖) ∧
      Y_base ε (.multiplier i j false) z ≠ 0 ∧
      Y_base ε (.multiplier i j false) z * Y_base ε (.multiplier i j true) z = 1 ∧
      storedMoser (Y_base ε) j false (storedPoint (Y_base ε) i j z) =
        hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
          i j (storedMoser (Y_base ε) i false z))
    (hPtOv : ∀ ε ∈ ball (0 : ℂ) η_5b,
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
      let Y := an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z)⁻¹] *
          F_0 l ((ε, M l (ε, z)), u / an20ChartUnit (Y_base ε) l z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)
      let O₀ := fun i j => hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
      let φ₀ := hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let c₀ := hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart φ₀
      (∀ i j, ∀ z ∈ launchConjugateOverlap Y D.chart O₀ φ₀ i j,
        launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z ∧
        an49NormalizedMultiplier Y φ₀ c₀ i j z = Y (.multiplier i j false) z) ∧
      (∀ l, ∀ y ∈ k5Tube δ Rd, storedMoser Y l true (storedMoser Y l false y) = y))
    (hFields : ∀ l, ∀ y ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ‖ft2RayBase l y‖ + (2 * ρ_ray) * ‖ft2RayDir l y‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2 b) (0, y, t)) ∧
        R.lift.rayPoint 0 l y t = ft2RayPoint l y t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a' b') (0, y, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 l v.2) (0, y) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 l v.2 q) (0, y)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 l v.2) (0, y) ∧
      L.physicalHitTime 0 l y = 0 ∧
      L.chartToPhysical 0 l y = generationFlatToPhysical y ∧
      L.affineSlope 0 l y = generationHilbertFrameSign l)
    (hOvData : ∀ i j, ∀ z ∈ C.overlap i j,
      R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < min ρ_ray (T_hit / 4) ∧
      z ∈ launchOverlapCore δ Rd η_ov i j ∧ k5Transition i j z ∈ k5Tube δ_sm R_sm)
    (hPush : ∀ l, ∀ y ∈ C.chart l,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l y τ
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε l y t) a) =
            jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
              canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε l y τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
                canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), u)) (s ε t) a))
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j)
    (hVelRatio : ∀ a : Index,
      jetTrunc N (fun ε => deriv (R.lift.rayPoint ε j (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z)) 0 a) =
        jetTrunc N (fun ε => (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) *
          deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) a)) :
    let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
      (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
      (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
        F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
      (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
    let storedZ := fun ε l z' => storedMoser (Y ε) l true (L.chartToPhysical ε l z')
    let w_j : ℂ → P9Pt := fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
    let c_src : ℂ → ℂ := fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z
    let s2i : JetAlgebra N := jetTrunc N (fun ε => Y ε (.cauchy i 0) (storedZ ε i z))
    let s2ii : JetAlgebra N := jetTrunc N (fun ε => (Y ε (.cauchy i 0) (storedZ ε i z))⁻¹)
    let ds2i : JetAlgebra N := jetTrunc N (fun ε => Y ε (.cauchy i 1) (storedZ ε i z))
    let s2j : JetAlgebra N := jetTrunc N (fun ε => Y ε (.cauchy j 0) (storedZ ε j (w_j ε)))
    let s2ji : JetAlgebra N := jetTrunc N (fun ε => (Y ε (.cauchy j 0) (storedZ ε j (w_j ε)))⁻¹)
    let ds2j : JetAlgebra N := jetTrunc N (fun ε => Y ε (.cauchy j 1) (storedZ ε j (w_j ε)))
    let α_i : JetAlgebra N := jetTrunc N (fun ε => sourceReadoutAffineOffset R ε i z (L.physicalHitTime ε i z))
    let α_j : JetAlgebra N := jetTrunc N (fun ε => sourceReadoutAffineOffset R ε j (w_j ε) (L.physicalHitTime ε j (w_j ε)))
    let α_τ : JetAlgebra N := jetTrunc N (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z))
    let C_i : JetAlgebra N := jetTrunc N (fun ε => an20ChartUnit (Y ε) i (storedZ ε i z) * L.affineSlope ε i z)
    let C_ji : JetAlgebra N := jetTrunc N (fun ε => (an20ChartUnit (Y ε) j (storedZ ε j (w_j ε)) * L.affineSlope ε j (w_j ε))⁻¹)
    c4_jtMat N (fun ε => storedOptical (Y ε) i j false (storedZ ε i z)) =
      !![s2j, 0; ds2j, s2ji] *
        !![1, C_i * (α_τ - α_i + jetTrunc N c_src * α_j); 0, C_i * C_ji * jetTrunc N c_src] *
        !![s2ii, 0; -ds2i, s2i] := by
  intro Y storedZ w_j c_src s2i s2ii ds2i s2j s2ji ds2j α_i α_j α_τ C_i C_ji
  set D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
  set O₀ : ℂ → K5Chart → K5Chart → Set P9Pt := fun ε l k =>
    hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart l) (P.physicalChart k)
  set φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
    hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
  set c₀ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
    hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart (φ₀ ε)
  set X : ℂ → K5Chart → P9Pt → ℂ → MPt := fun ε =>
    an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX
  set τ_h : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
    an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε)
  set Fu : ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ := fun ε l _ z' u =>
    !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
      F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z']
  set cu : ℂ → K5Chart → K5Chart → P9Pt → ℂˣ := fun ε l k z' =>
    if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h
  have hρX0 : 0 < ρX := by linarith
  have hT_hit : 0 < T_hit := by linarith
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) η_5b := mem_ball_self hη_5b
  have hz_ch : z ∈ C.chart i := (hC.2.1 i j).2 hz
  have hz_sm : z ∈ k5Tube δ_sm R_sm := hChart i hz_ch
  have hz_D : z ∈ k5Tube δ Rd :=
    ⟨hz_sm.1.trans (hδsm_lt.trans_le (min_le_left _ _)), hz_sm.2.1.trans (hδsm_lt.trans_le (min_le_left _ _)),
     hz_sm.2.2.1.trans (hδsm_lt.trans_le (min_le_left _ _)), hz_sm.2.2.2.1.trans hRsm_lt, hz_sm.2.2.2.2.trans hRsm_lt⟩
  have hOv_z := hOvData i j z hz
  have hcore : z ∈ launchOverlapCore δ Rd η_ov i j := hOv_z.2.2.1
  have hzOvThk : z ∈ thickening m (launchOverlapCore δ Rd η_ov i j) := self_subset_thickening hm _ hcore
  have hwj0_eq : w_j 0 = k5Transition i j z := hStrict.2.2 i j z hz
  have hwj0_sm : w_j 0 ∈ k5Tube δ_sm R_sm := by rw [hwj0_eq]; exact hOv_z.2.2.2
  have hwj0_D : w_j 0 ∈ k5Tube δ Rd :=
    ⟨hwj0_sm.1.trans (hδsm_lt.trans_le (min_le_left _ _)), hwj0_sm.2.1.trans (hδsm_lt.trans_le (min_le_left _ _)),
     hwj0_sm.2.2.1.trans (hδsm_lt.trans_le (min_le_left _ _)), hwj0_sm.2.2.2.1.trans hRsm_lt, hwj0_sm.2.2.2.2.trans hRsm_lt⟩
  have hwj0_ov : w_j 0 ∈ C.overlap j i := by
    have h1 := (hC.2.2.2.2.2.1 i j z hz).1
    have hres : (fun q => residue N (C.point i j z q)) = w_j 0 := by
      funext q; rw [(hSrc.2.2.2.2 i j z hz q).2]
      change residue N (jetTrunc N (fun ε => w_j ε q)) = w_j 0 q
      unfold jetTrunc jetTruncPoly
      rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
      have h0 : ∑ k ∈ Finset.range N, (Polynomial.C (ampTaylorCoeff (fun ε => w_j ε q) (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero k), mul_zero]
      rw [h0, zero_add]; simp [ampTaylorCoeff]
    rwa [hres] at h1
  have hFi := hFields i z hz_sm
  have hFj := hFields j (w_j 0) hwj0_sm
  have hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0 := fun q => c4_slice_eps (hSrc.2.2.2.2 i j z hz q).1
  have hwj_pi : AnalyticAt ℂ w_j 0 := AnalyticAt.pi hwj_an
  have hc_an : AnalyticAt ℂ c_src 0 := c4_slice_eps (hAnSrc.2.2.2.2.2.1 i j z hz).2.1
  have hτ_src_an : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 := (hAnSrc.2.2.2.2.2.1 i j z hz).1
  have hτ0_ray : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ_ray :=
    mem_ball_zero_iff.mpr (by rw [hOv_z.1]; exact lt_of_lt_of_le hOv_z.2.1 (min_le_left _ _))
  -- Curves w_phys_i, w_phys_j, sz_i, sz_j and Moser right-inverse
  set w_phys_i : ℂ → P9Pt := fun ε => L.chartToPhysical ε i z
  set w_phys_j : ℂ → P9Pt := fun ε => L.chartToPhysical ε j (w_j ε)
  set sz_i : ℂ → P9Pt := fun ε => storedZ ε i z
  set sz_j : ℂ → P9Pt := fun ε => storedZ ε j (w_j ε)
  have hwi_an : ∀ q, AnalyticAt ℂ (fun ε => w_phys_i ε q) 0 := fun q => c4_slice_eps (hFi.2.2.2.2.1 q)
  have hwj_p_an : ∀ q, AnalyticAt ℂ (fun ε => w_phys_j ε q) 0 := fun q => c4_slice_curve (hFj.2.2.2.2.1 q) hwj_pi rfl
  have hwi0 : w_phys_i 0 = generationFlatToPhysical z := hFi.2.2.2.2.2.2.2.1
  have hwj_p0 : w_phys_j 0 = generationFlatToPhysical (w_j 0) := hFj.2.2.2.2.2.2.2.1
  have hwi0_tube : w_phys_i 0 ∈ launchPhysicalTube δ₁ R₁ := by
    rw [hwi0, ← hM0 i z hz_D, ← (hThk 0 h0b i z (self_subset_thickening hm _ hz_D)).1]
    exact (hThk 0 h0b i z (self_subset_thickening hm _ hz_D)).2.1
  have hwj0_tube : w_phys_j 0 ∈ launchPhysicalTube δ₁ R₁ := by
    rw [hwj_p0, ← hM0 j (w_j 0) hwj0_D, ← (hThk 0 h0b j (w_j 0) (self_subset_thickening hm _ hwj0_D)).1]
    exact (hThk 0 h0b j (w_j 0) (self_subset_thickening hm _ hwj0_D)).2.1
  have hMR_i := c4_moser_joint_right_inv compInv hη_5b (fun _ => rfl) (fun _ _ => self_subset_thickening hm _) hAn
    (fun l y hy => by change storedMoser (Y_base 0) l false y = _; rw [(hThk 0 h0b l y (self_subset_thickening hm _ hy)).1, hM0 l y hy])
    (fun ε hε l y hy => (hPtOv ε hε).2 l y hy) i hz_D
  have hMR_j := c4_moser_joint_right_inv compInv hη_5b (fun _ => rfl) (fun _ _ => self_subset_thickening hm _) hAn
    (fun l y hy => by change storedMoser (Y_base 0) l false y = _; rw [(hThk 0 h0b l y (self_subset_thickening hm _ hy)).1, hM0 l y hy])
    (fun ε hε l y hy => (hPtOv ε hε).2 l y hy) j hwj0_D
  have hszi0 : sz_i 0 = z := by change storedMoser (Y 0) i true (w_phys_i 0) = z; rw [hwi0]; exact hMR_i.1
  have hszj0 : sz_j 0 = w_j 0 := by change storedMoser (Y 0) j true (w_phys_j 0) = w_j 0; rw [hwj_p0]; exact hMR_j.1
  have hszi_an : ∀ q, AnalyticAt ℂ (fun ε => sz_i ε q) 0 := fun q =>
    c4_slice_curve (c4_stored_an_moser hAn i true q (self_subset_thickening hm _ hwi0_tube)) (AnalyticAt.pi hwi_an) rfl
  have hszj_an : ∀ q, AnalyticAt ℂ (fun ε => sz_j ε q) 0 := fun q =>
    c4_slice_curve (c4_stored_an_moser hAn j true q (self_subset_thickening hm _ hwj0_tube)) (AnalyticAt.pi hwj_p_an) rfl
  have hszi_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), sz_i ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz_i ε) = w_phys_i ε :=
    ((continuousAt_id.prodMk (AnalyticAt.pi hwi_an).continuousAt).tendsto.mono_right (by rw [hwi0]; exact le_rfl)).eventually hMR_i.2
  have hszj_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), sz_j ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) j false (sz_j ε) = w_phys_j ε :=
    ((continuousAt_id.prodMk (AnalyticAt.pi hwj_p_an).continuousAt).tendsto.mono_right (by rw [hwj_p0]; exact le_rfl)).eventually hMR_j.2
  -- Overlap persistence along sz_i ε and identification storedPoint (Y_base ε) i j (sz_i ε) ≡ sz_j ε
  have hsp_an : ∀ q, AnalyticAt ℂ (fun ε => storedPoint (Y_base ε) i j (sz_i ε) q) 0 := fun q =>
    c4_slice_curve (c4_stored_an_contact hAn i j q hzOvThk) (AnalyticAt.pi hszi_an) hszi0
  have hwi_ov_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      ε ∈ ball (0 : ℂ) η_5b ∧ w_phys_i ε ∈ launchPhysicalTube δ₁ R₁ ∧
      sz_i ε ∈ thickening m (launchOverlapCore δ Rd η_ov i j) ∧
      sz_i ε ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) i false (sz_i ε) = w_phys_i ε ∧
      w_phys_i ε ∈ O₀ ε i j ∧ storedPoint (Y_base ε) i j (sz_i ε) ∈ k5Tube δ Rd ∧
      sz_i ε ∈ launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε) i j := by
    have hdir_lt : ‖if (P.physicalChart i).1 = (P.physicalChart j).1 then w_phys_i 0 3 else (w_phys_i 0 3)⁻¹‖ < 5 / 4 ∧
        ‖if (P.physicalChart i).2 = (P.physicalChart j).2 then w_phys_i 0 4 else (w_phys_i 0 4)⁻¹‖ < 5 / 4 := by
      have hpc := hP.2.2.2.1
      have h3 : w_phys_i 0 3 = -z 2 := by rw [hwi0]; rfl
      have h4 : w_phys_i 0 4 = -z 4 := by rw [hwi0]; rfl
      have hwj2 : w_j 0 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
        rw [hwj0_eq]; unfold k5Transition k5FlipPi k5FlipKappa; cases i.1 <;> cases j.1 <;> cases i.2 <;> cases j.2 <;> simp
      have hwj4 : w_j 0 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
        rw [hwj0_eq]; unfold k5Transition k5FlipPi k5FlipKappa; cases i.1 <;> cases j.1 <;> cases i.2 <;> cases j.2 <;> simp
      have h1 : ‖if (P.physicalChart i).1 = (P.physicalChart j).1 then w_phys_i 0 3 else (w_phys_i 0 3)⁻¹‖ = ‖w_j 0 2‖ := by
        rw [hpc i, hpc j, h3, hwj2]; by_cases h : i.2 = j.2 <;> simp [h]
      have h2 : ‖if (P.physicalChart i).2 = (P.physicalChart j).2 then w_phys_i 0 4 else (w_phys_i 0 4)⁻¹‖ = ‖w_j 0 4‖ := by
        rw [hpc i, hpc j, h4, hwj4]; by_cases h : i.1 = j.1 <;> simp [h]
      rw [h1, h2]; exact ⟨lt_trans hwj0_sm.2.2.2.1 (by linarith), lt_trans hwj0_sm.2.2.2.2 (by linarith)⟩
    have hw3_ne : (P.physicalChart i).1 ≠ (P.physicalChart j).1 → w_phys_i 0 3 ≠ 0 := fun hne => by
      have h1 := (hOv 0 h0b i j z hzOvThk).1 (fun h => hne (by rw [hP.2.2.2.1 i, hP.2.2.2.1 j, h]))
      rw [hM0 i z hz_D, ← hwi0] at h1; exact norm_pos_iff.mp (by linarith)
    have hw4_ne : (P.physicalChart i).2 ≠ (P.physicalChart j).2 → w_phys_i 0 4 ≠ 0 := fun hne => by
      have h1 := (hOv 0 h0b i j z hzOvThk).2.1 (fun h => hne (by rw [hP.2.2.2.1 i, hP.2.2.2.1 j, h]))
      rw [hM0 i z hz_D, ← hwi0] at h1; exact norm_pos_iff.mp (by linarith)
    have hsp0_eq : storedPoint (Y_base 0) i j (sz_i 0) = w_j 0 := by
      have h1 : w_phys_i 0 ∈ O₀ 0 i j := by
        refine c4_sky_hit_gives_overlap reparam est sbr (hHitAt 0 h0b).1 hδ₁R h18R h600T _ _ (hcanonδ _ hwi0_tube)
          (fun hne => by have h := (hOv 0 h0b i j z hzOvThk).1 (fun he => hne (by rw [hP.2.2.2.1 i, hP.2.2.2.1 j, he])); rwa [hM0 i z hz_D, ← hwi0] at h)
          (fun hne => by have h := (hOv 0 h0b i j z hzOvThk).2.1 (fun he => hne (by rw [hP.2.2.2.1 i, hP.2.2.2.1 j, he])); rwa [hM0 i z hz_D, ← hwi0] at h)
          hdir_lt.1 hdir_lt.2
      have hφ0_eq : φ₀ 0 i j (w_phys_i 0) = w_phys_j 0 := by
        funext q
        have h := hTr.2.2.2.1 i j z hz q
        have h0 := c4_jt_eval_zero jetCalc N h
        simpa only [hLraw, generationPhysicalRay, generationRayTupleWithFrame, hAfr, hAgeo, hAch, hAtm, φ₀, w_j, w_phys_j, w_phys_i] using h0.symm
      have hov0 : z ∈ launchConjugateOverlap (Y 0) D.chart (O₀ 0) (φ₀ 0) i j := by
        refine ⟨hz_D, ?_, w_j 0, hwj0_D, ?_⟩
        · change storedMoser (Y_base 0) i false z ∈ O₀ 0 i j
          rw [(hThk 0 h0b i z (self_subset_thickening hm _ hz_D)).1, hM0 i z hz_D, ← hwi0]; exact h1
        · change storedMoser (Y_base 0) j false (w_j 0) = φ₀ 0 i j (storedMoser (Y_base 0) i false z)
          rw [(hThk 0 h0b j (w_j 0) (self_subset_thickening hm _ hwj0_D)).1, hM0 j (w_j 0) hwj0_D, ← hwj_p0,
              (hThk 0 h0b i z (self_subset_thickening hm _ hz_D)).1, hM0 i z hz_D, ← hwi0, hφ0_eq]
      have hlc := ((hPtOv 0 h0b).1 i j z hov0).1
      rw [hszi0]; change storedPoint (Y 0) i j z = w_j 0
      rw [← hlc]; unfold launchConjugateTransition
      change storedMoser (Y 0) j true (φ₀ 0 i j (storedMoser (Y_base 0) i false z)) = w_j 0
      rw [(hThk 0 h0b i z (self_subset_thickening hm _ hz_D)).1, hM0 i z hz_D, ← hwi0, hφ0_eq, hwj_p0]; exact hMR_j.1
    have hζ1_c : ContinuousAt (fun ε => if (P.physicalChart i).1 = (P.physicalChart j).1 then w_phys_i ε 3 else (w_phys_i ε 3)⁻¹) 0 := by
      split_ifs with h <;> [exact (hwi_an 3).continuousAt; exact (hwi_an 3).continuousAt.inv₀ (hw3_ne h)]
    have hζ2_c : ContinuousAt (fun ε => if (P.physicalChart i).2 = (P.physicalChart j).2 then w_phys_i ε 4 else (w_phys_i ε 4)⁻¹) 0 := by
      split_ifs with h <;> [exact (hwi_an 4).continuousAt; exact (hwi_an 4).continuousAt.inv₀ (hw4_ne h)]
    filter_upwards [isOpen_ball.mem_nhds h0b,
      (AnalyticAt.pi hwi_an).continuousAt.preimage_mem_nhds ((c4_launchPhysicalTube_isOpen δ₁ R₁).mem_nhds hwi0_tube),
      (AnalyticAt.pi hszi_an).continuousAt.preimage_mem_nhds (isOpen_thickening.mem_nhds (by rw [hszi0]; exact hzOvThk)),
      hszi_ev, hζ1_c.norm.eventually_lt continuousAt_const hdir_lt.1, hζ2_c.norm.eventually_lt continuousAt_const hdir_lt.2,
      (AnalyticAt.pi hsp_an).continuousAt.preimage_mem_nhds ((c4_k5Tube_isOpen δ Rd).mem_nhds (by rw [hsp0_eq]; exact hwj0_D))]
      with ε hε hwt hth_ov ⟨hszK, hszM⟩ hζ1 hζ2 hspK
    have hth_i := hThk ε hε i (sz_i ε) (self_subset_thickening hm _ hszK)
    have hov_ε := hOv ε hε i j (sz_i ε) hth_ov
    have hM_eq : M i (ε, sz_i ε) = w_phys_i ε := hth_i.1.symm.trans hszM
    have hO0 : w_phys_i ε ∈ O₀ ε i j :=
      c4_sky_hit_gives_overlap reparam est sbr (hHitAt ε hε).1 hδ₁R h18R h600T _ _ (hcanonδ _ hwt)
        (fun hne => by rw [← hM_eq]; exact hov_ε.1 fun he => hne (by rw [hP.2.2.2.1 i, hP.2.2.2.1 j, he]))
        (fun hne => by rw [← hM_eq]; exact hov_ε.2.1 fun he => hne (by rw [hP.2.2.2.1 i, hP.2.2.2.1 j, he]))
        hζ1 hζ2
    refine ⟨hε, hwt, hth_ov, hszK, hszM, hO0, hspK, ⟨hszK, ?_, storedPoint (Y_base ε) i j (sz_i ε), hspK, hov_ε.2.2.2.2⟩⟩
    change storedMoser (Y_base ε) i false (sz_i ε) ∈ O₀ ε i j; rw [hszM]; exact hO0
  have hsp0_eq : storedPoint (Y_base 0) i j (sz_i 0) = w_j 0 := by
    obtain ⟨_, _, _, _, hszM, _, hspK, hov0⟩ := hwi_ov_ev.self_of_nhds
    have hlc := ((hPtOv 0 h0b).1 i j (sz_i 0) hov0).1
    have hφ0_eq : φ₀ 0 i j (w_phys_i 0) = w_phys_j 0 := by
      funext q
      have h0 := c4_jt_eval_zero jetCalc N (hTr.2.2.2.1 i j z hz q)
      simpa only [hLraw, generationPhysicalRay, generationRayTupleWithFrame, hAfr, hAgeo, hAch, hAtm, φ₀, w_j, w_phys_j, w_phys_i] using h0.symm
    change storedPoint (Y 0) i j (sz_i 0) = w_j 0
    rw [← hlc]; unfold launchConjugateTransition
    change storedMoser (Y 0) j true (φ₀ 0 i j (storedMoser (Y_base 0) i false (sz_i 0))) = w_j 0
    rw [hszM, hφ0_eq, hwj_p0]; exact hMR_j.1
  -- Prove jetTrunc N (sz_j ε q) = jetTrunc N (storedPoint (Y_base ε) i j (sz_i ε) q)!
  have hφ0_ev_eq : (fun ε => φ₀ ε i j (w_phys_i ε)) =ᶠ[𝓝 (0 : ℂ)] fun ε => storedMoser (Y_base ε) j false (storedPoint (Y_base ε) i j (sz_i ε)) :=
    hwi_ov_ev.mono fun ε ⟨hε, _, hth_ov, _, hszM, _, _, _⟩ => by
      have h1 := (hOv ε hε i j (sz_i ε) hth_ov).2.2.2.2; rw [hszM] at h1; exact h1.symm
  have hszj_eq_sp : ∀ q : Fin 5, jetTrunc N (fun ε => sz_j ε q) = jetTrunc N (fun ε => storedPoint (Y_base ε) i j (sz_i ε) q) := fun q => by
    have hφ_an : ∀ s, AnalyticAt ℂ (fun ε => φ₀ ε i j (w_phys_i ε) s) 0 := fun s =>
      (c4_slice_curve (c4_stored_an_moser hAn j false s (self_subset_thickening hm _ hwj0_D)) (AnalyticAt.pi hsp_an) hsp0_eq).congr
        (hφ0_ev_eq.mono fun ε hε => congrFun hε.symm s)
    have htr_w : ∀ s : Fin 5, jetTrunc N (fun ε => w_phys_j ε s) = jetTrunc N (fun ε => φ₀ ε i j (w_phys_i ε) s) := fun s => by
      have h := hTr.2.2.2.1 i j z hz s
      simpa only [hLraw, generationPhysicalRay, generationRayTupleWithFrame, hAfr, hAgeo, hAch, hAtm, φ₀, w_j, w_phys_j, w_phys_i] using h
    have h1 := c4_comp_congr compCong N (fun p : ℂ × P9Pt => storedMoser (Y p.1) j true p.2 q)
      w_phys_j (fun ε => φ₀ ε i j (w_phys_i ε)) (w_phys_j 0) rfl hwj_p_an hφ_an
      (c4_stored_an_moser hAn j true q (self_subset_thickening hm _ hwj0_tube)) htr_w
    have h2 : (fun ε => storedMoser (Y ε) j true (φ₀ ε i j (w_phys_i ε)) q) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => storedPoint (Y_base ε) i j (sz_i ε) q := by
      filter_upwards [hwi_ov_ev, hφ0_ev_eq] with ε ⟨hε, _, _, _, _, _, hspK, _⟩ hφeq
      rw [hφeq]; exact congrFun ((hPtOv ε hε).2 j _ hspK) q
    exact h1.trans (c4_jt_congr jetCalc N h2)
  -- Setup B5c Wronskian & clock along sz_i ε
  have hai_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) 0 :=
    analyticAt_const.fun_mul (c4_slice_curve (c4_stored_an_moserMul hAn i false (self_subset_thickening hm _ hz_D)) (AnalyticAt.pi hszi_an) hszi0)
  have hai_ne0 : an20ChartUnit (Y_base 0) i (sz_i 0) ≠ 0 := by
    rw [hszi0]; exact mul_ne_zero (c4_sign_ne i) (hThk 0 h0b i z (self_subset_thickening hm _ hz_D)).2.2.1
  have hτ_an0 : AnalyticAt ℂ (fun ε => τ_h ε i j (sz_i ε)) 0 :=
    c4_slice_curve (c4_stored_an_hitTime hAn i j hzOvThk) (AnalyticAt.pi hszi_an) hszi0
  set r_u : ℝ := 2 * ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ * δ₁
  have hr_u : 0 < r_u := by have := norm_pos_iff.mpr hai_ne0; positivity
  let η_i : ℂ → ℂ → Point := fun ε t => γ (ε, hitBase (P.physicalChart i) (w_phys_i ε), canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), t)
  let Φ_i : ℂ → ℂ → ℂ := fun ε t => dens (ε, E4 (ε, η_i ε t))
  let fi : ℂ → ℂ → ℂ := fun ε u => an32Time (Φ_i ε) ρX (an20ChartUnit (Y_base ε) i (sz_i ε)) u
  let σ_i : ℂ → ℂ → ℂ := fun ε u => Φ_i ε (fi ε u)
  let Fu_i : ℂ → ℂ → P57Matrix ℂ := fun ε u =>
    !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i (sz_i ε))⁻¹] *
      F_0 i ((ε, w_phys_i ε), u / an20ChartUnit (Y_base ε) i (sz_i ε)) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i (sz_i ε)]
  let V : ℂ × ℂ → Fin 2 → ℂ := fun w => c4_wronskianVec (Fu_i w.1) (σ_i w.1) w.2
  let α_norm : ℂ × ℂ → ℂ := fun w => Fu_i w.1 w.2 0 1 / (σ_i w.1 0 * σ_i w.1 w.2)
  obtain ⟨η_s, hη_s, hη_s_le, hε_good, hηi_an, hΦi_an, hrate_b, hfi_an, hfi_mem, hσi_an,
      hFu_an, hV_an, hV_ball, hα_norm_an, hα_ball⟩ :=
    c4_norm_wronskian_alpha resPot jetCalc hClockFam hClock1 hTimeClock compCong
      hη_5b hδ₁ hρ_jacT hρX_eq hρX_jac h300 hcanonR hgA hRicCong hFA hγA
      (fun ε hε => (hHitAt ε hε).1) hE4A hdensA hMjacA hF0A hPhysAll
      i w_phys_i sz_i hwi_an hwi0_tube hai_an hai_ne0
      (hwi_ov_ev.mono fun ε h => ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  have hFu_eq : ∀ ε ∈ ball (0 : ℂ) η_s, ∀ u, Fu ε i j (sz_i ε) u = Fu_i ε u := fun ε hε u => by
    have hth := hThk ε (ball_subset_ball hη_s_le hε) i (sz_i ε) (self_subset_thickening hm _ (hε_good ε hε).2.2.2.1)
    have hM : M i (ε, sz_i ε) = w_phys_i ε := hth.1.symm.trans (hε_good ε hε).2.2.2.2.1
    simp only [Fu, Fu_i, hM]
  -- Pointwise rehit properties along sz_i ε near ε = 0 (extract τ₁, s₁, rehit, cu, and τ_norm ∈ ball 0 r_u)
  have hτ0_mem : τ_h 0 i j (sz_i 0) ∈ ball (0 : ℂ) r_u := by
    obtain ⟨_, _, _, _, hszM, hO0, hspK, _⟩ := hwi_ov_ev.self_of_nhds
    obtain ⟨_, s₀, τ₁, hhit0, _⟩ := (hHitAt 0 h0b).2 i j (w_phys_i 0) hO0
    have hw0 := hcanonδ (P.physicalChart i) hwi0_tube
    have hφ0_eq : φ₀ 0 i j (w_phys_i 0) = storedMoser (Y_base 0) j false (storedPoint (Y_base 0) i j (sz_i 0)) := hφ0_ev_eq.self_of_nhds
    have hw'0 : φ₀ 0 i j (w_phys_i 0) ∈ canonChart δ₁ (P.physicalChart j) := by
      rw [hφ0_eq]; exact hcanonδ _ (hThk 0 h0b j _ (self_subset_thickening hm _ hspK)).2.1
    obtain ⟨hτ₁_lt, _, _, hν_gt⟩ := (est (g_off 0) (fun x => F (0, x)) (fun x v t => γ (0, x, v, t)) ρ₀ R_hit 5 T_hit
      (hHitAt 0 h0b).1).2.2 δ₁ T_hit hδ₁R le_rfl (P.physicalChart i) (P.physicalChart j) (w_phys_i 0) (φ₀ 0 i j (w_phys_i 0)) s₀ τ₁ hw0 hw'0 hhit0
    have hroot0 : an20PhysRay P.physicalChart (fun x => F (0, x)) (fun x v t => γ (0, x, v, t)) (Y_base 0) i (sz_i 0) τ₁ (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 := by
      have hhit0_eq : γ (0, hitBase (P.physicalChart i) (w_phys_i 0), canonDir (fun x => F (0, x)) (P.physicalChart i) (w_phys_i 0), τ₁) =
          hitBase (P.physicalChart j) (φ₀ 0 i j (w_phys_i 0)) := hhit0.2.1
      show γ (0, hitBase _ (storedMoser (Y_base 0) i false (sz_i 0)), _, τ₁) _ = 0
      rw [hszM, hhit0_eq]; simp [hitBase]
    have hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧ an20PhysRay P.physicalChart (fun x => F (0, x)) (fun x v t => γ (0, x, v, t)) (Y_base 0) i (sz_i 0) s (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 :=
      ⟨τ₁, mem_ball_zero_iff.mpr (by linarith), hroot0⟩
    obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
    have hb0 : ‖hitBase (P.physicalChart i) (w_phys_i 0)‖ < R_hit := hw0.1.trans_le hδ₁R
    have hk0 := (hHitAt 0 h0b).1.2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir _) hb0 hw0.2.1 hw0.2.2
    have heps : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ an20PhysRay P.physicalChart (fun x => F (0, x)) (fun x v t => γ (0, x, v, t)) (Y_base 0) i (sz_i 0) s (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) = τ₁ := by
      refine (hHitAt 0 h0b).1.2.2.2.2.2.2.2.2.2.2.2.2 (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
        (hitBase (P.physicalChart i) (w_phys_i 0)) (canonDir (fun x => F (0, x)) (P.physicalChart i) (w_phys_i 0)) hb0 hk0 (by linarith)
        _ τ₁ ((mem_ball_zero_iff.mp he1).trans_le (by linarith)) hhit0.1 ?_
      rw [← hszM]; exact he2.trans hroot0.symm
    have hΦ0_an : ∀ t ∈ ball (0 : ℂ) ρX, AnalyticAt ℂ (Φ_i 0) t := fun t ht => (hΦi_an (0, t) ⟨mem_ball_self hη_s, ht⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hclk_bd := (hClock1 (f := fun t => Φ_i 0 t ^ 2) hρX0 (fun t ht => (((hΦ0_an t ht).fun_mul (hΦ0_an t ht)).congr (Filter.Eventually.of_forall fun x => (sq (Φ_i 0 x)).symm)).differentiableAt.differentiableWithinAt) (hrate_b 0 (mem_ball_self hη_s))).2.2.1 τ₁ (mem_ball_zero_iff.mpr (by linarith))
    have hrate0 : an20Rate (Y_base 0) (an20PhysRay P.physicalChart (fun x => F (0, x)) (fun x v t => γ (0, x, v, t)) (Y_base 0) i (sz_i 0)) = fun t => Φ_i 0 t ^ 2 := by
      funext t; unfold an20Rate an20PhysRay; rw [(hEvEq 0 h0b _).1, (hEvEq 0 h0b _).2, hszM]
    rw [mem_ball_zero_iff]; show ‖an20ChartUnit (Y_base 0) i (sz_i 0) * an20Clock1 _ _‖ < r_u
    rw [heps, hrate0, norm_mul]
    have ha0 : 0 < ‖an20ChartUnit (Y_base 0) i (sz_i 0)‖ := norm_pos_iff.mpr hai_ne0
    have h1 : ‖an20Clock1 (fun t => Φ_i 0 t ^ 2) τ₁‖ < 2 * δ₁ := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 ha0; linarith
  -- Define analytic τ₁_fn ε := fi ε (τ_h ε i j (sz_i ε)) and s1inv_fn ε := cu * a_j' / a_i
  set τ₁_fn : ℂ → ℂ := fun ε => fi ε (τ_h ε i j (sz_i ε))
  set sz_j' : ℂ → P9Pt := fun ε => storedPoint (Y_base ε) i j (sz_i ε)
  set cu_fn : ℂ → ℂ := fun ε => ((cu ε i j (sz_i ε) : ℂˣ) : ℂ)
  set s1inv_fn : ℂ → ℂ := fun ε => cu_fn ε * (an20ChartUnit (Y_base ε) j (sz_j' ε) / an20ChartUnit (Y_base ε) i (sz_i ε))
  have hτ1_an : AnalyticAt ℂ τ₁_fn 0 := c4_slice_curve (hfi_an (0, τ_h 0 i j (sz_i 0)) ⟨mem_ball_self hη_s, hτ0_mem⟩) hτ_an0 rfl
  have haj'_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y_base ε) j (sz_j' ε)) 0 :=
    analyticAt_const.fun_mul (c4_slice_curve (c4_stored_an_moserMul hAn j false (self_subset_thickening hm _ hwj0_D)) (AnalyticAt.pi hsp_an) hsp0_eq)
  have hcu_ev : (fun ε => cu_fn ε) =ᶠ[𝓝 (0 : ℂ)] fun ε => Y_base ε (.multiplier i j false) (sz_i ε) :=
    hwi_ov_ev.mono fun ε ⟨hε, _, hth_ov, _, _, _, _, _⟩ => by
      have hne := (hOv ε hε i j (sz_i ε) hth_ov).2.2.1
      simp only [cu_fn, cu, hne, ↓reduceDIte, Units.val_mk0]
  have hcu_an : AnalyticAt ℂ cu_fn 0 :=
    (c4_slice_curve (c4_stored_an_mul hAn i j false hzOvThk) (AnalyticAt.pi hszi_an) hszi0).congr (hcu_ev.mono fun _ h => h.symm)
  have hs1inv_an : AnalyticAt ℂ s1inv_fn 0 := hcu_an.fun_mul (haj'_an.fun_div hai_an hai_ne0)
  -- Pointwise rehit & geodesic reparam near ε = 0
  have hRehit_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      (∀ r' : Fin 2, Y ε (.cauchy j r') (sz_j' ε) = ((storedOptical (Y ε) i j false (sz_i ε)).mulVec (V (ε, τ_h ε i j (sz_i ε)))) r') ∧
      (∀ r' : Fin 2, V (ε, 0) r' = Y ε (.cauchy i r') (sz_i ε)) ∧
      (Fu_i ε (τ_h ε i j (sz_i ε))).det = 1 ∧
      storedOptical (Y ε) i j false (sz_i ε) = !![(1 : ℂ), 0; 0, cu_fn ε] * Fu_i ε (τ_h ε i j (sz_i ε)) ∧
      (∀ u ∈ ball (0 : ℂ) (T_hit / 12),
        γ (ε, hitBase (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)), u) =
        η_i ε (τ₁_fn ε + s1inv_fn ε * u) ∧
        deriv (fun s => γ (ε, hitBase (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)), s)) u =
        s1inv_fn ε • deriv (η_i ε) (τ₁_fn ε + s1inv_fn ε * u)) := by
    have hτ_ball : ∀ᶠ ε in 𝓝 (0 : ℂ), τ_h ε i j (sz_i ε) ∈ ball (0 : ℂ) r_u :=
      hτ_an0.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hτ0_mem)
    filter_upwards [hwi_ov_ev, isOpen_ball.mem_nhds (mem_ball_self hη_s), hτ_ball]
      with ε ⟨hε5, hwt, hth_ov, hszK, hszM, hO0, hspK, hOε⟩ hεs hτ_in
    have hφ_eq : launchConjugateTransition (Y ε) (φ₀ ε) i j (sz_i ε) = sz_j' ε := ((hPtOv ε hε5).1 i j (sz_i ε) hOε).1
    have hc_eq : an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε) i j (sz_i ε) = Y_base ε (.multiplier i j false) (sz_i ε) :=
      ((hPtOv ε hε5).1 i j (sz_i ε) hOε).2
    have hth_i := hThk ε hε5 i (sz_i ε) (self_subset_thickening hm _ hszK)
    have hth_j := hThk ε hε5 j (sz_j' ε) (self_subset_thickening hm _ hspK)
    have hov := hOv ε hε5 i j (sz_i ε) hth_ov
    obtain ⟨_, s₁, τ₁, hhit1, _⟩ := (hHitAt ε hε5).2 i j (w_phys_i ε) hO0
    have hw_i := hcanonδ (P.physicalChart i) hwt
    have hMj_eq : φ₀ ε i j (w_phys_i ε) = M j (ε, sz_j' ε) := by
      have h1 := hov.2.2.2.2; rw [hszM, hth_j.1] at h1; exact h1.symm
    have hw_j : M j (ε, sz_j' ε) ∈ canonChart δ₁ (P.physicalChart j) := hcanonδ _ (by rw [← hth_j.1]; exact hth_j.2.1)
    have hhit1' := hhit1; rw [show hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart i j (w_phys_i ε) = M j (ε, sz_j' ε) from hMj_eq] at hhit1'
    obtain ⟨hτ₁_lt, hs₁_lo, _, hν_gt⟩ := (est (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit
      (hHitAt ε hε5).1).2.2 δ₁ T_hit hδ₁R le_rfl (P.physicalChart i) (P.physicalChart j) (w_phys_i ε) (M j (ε, sz_j' ε)) s₁ τ₁ hw_i hw_j hhit1'
    have hs₁_ne : s₁ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hmi_ne := (hε_good ε hεs).2.2.2.2.2.1
    have hmj_ne : an20ChartUnit (Y_base ε) j (sz_j' ε) ≠ 0 := mul_ne_zero (c4_sign_ne j) hth_j.2.2.1
    have hs_speed : hitSpeed (fun x => F (ε, x)) (fun x v s => γ (ε, x, v, s)) T_hit P.physicalChart (φ₀ ε) i j (w_phys_i ε) = s₁ := by
      have hex : ∃ s t, canonHitAt (fun x => F (ε, x)) (fun x v u' => γ (ε, x, v, u')) T_hit
          (hitBase (P.physicalChart i) (w_phys_i ε)) (canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε))
          (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)) s t := ⟨s₁, τ₁, hhit1⟩
      obtain ⟨t', ht'⟩ := Classical.epsilon_spec hex
      have hw_j' : φ₀ ε i j (w_phys_i ε) ∈ canonChart δ₁ (P.physicalChart j) := by rw [hMj_eq]; exact hw_j
      exact (unique (g_off ε) (fun x => F (ε, x)) (fun x v u' => γ (ε, x, v, u')) ρ₀ R_hit 5 T_hit δ₁ T_hit
        (hHitAt ε hε5).1 hδ₁R le_rfl (P.physicalChart i) (P.physicalChart j) (w_phys_i ε)
        (φ₀ ε i j (w_phys_i ε)) (φ₀ ε i j (w_phys_i ε)) _ s₁ t' τ₁ hw_i hw_j' hw_j' ht' hhit1).2.1
    have hcu_val : cu_fn ε = (an20ChartUnit (Y_base ε) i (sz_i ε) / an20ChartUnit (Y_base ε) j (sz_j' ε)) * s₁⁻¹ := by
      have h1 : cu_fn ε = Y_base ε (.multiplier i j false) (sz_i ε) := by simp only [cu_fn, cu, hov.2.2.1, ↓reduceDIte, Units.val_mk0]
      rw [h1, ← hc_eq]; unfold an49NormalizedMultiplier an20ChartUnit an20Unit
      show (generationHilbertFrameSign j / generationHilbertFrameSign i) * c₀ ε i j (storedMoser (Y_base ε) i false (sz_i ε)) *
        Y_base ε (.moserMultiplier i false) (sz_i ε) * Y_base ε (.moserMultiplier j true) (launchConjugateTransition (Y ε) (φ₀ ε) i j (sz_i ε)) = _
      rw [hszM, hφ_eq]
      have hc0_eq : c₀ ε i j (w_phys_i ε) = s₁⁻¹ := by unfold c₀ hitContactScale; rw [hs_speed]
      have hμj_inv : Y_base ε (.moserMultiplier j true) (sz_j' ε) = (Y_base ε (.moserMultiplier j false) (sz_j' ε))⁻¹ := (inv_eq_of_mul_eq_one_right hth_j.2.2.2).symm
      have hsign : generationHilbertFrameSign j / generationHilbertFrameSign i = generationHilbertFrameSign i / generationHilbertFrameSign j := by
        rw [div_eq_div_iff (c4_sign_ne i) (c4_sign_ne j), ← sq, ← sq, c4_sign_sq i, c4_sign_sq j]
      rw [hc0_eq, hμj_inv, hsign]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hs1inv_val : s1inv_fn ε = s₁⁻¹ := by
      unfold s1inv_fn; rw [hcu_val]; field_simp [hmi_ne, hmj_ne]
    set ci : ℂ → ℂ := fun t => an20ChartUnit (Y_base ε) i (sz_i ε) * an20Clock1 (fun s => Φ_i ε s ^ 2) t
    have hΦε_an : ∀ t ∈ ball (0 : ℂ) ρX, AnalyticAt ℂ (Φ_i ε) t := fun t ht => (hΦi_an (ε, t) ⟨hεs, ht⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hClock_i := hClock1 (f := fun s => Φ_i ε s ^ 2) hρX0 (fun t ht => (((hΦε_an t ht).fun_mul (hΦε_an t ht)).congr (Filter.Eventually.of_forall fun x => (sq (Φ_i ε x)).symm)).differentiableAt.differentiableWithinAt) (hrate_b ε hεs)
    have hci_τ₁ : ci τ₁ = τ_h ε i j (sz_i ε) := by
      have hroot : an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v s => γ (ε, x, v, s)) (Y_base ε) i (sz_i ε) τ₁ (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 := by
        have hhit1'_eq : γ (ε, hitBase (P.physicalChart i) (w_phys_i ε), canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), τ₁) =
            hitBase (P.physicalChart j) (M j (ε, sz_j' ε)) := hhit1'.2.1
        show γ (ε, hitBase _ (storedMoser (Y_base ε) i false (sz_i ε)), _, τ₁) _ = 0; rw [hszM, hhit1'_eq]; simp [hitBase]
      have hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧ an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) i (sz_i ε) s (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 :=
        ⟨τ₁, mem_ball_zero_iff.mpr (by linarith), hroot⟩
      obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
      have hbi : ‖hitBase (P.physicalChart i) (w_phys_i ε)‖ < R_hit := hw_i.1.trans_le hδ₁R
      have hki := (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir _) hbi hw_i.2.1 hw_i.2.2
      have heps : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) i (sz_i ε) s (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) = τ₁ := by
        refine (hHitAt ε hε5).1.2.2.2.2.2.2.2.2.2.2.2.2 (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
          (hitBase (P.physicalChart i) (w_phys_i ε)) (canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε)) hbi hki (by linarith)
          _ τ₁ ((mem_ball_zero_iff.mp he1).trans_le (by linarith)) hhit1'.1 ?_
        rw [← hszM]; exact he2.trans hroot.symm
      have hreq : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) i (sz_i ε)) = fun s => Φ_i ε s ^ 2 := by
        funext s; unfold an20Rate an20PhysRay; rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2, hszM]
      show an20ChartUnit (Y_base ε) i (sz_i ε) * an20Clock1 (fun s => Φ_i ε s ^ 2) τ₁ = an20ChartUnit (Y_base ε) i (sz_i ε) * an20Clock1 _ _
      rw [heps, hreq]
    have hτ₁_val : τ₁_fn ε = τ₁ := by
      show an20ClockInv1 (fun s => Φ_i ε s ^ 2) ρX (τ_h ε i j (sz_i ε) / an20ChartUnit (Y_base ε) i (sz_i ε)) = τ₁
      rw [← hci_τ₁]; simp only [ci]; rw [mul_div_cancel_left₀ _ hmi_ne]
      exact (hClock_i.2.2.2.2.2 τ₁ (mem_ball_zero_iff.mpr (by linarith))).2
    -- Reparam on ball 0 (T_hit / 12)
    have hRep_u : ∀ u ∈ ball (0 : ℂ) (T_hit / 12),
        γ (ε, hitBase (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)), u) = η_i ε (τ₁_fn ε + s1inv_fn ε * u) ∧
        deriv (fun s => γ (ε, hitBase (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart j) (φ₀ ε i j (w_phys_i ε)), s)) u = s1inv_fn ε • deriv (η_i ε) (τ₁_fn ε + s1inv_fn ε * u) := by
      intro u hu
      have hun : ‖u‖ < T_hit / 12 := mem_ball_zero_iff.mp hu
      have hbi : ‖hitBase (P.physicalChart i) (w_phys_i ε)‖ < R_hit := hw_i.1.trans_le hδ₁R
      have hki := (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir _) hbi hw_i.2.1 hw_i.2.2
      have hbj : ‖hitBase (P.physicalChart j) (M j (ε, sz_j' ε))‖ < R_hit := hw_j.1.trans_le hδ₁R
      have hkj := (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 (P.physicalChart j) _ (hitDir _) hbj hw_j.2.1 hw_j.2.2
      have hs1inv_bd : ‖s₁⁻¹‖ ≤ 6 := by rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hstT : ‖τ₁ + s₁⁻¹ * u‖ < T_hit := by
        calc ‖τ₁ + s₁⁻¹ * u‖ ≤ ‖τ₁‖ + ‖s₁⁻¹‖ * ‖u‖ := by rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ ‖τ₁‖ + 6 * ‖u‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hs1inv_bd (norm_nonneg u))
          _ < T_hit := by linarith
      have hhit1_pos : γ (ε, hitBase (P.physicalChart i) (w_phys_i ε), canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), τ₁) =
          hitBase (P.physicalChart j) (M j (ε, sz_j' ε)) := hhit1'.2.1
      have hhit1_vel : deriv (fun s => γ (ε, hitBase (P.physicalChart i) (w_phys_i ε), canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε), s)) τ₁ =
          s₁ • canonDir (fun x => F (ε, x)) (P.physicalChart j) (M j (ε, sz_j' ε)) := hhit1'.2.2
      have hrep := reparam (g_off ε) (fun x v s => γ (ε, x, v, s)) ρ₀ R_hit 5 T_hit
        (fun y hy => ⟨((hHitAt ε hε5).1.2.2.2.2.1 y hy).1, ((hHitAt ε hε5).1.2.2.2.2.1 y hy).2.2⟩)
        (hHitAt ε hε5).1.2.2.2.2.2.2.1 (hHitAt ε hε5).1.2.2.2.2.2.2.2.2.1
        (hitBase (P.physicalChart i) (w_phys_i ε)) (canonDir (fun x => F (ε, x)) (P.physicalChart i) (w_phys_i ε))
        τ₁ s₁⁻¹ hbi hki hhit1'.1 (by rw [hhit1_pos]; exact hbj)
        (by rw [hhit1_vel, inv_smul_smul₀ hs₁_ne]; exact hkj)
        u (by linarith) hstT
      rw [hhit1_pos, hhit1_vel, inv_smul_smul₀ hs₁_ne] at hrep
      rw [hMj_eq, hτ₁_val, hs1inv_val]; exact hrep
    -- Rehit Cauchy vector identity + det = 1
    have hF_ode := (hPhysAll i (ε, w_phys_i ε) ⟨hε5, hwt⟩).2 (an20ChartUnit (Y_base ε) i (sz_i ε)) hmi_ne r_u hr_u (hε_good ε hεs).2.2.2.2.2.2.1
    have hσ_u : ∀ s ∈ ball (0 : ℂ) r_u, AnalyticAt ℂ (σ_i ε) s := fun s hs => (hσi_an (ε, s) ⟨hεs, hs⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hWprops := c4_wronskian_props hF_ode (convex_ball _ _).isPreconnected hσ_u
    set η_j : ℂ → Point := fun t => γ (ε, hitBase (P.physicalChart j) (M j (ε, sz_j' ε)), canonDir (fun x => F (ε, x)) (P.physicalChart j) (M j (ε, sz_j' ε)), t)
    set Φ_j : ℂ → ℂ := fun t => dens (ε, E4 (ε, η_j t))
    set fj : ℂ → ℂ := an32Time Φ_j ρX (an20ChartUnit (Y_base ε) j (sz_j' ε))
    have hη_rel : η_j =ᶠ[𝓝 (0 : ℂ)] fun t => η_i ε (τ₁ + s₁⁻¹ * t) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by linarith : (0 : ℝ) < T_hit / 12))) fun t ht => by
        have h := (hRep_u t ht).1; rwa [hMj_eq, hτ₁_val, hs1inv_val] at h
    have htc_j := hTimeClock (Φ := Φ_j) hmj_ne hδ₁ (by linarith)
      (fun t ht => ((hPhysAll j (ε, M j (ε, sz_j' ε)) ⟨hε5, by rw [← hth_j.1]; exact hth_j.2.1⟩).1 t (ball_subset_ball hρX_jac ht)).2.2.2.1)
      (fun t ht => ((hPhysAll j (ε, M j (ε, sz_j' ε)) ⟨hε5, by rw [← hth_j.1]; exact hth_j.2.1⟩).1 t (ball_subset_ball hρX_jac ht)).2.2.2.2.1)
    have hΦ_τ₁_ne : dens (ε, E4 (ε, η_i ε τ₁)) ≠ 0 := fun h0 => by have hb := hrate_b ε hεs τ₁ (mem_ball_zero_iff.mpr (by linarith)); change ‖dens (ε, E4 (ε, η_i ε τ₁)) ^ 2 - 1‖ ≤ 1 / 2 at hb; rw [h0] at hb; norm_num at hb
    have hηj0 : η_j 0 = η_i ε τ₁ := by
      have hbj : ‖hitBase (P.physicalChart j) (M j (ε, sz_j' ε))‖ < R_hit := hw_j.1.trans_le hδ₁R
      have hkj := (hHitAt ε hε5).1.2.2.2.2.2.2.2.1 (P.physicalChart j) _ (hitDir _) hbj hw_j.2.1 hw_j.2.2
      exact ((hHitAt ε hε5).1.2.2.2.2.2.2.1.2 _ _ hbj hkj).1.trans hhit1'.2.1.symm
    have hfj_d0 : HasDerivAt fj (an20ChartUnit (Y_base ε) j (sz_j' ε) * dens (ε, E4 (ε, η_i ε τ₁)) ^ 2)⁻¹ 0 := by
      have hd0 := (htc_j.2.2.2.2.2.2.2.2.1 0 htc_j.2.2.1).2.2.2.self_of_nhds; dsimp only at hd0; rw [htc_j.2.2.2.1] at hd0
      change HasDerivAt fj (an20ChartUnit (Y_base ε) j (sz_j' ε) * dens (ε, E4 (ε, η_j 0)) ^ 2)⁻¹ 0 at hd0; rwa [hηj0] at hd0
    have hfici : fi ε ∘ ci =ᶠ[𝓝 τ₁] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith : ‖τ₁‖ < ρX / 3))) fun t ht => by
        show an20ClockInv1 (fun s => Φ_i ε s ^ 2) ρX (an20ChartUnit (Y_base ε) i (sz_i ε) * an20Clock1 (fun s => Φ_i ε s ^ 2) t / an20ChartUnit (Y_base ε) i (sz_i ε)) = t
        rw [mul_div_cancel_left₀ _ hmi_ne]; exact (hClock_i.2.2.2.2.2 t ht).2
    have hreh := (rehit (fun y => E4 (ε, y)) (fun y => dens (ε, y)) (η_i ε) η_j ci (fi ε) fj τ₁ s₁⁻¹
      (an20ChartUnit (Y_base ε) i (sz_i ε)) (an20ChartUnit (Y_base ε) j (sz_j' ε))
      hη_rel htc_j.2.2.2.1 hmj_ne hΦ_τ₁_ne hfici
      ((hClock_i.2.1 τ₁ (mem_ball_zero_iff.mpr (by linarith))).const_mul _) hfj_d0
      (by rw [hci_τ₁]; exact (c4_comp (hσi_an (ε, τ_h ε i j (sz_i ε)) ⟨hεs, hτ_in⟩) (analyticAt_const.prod analyticAt_id) rfl).differentiableAt)).2.2.2
    rw [hci_τ₁, ← hcu_val] at hreh
    have hopt_eq : storedOptical (Y ε) i j false (sz_i ε) = !![(1 : ℂ), 0; 0, cu_fn ε] * Fu_i ε (τ_h ε i j (sz_i ε)) := by
      ext a b; show an17OpticalMatrix (τ_h ε) (Fu ε) (cu ε) i j (sz_i ε) a b = _; unfold an17OpticalMatrix; rw [hFu_eq ε hεs]
    have hσj_eq : (Y_base ε (.density false) ∘ X ε j (sz_j' ε)) = (fun y => dens (ε, y)) ∘ (fun y => E4 (ε, y)) ∘ η_j ∘ fj := by
      funext s; have hreq_j : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) j (sz_j' ε)) = fun t => Φ_j t ^ 2 := by
        funext t; unfold an20Rate an20PhysRay; rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2, hth_j.1]
      show Y_base ε (.density false) (storedEval (Y_base ε) false (an20PhysRay _ _ _ _ _ _ _)) = _
      rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2, hreq_j]; unfold an20PhysRay; rw [hth_j.1]; rfl
    have hσi_eq : (Y_base ε (.density false) ∘ X ε i (sz_i ε)) = σ_i ε := by
      funext s; have hreq_i : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) i (sz_i ε)) = fun t => Φ_i ε t ^ 2 := by
        funext t; unfold an20Rate an20PhysRay; rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2, hszM]
      show Y_base ε (.density false) (storedEval (Y_base ε) false (an20PhysRay _ _ _ _ _ _ _)) = _
      rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2, hreq_i]; unfold an20PhysRay; rw [hszM]; rfl
    refine ⟨fun r' => ?_, fun r' => ?_, c4_fundamental_det hF_ode (convex_ball _ _).isPreconnected hτ_in, hopt_eq, hRep_u⟩
    · show opticalCauchyJet (Y_base ε (.density false) ∘ X ε j (sz_j' ε)) 0 r' = _
      have hσ_comp : ((fun y => dens (ε, y)) ∘ (fun y => E4 (ε, y)) ∘ η_i ε ∘ fi ε) = σ_i ε := rfl
      rw [hσj_eq, hreh, hσ_comp, hopt_eq, ← hWprops.2.1 (τ_h ε i j (sz_i ε)) hτ_in, Matrix.mulVec_mulVec]
    · show V (ε, 0) r' = opticalCauchyJet (Y_base ε (.density false) ∘ X ε i (sz_i ε)) 0 r'
      rw [hσi_eq]; exact congrFun hWprops.1 r'
  -- Step A: Factor storedOptical (Y ε) i j false (sz_i ε) = P0_2j * !![1, jt (a_i * τ₁); 0, jt cu] * P0_2i⁻¹!
  have hOpt_fac : c4_jtMat N (fun ε => storedOptical (Y ε) i j false (sz_i ε)) =
      !![s2j, 0; ds2j, s2ji] * !![1, jetTrunc N (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε) * τ₁_fn ε); 0, jetTrunc N cu_fn] *
        !![s2ii, 0; -ds2i, s2i] :=
    c4_norm_stepA_factor jetCalc
      (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) (fun ε => τ_h ε i j (sz_i ε)) cu_fn
      fi σ_i Fu_i
      (fun q ε => Y ε (.cauchy i q) (sz_i ε)) (fun q ε => Y ε (.cauchy j q) (sz_j ε))
      (fun q ε => Y ε (.cauchy j q) (sz_j' ε)) (fun ε => storedOptical (Y ε) i j false (sz_i ε))
      hη_s hr_u hai_an hτ_an0 hτ0_mem hcu_an
      (fun q => c4_slice_curve (c4_stored_an_cauchy hAn i q (self_subset_thickening hm _ hz_D)) (AnalyticAt.pi hszi_an) hszi0)
      (fun q => c4_slice_curve (c4_stored_an_cauchy hAn j q (self_subset_thickening hm _ hwj0_D)) (AnalyticAt.pi hszj_an) hszj0)
      (fun q => c4_comp_congr compCong N (fun p : ℂ × P9Pt => Y p.1 (.cauchy j q) p.2) sz_j sz_j' (w_j 0) hszj0
        hszj_an hsp_an (c4_stored_an_cauchy hAn j q (self_subset_thickening hm _ hwj0_D)) hszj_eq_sp)
      (fun h0 => by have hb := hrate_b 0 (mem_ball_self hη_s) (fi 0 0) (hfi_mem 0 (mem_ball_self hη_s) 0 (mem_ball_self hr_u)); change ‖σ_i 0 0 ^ 2 - 1‖ ≤ 1 / 2 at hb; rw [h0] at hb; norm_num at hb)
      (fun h0 => by have hb := hrate_b 0 (mem_ball_self hη_s) (fi 0 (τ_h 0 i j (sz_i 0))) (hfi_mem 0 (mem_ball_self hη_s) _ hτ0_mem); change ‖σ_i 0 _ ^ 2 - 1‖ ≤ 1 / 2 at hb; rw [h0] at hb; norm_num at hb)
      (fun ε hεs => ⟨_, (hPhysAll i (ε, w_phys_i ε) ⟨ball_subset_ball hη_s_le hεs, (hε_good ε hεs).2.2.1⟩).2
        (an20ChartUnit (Y_base ε) i (sz_i ε)) (hε_good ε hεs).2.2.2.2.2.1 r_u hr_u (hε_good ε hεs).2.2.2.2.2.2.1⟩)
      hfi_an hσi_an hFu_an hV_an hV_ball hα_norm_an hα_ball
      (hRehit_ev.mono fun ε hR => ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩)
  -- Step B: Scalar overlap identities from hPush + hRep_u + hVelRatio!
  set s_i : ℂ → ℂ → ℂ := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ
  set s_j : ℂ → P9Pt → ℂ → ℂ := fun ε y τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε j y τ
  obtain ⟨hsi_an, hsj_3an, hsj_0_an, hsi_eq_τ1⟩ := c4_norm_stepB_pos jetCalc compInv compCong
    hC hSrc hRawOpt hSel hη_5b hRρ hm hρ_jacT hρX_jac hδ₁R hcanonR hcanonδ hρ₀rPt hrPtR hρray
    htoNormalA hFlat0 hF0 hγ0 hFA hγA (fun ε hε => (hHitAt ε hε).1) hLraw hAch hAtm hAfr hAgeo
    hTr hAn hPush hz hz_ch hT_hit hη_s hOv_z hwj0_D hwj0_ov hFi hFj hτ0_ray hτ_src_an hwj_an
    hwj_pi hc_an hwi_an hwj_p_an hwi0_tube hwj0_tube sz_i τ₁_fn s1inv_fn hsp_an hsp0_eq hφ0_ev_eq
    hηi_an (hfi_mem 0 (mem_ball_self hη_s) _ hτ0_mem) hτ1_an hs1inv_an
    (hRehit_ev.mono fun ε hR => hR.2.2.2.2) hVelRatio
  have hsl_ratio := c4_norm_stepB_vel jetCalc compInv compCong
    hC hSrc hRawOpt hSel hη_5b hRρ hm hρ_jacT hρX_jac hδ₁R hcanonR hcanonδ hρ₀rPt hrPtR hρray
    htoNormalA hFlat0 hF0 hγ0 hFA hγA (fun ε hε => (hHitAt ε hε).1) hLraw hAch hAtm hAfr hAgeo
    hTr hAn hPush hz hz_ch hT_hit hη_s hOv_z hwj0_D hwj0_ov hFi hFj hτ0_ray hτ_src_an hwj_an
    hwj_pi hc_an hwi_an hwj_p_an hwi0_tube hwj0_tube sz_i τ₁_fn s1inv_fn hsp_an hsp0_eq hφ0_ev_eq
    hηi_an (hfi_mem 0 (mem_ball_self hη_s) _ hτ0_mem) hτ1_an hs1inv_an
    (hRehit_ev.mono fun ε hR => hR.2.2.2.2) hVelRatio hsi_an hsj_3an hsj_0_an hsi_eq_τ1
  -- Step C: Deduce BOTH scalar identities in JetAlgebra N and plug into hOpt_fac!
  have haj_eq_sp : jetTrunc N (fun ε => an20ChartUnit (Y ε) j (sz_j ε)) =
      jetTrunc N (fun ε => an20ChartUnit (Y_base ε) j (sz_j' ε)) := by
    have h1 := c4_comp_congr compCong N (fun p : ℂ × P9Pt => generationHilbertFrameSign j * Y_base p.1 (.moserMultiplier j false) p.2)
      sz_j sz_j' (w_j 0) hszj0 hszj_an hsp_an
      (analyticAt_const.fun_mul (c4_stored_an_moserMul hAn j false (self_subset_thickening hm _ hwj0_D))) hszj_eq_sp
    exact h1
  have hScal_cu : C_i * C_ji * jetTrunc N c_src = jetTrunc N cu_fn := by
    have hCj_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y ε) j (sz_j ε) * L.affineSlope ε j (w_j ε)) 0 :=
      (analyticAt_const.fun_mul (c4_slice_curve (c4_stored_an_moserMul hAn j false (self_subset_thickening hm _ hwj0_D)) (AnalyticAt.pi hszj_an) hszj0)).fun_mul
        (c4_slice_curve hFj.2.2.2.2.2.1 hwj_pi rfl)
    have haj0_ne : an20ChartUnit (Y 0) j (sz_j 0) ≠ 0 := by
      rw [hszj0]; exact mul_ne_zero (c4_sign_ne j) (hThk 0 h0b j (w_j 0) (self_subset_thickening hm _ hwj0_D)).2.2.1
    have hCj_inv := (c4_jt_inv_mul jetCalc N hCj_an (mul_ne_zero haj0_ne (by rw [hFj.2.2.2.2.2.2.2.2]; exact c4_sign_ne j))).2
    have hcu_rel : jetTrunc N cu_fn * jetTrunc N (fun ε => an20ChartUnit (Y_base ε) j (sz_j' ε)) =
        jetTrunc N s1inv_fn * jetTrunc N (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) := by
      have hev : (fun ε => s1inv_fn ε * an20ChartUnit (Y_base ε) i (sz_i ε)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => cu_fn ε * an20ChartUnit (Y_base ε) j (sz_j' ε) :=
        (hai_an.continuousAt.eventually_ne hai_ne0).mono fun ε hne => by unfold s1inv_fn; field_simp [hne]
      rw [← c4_jt_mul jetCalc N hcu_an haj'_an, ← c4_jt_congr jetCalc N hev, c4_jt_mul jetCalc N hs1inv_an hai_an]
    have hCi_mul : C_i = jetTrunc N (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) * jetTrunc N (fun ε => L.affineSlope ε i z) :=
      c4_jt_mul jetCalc N hai_an (c4_slice_eps hFi.2.2.2.2.2.1)
    have haj_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y ε) j (sz_j ε)) 0 :=
      analyticAt_const.fun_mul (c4_slice_curve (c4_stored_an_moserMul hAn j false (self_subset_thickening hm _ hwj0_D)) (AnalyticAt.pi hszj_an) hszj0)
    have hsl_j : AnalyticAt ℂ (fun ε => L.affineSlope ε j (w_j ε)) 0 := c4_slice_curve hFj.2.2.2.2.2.1 hwj_pi rfl
    have hsl_i : AnalyticAt ℂ (fun ε => L.affineSlope ε i z) 0 := c4_slice_eps hFi.2.2.2.2.2.1
    have hCj_mul : jetTrunc N (fun ε => an20ChartUnit (Y ε) j (sz_j ε) * L.affineSlope ε j (w_j ε)) =
        jetTrunc N (fun ε => an20ChartUnit (Y_base ε) j (sz_j' ε)) * jetTrunc N (fun ε => L.affineSlope ε j (w_j ε)) := by
      rw [c4_jt_mul jetCalc N haj_an hsl_j, haj_eq_sp]
    have hsl_m : jetTrunc N (fun ε => L.affineSlope ε j (w_j ε) * s1inv_fn ε) =
        jetTrunc N (fun ε => c_src ε * L.affineSlope ε i z) := hsl_ratio
    rw [c4_jt_mul jetCalc N hsl_j hs1inv_an, c4_jt_mul jetCalc N hc_an hsl_i] at hsl_m
    have hEq1 : C_i * jetTrunc N c_src =
        jetTrunc N (fun ε => an20ChartUnit (Y ε) j (sz_j ε) * L.affineSlope ε j (w_j ε)) * jetTrunc N cu_fn := by
      rw [hCi_mul, hCj_mul]
      linear_combination jetTrunc N (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) * hsl_m.symm +
        jetTrunc N (fun ε => L.affineSlope ε j (w_j ε)) * hcu_rel.symm
    linear_combination C_ji * hEq1 + jetTrunc N cu_fn * hCj_inv
  have hScal_α : C_i * (α_τ - α_i + jetTrunc N c_src * α_j) =
      jetTrunc N (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε) * τ₁_fn ε) := by
    have hsi_exp : jetTrunc N (fun ε => s_i ε (R.lift.hitTime ε i j z)) =
        jetTrunc N (fun ε => L.affineSlope ε i z) * (α_τ - α_i) := by
      have hσi0 := ((hSel i z hz_ch).2.2.2.2.2.2.2.2.2 0 (hFi.1 (mem_ball_self hρray))).1
      have hσiτ := ((hSel i z hz_ch).2.2.2.2.2.2.2.2.2 _ (hFi.1 hτ0_ray)).1
      have hσ0_ne := ((hSel i z hz_ch).2.2.2.2.2.2.2.2.2 0 (hFi.1 (mem_ball_self hρray))).2.2.1
      have hστ_ne := ((hSel i z hz_ch).2.2.2.2.2.2.2.2.2 _ (hFi.1 hτ0_ray)).2.2.1
      have hατ_a : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z)) 0 :=
        (c4_slice_curve (((hSel i z hz_ch).2.2.2.2.2.2.2.2.2 _ (hFi.1 hτ0_ray)).2.1 0 1) hτ_src_an rfl).fun_div
          ((c4_slice_eps hσi0).fun_mul (c4_slice_curve hσiτ hτ_src_an rfl)) (mul_ne_zero hσ0_ne hστ_ne)
      have hαi_a : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε i z (L.physicalHitTime ε i z)) 0 :=
        (c4_slice_curve (((hSel i z hz_ch).2.2.2.2.2.2.2.2.2 0 (hFi.1 (mem_ball_self hρray))).2.1 0 1)
          (c4_slice_eps hFi.2.2.2.1) hFi.2.2.2.2.2.2.1).fun_div
          ((c4_slice_eps hσi0).fun_mul (c4_slice_curve hσi0 (c4_slice_eps hFi.2.2.2.1) hFi.2.2.2.2.2.2.1))
          (mul_ne_zero hσ0_ne (by rw [hFi.2.2.2.2.2.2.1]; exact hσ0_ne))
      show jetTrunc N (fun ε => L.affineSlope ε i z * (sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z) -
        sourceReadoutAffineOffset R ε i z (L.physicalHitTime ε i z))) = _
      rw [c4_jt_mul jetCalc N (c4_slice_eps hFi.2.2.2.2.2.1) (hατ_a.fun_sub hαi_a), c4_jt_sub jetCalc N hατ_a hαi_a]
    have hsj_exp : jetTrunc N (fun ε => s_j ε (w_j ε) 0) =
        -(jetTrunc N (fun ε => L.affineSlope ε j (w_j ε)) * α_j) := by
      have hrp_j_3an := AnalyticAt.pi fun b => (hFj.2.2.1 0 (mem_ball_self hρray)).1 b
      have hrp_j0_R : ‖R.lift.rayPoint 0 j (w_j 0) 0‖ < R_hit := by
        rw [(hFj.2.2.1 0 (mem_ball_self hρray)).2.1]; simp only [ft2RayPoint, zero_smul, add_zero]
        have hnn : 0 ≤ (2 * ρ_ray) * ‖ft2RayDir j (w_j 0)‖ := mul_nonneg (by linarith) (norm_nonneg _); linarith [hFj.2.1]
      have hσj_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceRayDensity R.lift v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
        c4_comp (hSrc.2.2.2.1 _ (mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_trans hrp_j0_R hRρ) (hρ₀rPt.trans hrPtR)))).1
          (analyticAt_fst.prod hrp_j_3an) rfl
      have hσj00 : sourceRayDensity R.lift 0 j (w_j 0) 0 = 1 := (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans hrp_j0_R hRρ))).2.2
      have hoff_j_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceReadoutAffineOffset R v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
        ((hFj.2.2.1 0 (mem_ball_self hρray)).2.2 0 1).fun_div
          ((c4_comp hσj_3an (analyticAt_fst.prod ((c4_snd_fst _).prod analyticAt_const)) rfl).fun_mul hσj_3an)
          (by rw [hσj00, mul_one]; exact one_ne_zero)
      have hoff_j0 : jetTrunc N (fun ε => sourceReadoutAffineOffset R ε j (w_j ε) 0) = 0 := by
        have h1 := c4_comp_congr_fg compCong N (fun p : ℂ × P9Pt => sourceReadoutAffineOffset R p.1 j p.2 0) (fun _ => (0 : ℂ))
          w_j (w_j 0) rfl hwj_an (c4_comp hoff_j_3an (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl) analyticAt_const
          (Filter.eventually_of_mem ((hC.2.1 j i).1.mem_nhds hwj0_ov) fun y hy =>
            (hSel j y ((hC.2.1 j i).2 hy)).2.2.2.1.trans (c4_jt_zero jetCalc N).symm)
        exact h1.trans (c4_jt_zero jetCalc N)
      have hαj_0_a : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε j (w_j ε) 0) 0 :=
        c4_comp hoff_j_3an (analyticAt_id.prod (hwj_pi.prod analyticAt_const)) rfl
      have hαj_t_a : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε j (w_j ε) (L.physicalHitTime ε j (w_j ε))) 0 :=
        c4_comp hoff_j_3an (analyticAt_id.prod (hwj_pi.prod (c4_slice_curve hFj.2.2.2.1 hwj_pi rfl))) (Prod.ext rfl (Prod.ext rfl hFj.2.2.2.2.2.2.1))
      show jetTrunc N (fun ε => L.affineSlope ε j (w_j ε) * (sourceReadoutAffineOffset R ε j (w_j ε) 0 -
        sourceReadoutAffineOffset R ε j (w_j ε) (L.physicalHitTime ε j (w_j ε)))) = _
      rw [c4_jt_mul jetCalc N (c4_slice_curve hFj.2.2.2.2.2.1 hwj_pi rfl) (hαj_0_a.fun_sub hαj_t_a),
          c4_jt_sub jetCalc N hαj_0_a hαj_t_a, hoff_j0, zero_sub, mul_neg]
    have hsi_τ1_m := hsi_eq_τ1
    rw [hsi_exp, c4_jt_add jetCalc N hτ1_an (hs1inv_an.fun_mul hsj_0_an), c4_jt_mul jetCalc N hs1inv_an hsj_0_an, hsj_exp] at hsi_τ1_m
    have hsl_j : AnalyticAt ℂ (fun ε => L.affineSlope ε j (w_j ε)) 0 := c4_slice_curve hFj.2.2.2.2.2.1 hwj_pi rfl
    have hsl_i : AnalyticAt ℂ (fun ε => L.affineSlope ε i z) 0 := c4_slice_eps hFi.2.2.2.2.2.1
    have hsl_m : jetTrunc N (fun ε => L.affineSlope ε j (w_j ε) * s1inv_fn ε) =
        jetTrunc N (fun ε => c_src ε * L.affineSlope ε i z) := hsl_ratio
    rw [c4_jt_mul jetCalc N hsl_j hs1inv_an, c4_jt_mul jetCalc N hc_an hsl_i] at hsl_m
    have hCi_mul : C_i = jetTrunc N (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) * jetTrunc N (fun ε => L.affineSlope ε i z) :=
      c4_jt_mul jetCalc N hai_an (c4_slice_eps hFi.2.2.2.2.2.1)
    rw [hCi_mul, c4_jt_mul jetCalc N hai_an hτ1_an]
    linear_combination jetTrunc N (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) * hsi_τ1_m -
      (jetTrunc N (fun ε => an20ChartUnit (Y_base ε) i (sz_i ε)) * α_j) * hsl_m
  rw [hOpt_fac, hScal_cu, hScal_α]


theorem S_5_9_rehit_optical_comparison_v1_v1
    (chartComp : T_5_9_rehit_chart_comparison_v1)
    (ovFactors : T_5_9_rehit_overlap_factors_v1)
    (reparam : T_4_2_flow_reparam)
    (est : T_4_2_hit_estimates)
    (unique : T_4_2_hit_unique)
    (sbr : T_4_2_sky_branch)
    (rehit : T_5_3_density_at_selected_rehit)
    (resPot : T_5_3_density_residual_of_physical_potential)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1)
    (hTimeClock : T_6_2_an32_time_clock)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent) :
    T_5_9_rehit_optical_comparison_v1 := by
  intro P hP N Λ C R η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac r_ode ρE δ_sm R_sm rPt ρ_ray
    g_off toNormal F γ I E4 dens M Y_j Z_j F_0 Y_base L A
    hC hSrc hAnSrc hRawOpt hStrict hSel _hAff
    hη_5b hR_hit h3RT hRρ hδ hRd hr hrE _haff hm hδ₁ _hR₁1 hR₁65 _hη0 _hη1
    hρE _hρ_jac hρ_jacT _hr_ode _hr_ode2 hρ_eq hρX_eq hρX_jac h300
    hδ₁R h18R _h40R h600T h5076T h5084E hcanonR hcanonδ
    _hrPt0 hrPtR hρ₀rPt hρray hρray_lt _hδsm0 hδsm_lt _hRsm1 hRsm_lt hRsm_R1 hRsm_dir
    hChart _hOvSub hgA htoNormalA hFlat0 hRicCong hF0 hγ0 hFA hγA hHitAll
    hE4A hdensA hE4Inv hM0 hMjacA hF0A
    D X τ Fu cu Y O₀ φ₀ c₀ Q₀ normalized η_phys Φ_phys M_jac
    hLraw hLmet hLtn hAamb hAch hAvel hAtm hAfr hAgeo
    hTr hAn hPhysAll hThk hEvEq hOv hPtAll hFields hOvData hPush
  let timeChange := p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R
  let angle := p59RehitAngle P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) L R
  let storedZ := fun ε l z' => storedMoser (Y ε) l true (L.chartToPhysical ε l z')
  let normalizedPoint := fun ε l z' t => storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε l z' t))
  let densityChange := fun ε l z' t => Y ε (.density false) (normalizedPoint ε l z' t) / L.density ε (L.rayPoint ε l z' t)
  let clockUnit := fun ε l z' => p59UnitOrOne (deriv (timeChange ε l z') (L.physicalHitTime ε l z'))
  let rootUnit := fun ε l z' => p59UnitOrOne (densityChange ε l z' (L.physicalHitTime ε l z'))
  refine ⟨timeChange, angle, clockUnit, rootUnit, ?_, ?_⟩
  · -- Part 1: Single-chart rehit comparison
    intro i z hz
    exact chartComp
      hP hSel hη_5b hR_hit h3RT hRρ hδ hRd hr hrE hm hδ₁ hR₁65 hρE hρ_jacT hρX_eq hρX_jac hδ₁R h18R h600T h5076T h5084E
      hcanonδ hρray hρray_lt hδsm_lt hRsm_lt hChart hgA htoNormalA hFlat0 hF0 hγ0 hFA hγA
      (fun ε hε => ⟨(hHitAll ε hε).2.2.1, (hHitAll ε hε).2.2.2⟩) hE4A hdensA hE4Inv hM0
      hLraw hLmet hLtn hAamb hAch hAvel hAtm hAfr hAgeo hAn
      (fun l q hq t ht => let hp := (hPhysAll l q hq).1 t ht; ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩)
      hThk hEvEq (fun ε hε => ⟨(hPtAll ε hε).2.2.2.1, (hPtAll ε hε).2.2.2.2.2.2.2.2.2.1⟩)
      (fun l w hw => let hf := hFields l w hw; ⟨hf.1, hf.2.1, fun t ht => ⟨(hf.2.2.1 t ht).1, (hf.2.2.1 t ht).2.1⟩,
        hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩)
      hPush i hz
  · -- Part 2: Overlap optical matrix comparison
    intro i j z hz a b
    have hz_ch : z ∈ C.chart i := (hC.2.1 i j).2 hz
    let w_j : ℂ → P9Pt := fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
    have hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0 := fun q => c4_slice_eps (hSrc.2.2.2.2 i j z hz q).1
    have hwj0_ov : w_j 0 ∈ C.overlap j i := by
      have h1 := (hC.2.2.2.2.2.1 i j z hz).1
      have hres : (fun q => residue N (C.point i j z q)) = w_j 0 := by
        funext q; rw [(hSrc.2.2.2.2 i j z hz q).2]
        change residue N (jetTrunc N (fun ε => w_j ε q)) = w_j 0 q
        unfold jetTrunc jetTruncPoly
        rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
        have h0 : ∑ k ∈ Finset.range N, (Polynomial.C (ampTaylorCoeff (fun ε => w_j ε q) (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero k), mul_zero]
        rw [h0, zero_add]; simp [ampTaylorCoeff]
      rwa [hres] at h1
    have hLeftMoser : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ l, ∀ y ∈ k5Tube δ Rd, storedMoser (Y_base ε) l true (storedMoser (Y_base ε) l false y) = y :=
      fun ε hε l y hy => c4_presMoser_left (hPtAll ε hε).2.2.2.1 hy
    have hFields_fc : ∀ l, ∀ y ∈ k5Tube δ_sm R_sm,
        ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧ ‖ft2RayBase l y‖ + (2 * ρ_ray) * ‖ft2RayDir l y‖ < R_hit ∧
        (∀ t ∈ ball (0 : ℂ) ρ_ray,
          (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2 b) (0, y, t)) ∧
          R.lift.rayPoint 0 l y t = ft2RayPoint l y t ∧
          ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a' b') (0, y, t)) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 l v.2) (0, y) ∧
        (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 l v.2 q) (0, y)) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 l v.2) (0, y) ∧
        L.physicalHitTime 0 l y = 0 ∧ L.chartToPhysical 0 l y = generationFlatToPhysical y ∧
        L.affineSlope 0 l y = generationHilbertFrameSign l :=
      fun l y hy => let hf := hFields l y hy; ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩
    have hPush_fc : ∀ l, ∀ y ∈ C.chart l, ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧ ‖ft2RayBase l y‖ < r / 4 ∧
        ∀ t ∈ ball (0 : ℂ) ρ_ray, let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l y τ
          ∀ a : Index, jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε l y t) a) =
              jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
                canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), s ε t) a) ∧
            jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε l y τ)) t a) =
              jetTrunc N (fun ε => deriv (s ε) t * deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
                canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), u)) (s ε t) a) :=
      fun l y hy => let hp := hPush l y hy; ⟨hp.1, hp.2.1, fun t ht => (hp.2.2 t ht).2.2.2⟩
    have hFC_i := ovFactors.1
      hSrc hSel hη_5b hRρ hm hδ₁ hρ_jacT hρX_eq hρX_jac hδ₁R hrE hcanonδ hρ₀rPt hrPtR hρray hδsm_lt hRsm_lt hChart
      htoNormalA hFlat0 hFA hγA (fun ε hε => (hHitAll ε hε).2.2.1) hE4A hdensA hM0 hLraw hLtn hAn
      (fun l q hq t ht => let hp := (hPhysAll l q hq).1 t ht; ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩)
      hThk (fun ε hε x => ⟨(hEvEq ε hε x).2.1, (hEvEq ε hε x).2.2.1⟩) hLeftMoser hFields_fc hPush_fc
      i (w := fun _ => z) (fun _ => analyticAt_const) (Filter.mem_of_superset ((hC.2.1 i j).1.mem_nhds hz) (hC.2.1 i j).2)
    have hFC_j := ovFactors.1
      hSrc hSel hη_5b hRρ hm hδ₁ hρ_jacT hρX_eq hρX_jac hδ₁R hrE hcanonδ hρ₀rPt hrPtR hρray hδsm_lt hRsm_lt hChart
      htoNormalA hFlat0 hFA hγA (fun ε hε => (hHitAll ε hε).2.2.1) hE4A hdensA hM0 hLraw hLtn hAn
      (fun l q hq t ht => let hp := (hPhysAll l q hq).1 t ht; ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩)
      hThk (fun ε hε x => ⟨(hEvEq ε hε x).2.1, (hEvEq ε hε x).2.2.1⟩) hLeftMoser hFields_fc hPush_fc
      j (w := w_j) hwj_an (Filter.mem_of_superset ((hC.2.1 j i).1.mem_nhds hwj0_ov) (hC.2.1 j i).2)
    have hMsrc := ovFactors.2.1 hSrc hAnSrc hRawOpt hStrict hSel hRρ hρ₀rPt hrPtR hρray hChart
      (fun x hx => (hFlat0 x hx).2.2) (fun l y hy => let hf := hFields l y hy; ⟨hf.1, hf.2.1, hf.2.2.1⟩)
      (fun i' j' z' hz' => let ho := hOvData i' j' z' hz'; ⟨ho.1, lt_of_lt_of_le ho.2.1 (min_le_left _ _), ho.2.2.2⟩) hz hz_ch
    have hVR := ovFactors.2.2 hC hSrc hAnSrc hRawOpt hStrict hSel hRρ hρ₀rPt hrPtR hρray hRsm_dir hChart
      (fun l y hy => let hf := hFields l y hy; ⟨hf.1, hf.2.1, fun t ht => ⟨(hf.2.2.1 t ht).1, (hf.2.2.1 t ht).2.1⟩⟩)
      (fun i' j' z' hz' => let ho := hOvData i' j' z' hz'; ⟨ho.1, lt_of_lt_of_le ho.2.1 (min_le_left _ _), ho.2.2.2⟩) hz
    have hNorm := c4_norm_optical_and_scalars reparam est unique sbr rehit resPot jetCalc hClockFam hClock1 hTimeClock compInv compCong
      hP hC hSrc hAnSrc hRawOpt hStrict hSel hη_5b hR_hit h3RT hRρ hm hδ₁ hR₁65 hρ_jacT hρ_eq hρX_eq hρX_jac h300
      hδ₁R h18R h600T hcanonR hcanonδ hρ₀rPt hrPtR hρray hδsm_lt hRsm_lt hRsm_R1 hChart
      hgA htoNormalA hFlat0 hRicCong hF0 hγ0 hFA hγA (fun ε hε => ⟨(hHitAll ε hε).2.2.1, (hHitAll ε hε).2.2.2⟩)
      hE4A hdensA hM0 hMjacA hF0A hLraw hLtn hAch hAtm hAfr hAgeo hTr hAn hPhysAll hThk
      (fun ε hε x => ⟨(hEvEq ε hε x).2.1, (hEvEq ε hε x).2.2.1⟩) hOv
      (fun ε hε => ⟨(hPtAll ε hε).2.2.1, fun l y hy => c4_presMoser_left (hPtAll ε hε).2.2.2.1 hy⟩)
      hFields_fc hOvData (fun l y hy => ⟨(hPush_fc l y hy).1, (hPush_fc l y hy).2.2⟩) hz hVR
    -- Combine via c4_frame_sandwich + c4_jtMat_inv_eq + c4_jtMat_mul!
    let frameChange := fun ε l z' =>
      let t := L.physicalHitTime ε l z'
      opticalJetChange (clockUnit ε l z') (rootUnit ε l z') (deriv (densityChange ε l z') t) * L.fundamental ε l t z'
    have hSand := c4_frame_sandwich
      (jetTrunc N (fun ε => sourceRayDensity R.lift ε i z 0)) (jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z 0)⁻¹))
      (jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε i z) 0))
      (jetTrunc N (fun ε => sourceRayDensity R.lift ε j (w_j ε) 0)) (jetTrunc N (fun ε => (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹))
      (jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε j (w_j ε)) 0))
      (jetTrunc N (fun ε => Y ε (.cauchy i 0) (storedZ ε i z))) (jetTrunc N (fun ε => (Y ε (.cauchy i 0) (storedZ ε i z))⁻¹))
      (jetTrunc N (fun ε => Y ε (.cauchy i 1) (storedZ ε i z)))
      (jetTrunc N (fun ε => Y ε (.cauchy j 0) (storedZ ε j (w_j ε)))) (jetTrunc N (fun ε => (Y ε (.cauchy j 0) (storedZ ε j (w_j ε)))⁻¹))
      (jetTrunc N (fun ε => Y ε (.cauchy j 1) (storedZ ε j (w_j ε))))
      (jetTrunc N (fun ε => sourceReadoutAffineOffset R ε i z (L.physicalHitTime ε i z)))
      (jetTrunc N (fun ε => sourceReadoutAffineOffset R ε j (w_j ε) (L.physicalHitTime ε j (w_j ε))))
      (jetTrunc N (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z)))
      (jetTrunc N (fun ε => an20ChartUnit (Y ε) i (storedZ ε i z) * L.affineSlope ε i z))
      (jetTrunc N (fun ε => (an20ChartUnit (Y ε) i (storedZ ε i z) * L.affineSlope ε i z)⁻¹))
      (jetTrunc N (fun ε => an20ChartUnit (Y ε) j (storedZ ε j (w_j ε)) * L.affineSlope ε j (w_j ε)))
      (jetTrunc N (fun ε => (an20ChartUnit (Y ε) j (storedZ ε j (w_j ε)) * L.affineSlope ε j (w_j ε))⁻¹))
      (jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z))
      hFC_i.2.2.1 hFC_j.2.2.1 hFC_i.2.2.2.1 hFC_i.2.2.2.2.1 hFC_j.2.2.2.2.1
    have hFCi_mat := hFC_i.2.2.2.2.2
    change c4_jtMat N (fun ε => frameChange ε i z) = _ at hFCi_mat
    have hFCj_mat := hFC_j.2.2.2.2.2
    change c4_jtMat N (fun ε => frameChange ε j (w_j ε)) = _ at hFCj_mat
    have hInv_i := c4_jtMat_inv_eq jetCalc N hFC_i.1 hFC_i.2.1 (by rw [hFCi_mat]; exact hSand.1)
    have hRHS_an : ∀ r' c', AnalyticAt ℂ (fun ε => (frameChange ε j (w_j ε) * finiteSourceOpticalMatrix R.lift ε i j z) r' c') 0 :=
      fun r' c' => by simp only [Matrix.mul_apply]; exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (hFC_j.1 r' k).fun_mul (hMsrc.1 k c')
    have hFCi_inv_an : ∀ r' c', AnalyticAt ℂ (fun ε => (frameChange ε i z)⁻¹ r' c') 0 :=
      AnalyticMatrixInverse.analyticAt_inverse_component _ hFC_i.1 hFC_i.2.1
    have hMsrc_mat := hMsrc.2
    change c4_jtMat N (fun ε => finiteSourceOpticalMatrix R.lift ε i j z) = _ at hMsrc_mat
    have hMat : c4_jtMat N (fun ε => storedOptical (Y ε) i j false (storedZ ε i z)) =
        c4_jtMat N (fun ε => frameChange ε j (w_j ε) * finiteSourceOpticalMatrix R.lift ε i j z * (frameChange ε i z)⁻¹) := by
      rw [c4_jtMat_mul jetCalc N hRHS_an hFCi_inv_an, c4_jtMat_mul jetCalc N hFC_j.1 hMsrc.1,
          hFCj_mat, hMsrc_mat, hInv_i, hSand.2, ← hNorm]
    have hEntry : jetTrunc N (fun ε => storedOptical (Y ε) i j false (storedZ ε i z) a b) =
        jetTrunc N (fun ε => (frameChange ε j (w_j ε) * finiteSourceOpticalMatrix R.lift ε i j z * (frameChange ε i z)⁻¹) a b) :=
      congrFun (congrFun hMat a) b
    refine hEntry.trans (congrArg (jetTrunc N) (funext fun ε => ?_))
    have h1 : w_j ε = match L.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z := by
      change (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) =
        match L.toRawSourceOpticalLift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
      rw [hLraw]
    have h2 : finiteSourceOpticalMatrix R.lift ε i j z = finiteSourceOpticalMatrix L.toRawSourceOpticalLift ε i j z := by
      rw [hLraw]
    rw [h1, h2]


end ProjectiveTwistorEinsteinGerms.Cards

end
