module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_overlap_factors_v1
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


private theorem c4_jt_div (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) :
    jetTrunc N (fun ε => f ε / g ε) = jetTrunc N f * jetTrunc N (fun ε => (g ε)⁻¹) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.1 N hf hg h0


private theorem c4_jt_eval_zero (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f g : ℂ → ℂ} (h : jetTrunc N f = jetTrunc N g) : f 0 = g 0 := by
  have h0 := (jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N f g).mp h 0 (Nat.zero_le N)
  simpa [ampTaylorCoeff] using h0


private theorem c4_jt_pow2 (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc N (fun ε => f ε ^ 2) = jetTrunc N f ^ 2 := by
  have hsq : (fun ε => f ε ^ 2) = fun ε => f ε * f ε := funext fun ε => sq (f ε)
  rw [hsq, c4_jt_mul jetCalc N hf hf, sq]


private theorem c4_jt_param_deriv (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {F G : ℂ × ℂ → ℂ} {t₀ : ℂ} (hF : AnalyticAt ℂ F (0, t₀)) (hG : AnalyticAt ℂ G (0, t₀))
    (heq : ∀ᶠ t in 𝓝 t₀, jetTrunc N (fun ε => F (ε, t)) = jetTrunc N (fun ε => G (ε, t))) :
    jetTrunc N (fun ε => deriv (fun t => F (ε, t)) t₀) =
      jetTrunc N (fun ε => deriv (fun t => G (ε, t)) t₀) :=
  jetCalc.2.1.2.2.2.1 N hF hG heq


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


private theorem c4_comp_congr_fg_1d (compCong : T_6_jet_multivariate_comp_congruent)
    {ι : Type} [Fintype ι] (N : ℕ)
    (F G : ℂ × (ι → ℂ) × ℂ → ℂ) (Y : ℂ → ι → ℂ) (τ : ℂ → ℂ) (y₀ : ι → ℂ) (t₀ : ℂ)
    (hY0 : Y 0 = y₀) (hτ0 : τ 0 = t₀)
    (hY : ∀ a, AnalyticAt ℂ (fun ε => Y ε a) 0) (hτ : AnalyticAt ℂ τ 0)
    (hF : AnalyticAt ℂ F (0, y₀, t₀)) (hG : AnalyticAt ℂ G (0, y₀, t₀))
    (heq : ∀ᶠ q : (ι → ℂ) × ℂ in 𝓝 (y₀, t₀),
      jetTrunc N (fun ε => F (ε, q.1, q.2)) = jetTrunc N (fun ε => G (ε, q.1, q.2))) :
    jetTrunc N (fun ε => F (ε, Y ε, τ ε)) = jetTrunc N (fun ε => G (ε, Y ε, τ ε)) := by
  subst hY0; subst hτ0
  let pack : (ι ⊕ Unit → ℂ) → (ι → ℂ) × ℂ := fun u => (fun a => u (Sum.inl a), u (Sum.inr ()))
  let F' : ℂ × (ι ⊕ Unit → ℂ) → ℂ := fun p => F (p.1, pack p.2)
  let G' : ℂ × (ι ⊕ Unit → ℂ) → ℂ := fun p => G (p.1, pack p.2)
  let W : ℂ → (ι ⊕ Unit → ℂ) := fun ε u => Sum.elim (Y ε) (fun _ => τ ε) u
  have hpack : ∀ u, AnalyticAt ℂ pack u := fun _ =>
    (AnalyticAt.pi fun a => c4_proj_comp (Sum.inl a) analyticAt_id).prod
      (c4_proj_comp (Sum.inr ()) analyticAt_id)
  have hW0 : pack (W 0) = (Y 0, τ 0) := rfl
  have hF' : AnalyticAt ℂ F' (0, W 0) :=
    c4_comp hF (analyticAt_fst.prod (c4_comp (hpack (W 0)) analyticAt_snd rfl)) (Prod.ext rfl hW0)
  have hG' : AnalyticAt ℂ G' (0, W 0) :=
    c4_comp hG (analyticAt_fst.prod (c4_comp (hpack (W 0)) analyticAt_snd rfl)) (Prod.ext rfl hW0)
  have hW_an : AnalyticAt ℂ W 0 := AnalyticAt.pi fun u => by
    cases u with
    | inl a => exact hY a
    | inr _ => exact hτ
  have heq' : ∀ᶠ u in 𝓝 (W 0), jetTrunc N (fun ε => F' (ε, u)) = jetTrunc N (fun ε => G' (ε, u)) := by
    have hcont : ContinuousAt pack (W 0) := (hpack (W 0)).continuousAt
    have hpre := hcont.eventually (by rw [hW0]; exact heq)
    exact hpre
  exact compCong (ι ⊕ Unit) N F' G' W W hW_an hW_an hF' hG' heq' rfl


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


private theorem c4_k5Jet1_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E × K5Dir → ℂ} {p₀ : E × K5Dir} (hg : AnalyticAt ℂ g p₀) (m : Fin 5) :
    AnalyticAt ℂ (fun p : E × K5Dir => k5Jet1 (fun q => g (p.1, q)) p.2 m) p₀ := by
  have hd0 := c4_partial_snd_analyticAt hg (Pi.single 0 1)
  have hd1 := c4_partial_snd_analyticAt hg (Pi.single 1 1)
  have hq0 : AnalyticAt ℂ (fun p : E × K5Dir => p.2 0) p₀ := c4_proj_comp (0 : Fin 2) analyticAt_snd
  have hq1 : AnalyticAt ℂ (fun p : E × K5Dir => p.2 1) p₀ := c4_proj_comp (1 : Fin 2) analyticAt_snd
  fin_cases m
  · exact hg.fun_sub (hq0.fun_mul hd0)
  · exact hd0
  · exact hq0
  · exact hd1.neg
  · exact hq1


private theorem c4_k5Alpha_k5Jet1_fderiv {g : MPt × K5Dir → ℂ} {q : MPt → K5Dir} {x : MPt}
    (hg : AnalyticAt ℂ g (x, q x)) (hq : AnalyticAt ℂ q x) (v : MPt) :
    k5Alpha (k5Jet1 (fun r => g (x, r)) (q x))
      (fderiv ℂ (fun y => k5Jet1 (fun r => g (y, r)) (q y)) x v) =
      fderiv ℂ (fun y => g (y, q x)) x v := by
  have hJ_an : AnalyticAt ℂ (fun y => k5Jet1 (fun r => g (y, r)) (q y)) x :=
    c4_pi_an fun m => (c4_k5Jet1_analyticAt hg m).comp (f := fun y => (y, q y)) (analyticAt_id.prod hq)
  have hcoord : ∀ m : Fin 5,
      fderiv ℂ (fun y => k5Jet1 (fun r => g (y, r)) (q y)) x v m =
        fderiv ℂ (fun y => k5Jet1 (fun r => g (y, r)) (q y) m) x v := fun m => by
    have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).hasFDerivAt.comp x
      hJ_an.differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (fun L : MPt →L[ℂ] ℂ => L v) h1).symm
  have hd0_an : AnalyticAt ℂ (fun y => fderiv ℂ (fun r => g (y, r)) (q y) (Pi.single 0 1)) x :=
    c4_comp (c4_partial_snd_analyticAt hg (Pi.single 0 1)) (analyticAt_id.prod hq) rfl
  have hq0_an : AnalyticAt ℂ (fun y => q y 0) x := c4_proj_comp (0 : Fin 2) hq
  have hq1_an : AnalyticAt ℂ (fun y => q y 1) x := c4_proj_comp (1 : Fin 2) hq
  have hgq_an : AnalyticAt ℂ (fun y => g (y, q y)) x := c4_comp hg (analyticAt_id.prod hq) rfl
  have hdgq : fderiv ℂ (fun y => g (y, q y)) x v =
      fderiv ℂ (fun y => g (y, q x)) x v +
        fderiv ℂ (fun r => g (x, r)) (q x) (Pi.single 0 1) * fderiv ℂ (fun y => q y 0) x v +
        fderiv ℂ (fun r => g (x, r)) (q x) (Pi.single 1 1) * fderiv ℂ (fun y => q y 1) x v := by
    have hcomp := (hg.differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk hq.differentiableAt.hasFDerivAt)).fderiv
    have h1 : fderiv ℂ (fun y => g (y, q y)) x v = fderiv ℂ g (x, q x) (v, fderiv ℂ q x v) :=
      congrArg (fun L : MPt →L[ℂ] ℂ => L v) hcomp
    have hsplit : ((v, fderiv ℂ q x v) : MPt × K5Dir) =
        (v, (0 : K5Dir)) + ((0 : MPt), fderiv ℂ q x v 0 • Pi.single 0 1 + fderiv ℂ q x v 1 • Pi.single 1 1) := by
      apply Prod.ext
      · simp
      · funext s; fin_cases s <;> simp
    have hL1 : fderiv ℂ g (x, q x) (v, (0 : K5Dir)) = fderiv ℂ (fun y => g (y, q x)) x v := by
      have h := (hg.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℂ) x (q x))).fderiv
      exact (congrArg (fun L : MPt →L[ℂ] ℂ => L v) h).symm
    have hL2 : ∀ w : K5Dir, fderiv ℂ g (x, q x) ((0 : MPt), w) = fderiv ℂ (fun r => g (x, r)) (q x) w := fun w => by
      have h := (hg.differentiableAt.hasFDerivAt.comp (q x) (hasFDerivAt_prodMk_right (𝕜 := ℂ) x (q x))).fderiv
      exact (congrArg (fun L : K5Dir →L[ℂ] ℂ => L w) h).symm
    have hq0d : fderiv ℂ q x v 0 = fderiv ℂ (fun y => q y 0) x v := by
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt.comp x
        hq.differentiableAt.hasFDerivAt).fderiv
      exact (congrArg (fun L : MPt →L[ℂ] ℂ => L v) h).symm
    have hq1d : fderiv ℂ q x v 1 = fderiv ℂ (fun y => q y 1) x v := by
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt.comp x
        hq.differentiableAt.hasFDerivAt).fderiv
      exact (congrArg (fun L : MPt →L[ℂ] ℂ => L v) h).symm
    rw [h1, hsplit, map_add, hL1, hL2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hq0d, hq1d]
    ring
  have hc0 : fderiv ℂ (fun y => k5Jet1 (fun r => g (y, r)) (q y) 0) x v =
      fderiv ℂ (fun y => g (y, q y)) x v -
        (q x 0 * fderiv ℂ (fun y => fderiv ℂ (fun r => g (y, r)) (q y) (Pi.single 0 1)) x v +
          fderiv ℂ (fun y => q y 0) x v * fderiv ℂ (fun r => g (x, r)) (q x) (Pi.single 0 1)) := by
    have h := (hgq_an.differentiableAt.hasFDerivAt.fun_sub
      (hq0_an.differentiableAt.hasFDerivAt.fun_mul hd0_an.differentiableAt.hasFDerivAt)).fderiv
    have h' := congrArg (fun L : MPt →L[ℂ] ℂ => L v) h
    simpa [k5Jet1, smul_eq_mul, mul_comm] using h'
  unfold k5Alpha
  rw [hcoord 0, hcoord 1, hcoord 4, hc0, hdgq]
  simp only [k5Jet1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring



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


private theorem c4_J_mul_P {R : Type*} [CommRing R]
    (s1 s1i ds1 s2 s2i ds2 α ω pi dω C Ci : R)
    (hs1 : s1 * s1i = 1) (hs2 : s2 * s2i = 1) (hC : C * Ci = 1)
    (hω : ω * s1 = s2)
    (hds2 : pi * dω * s1 + pi * ω * ds1 = ds2)
    (hpi : pi * (C * (ω * ω)) = 1) :
    !![ω, 0; pi * dω, pi * ω] * !![s1, s1 * α; ds1, ds1 * α + s1i] =
      !![s2, 0; ds2, s2i] * !![1, α; 0, Ci] := by
  have h11 : pi * ω * s1i = s2i * Ci := by
    have hmul : (pi * ω * s1i) * (C * s2) = 1 := by
      have h1 : (pi * ω * s1i) * (C * (ω * s1)) = pi * (C * (ω * ω)) * (s1 * s1i) := by ring
      rw [← hω, h1, hpi, hs1, mul_one]
    linear_combination (s2i * Ci) * hmul - (pi * ω * s1i) * (s2 * s2i * hC) - (pi * ω * s1i) * hs2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hω
  · linear_combination α * hω
  · linear_combination hds2
  · linear_combination α * hds2 + h11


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


private theorem c4_frameChange_source_det
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout} {L : FiniteSourceMetricLift}
    (hSel : IsSourceSelectedTractor Λ C R) (l : K5Chart) {w : ℂ → P9Pt}
    (hw_an : ∀ q, AnalyticAt ℂ (fun ε => w ε q) 0)
    (ht_an : AnalyticAt ℂ (fun ε => L.physicalHitTime ε l (w ε)) 0)
    (ht0 : L.physicalHitTime 0 l (w 0) = 0)
    (hFsrc_3an : ∀ a b : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a b) (0, w 0, 0))
    (hdom_nb : ∀ᶠ q : P9Pt × ℂ in 𝓝 (w 0, 0), q.1 ∈ C.chart l ∧ q.2 ∈ R.rayDomain l q.1) :
    jetTrunc N (fun ε => (R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε)).det) = 1 := by
  have hG_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => (R.lift.fundamental v.1 l v.2.2 v.2.1).det) (0, w 0, 0) := by
    have e : (fun v : ℂ × P9Pt × ℂ => (R.lift.fundamental v.1 l v.2.2 v.2.1).det) =
        fun v => R.lift.fundamental v.1 l v.2.2 v.2.1 0 0 * R.lift.fundamental v.1 l v.2.2 v.2.1 1 1 -
          R.lift.fundamental v.1 l v.2.2 v.2.1 0 1 * R.lift.fundamental v.1 l v.2.2 v.2.1 1 0 :=
      funext fun v => Matrix.det_fin_two _
    rw [e]; exact ((hFsrc_3an 0 0).fun_mul (hFsrc_3an 1 1)).fun_sub ((hFsrc_3an 0 1).fun_mul (hFsrc_3an 1 0))
  have h1 := c4_comp_congr_fg_1d compCong N (fun v => (R.lift.fundamental v.1 l v.2.2 v.2.1).det) (fun _ => (1 : ℂ))
    w (fun ε => L.physicalHitTime ε l (w ε)) (w 0) 0 rfl ht0 hw_an ht_an hG_an (analyticAt_const (v := (1 : ℂ)))
    (hdom_nb.mono fun q ⟨hq1, hq2⟩ => ((hSel l q.1 hq1).2.2.2.2.2.2.2.2.2 q.2 hq2).2.2.2.1.trans (c4_jt_one jetCalc N).symm)
  exact h1.trans (c4_jt_one jetCalc N)

private theorem c4_frameChange_source_col
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout} {L : FiniteSourceMetricLift}
    (hSel : IsSourceSelectedTractor Λ C R) (l : K5Chart) {w : ℂ → P9Pt}
    (hw_an : ∀ q, AnalyticAt ℂ (fun ε => w ε q) 0)
    (ht_an : AnalyticAt ℂ (fun ε => L.physicalHitTime ε l (w ε)) 0)
    (ht0 : L.physicalHitTime 0 l (w 0) = 0)
    (hFsrc_3an : ∀ a b : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a b) (0, w 0, 0))
    (hσ1_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceRayDensity R.lift v.1 l v.2.1 v.2.2) (0, w 0, 0))
    (hσ1_y0_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => sourceRayDensity R.lift v.1 l v.2 0) (0, w 0))
    (hσ1_d_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => deriv (sourceRayDensity R.lift v.1 l v.2.1) v.2.2) (0, w 0, 0))
    (hdom_nb : ∀ᶠ q : P9Pt × ℂ in 𝓝 (w 0, 0), q.1 ∈ C.chart l ∧ q.2 ∈ R.rayDomain l q.1)
    (r' : Fin 2) :
    jetTrunc N (fun ε => ((R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε)).mulVec
      (finiteSourceState R.lift ε l (w ε))) r') =
    jetTrunc N (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε l (w ε)) (L.physicalHitTime ε l (w ε)) r') := by
  have hL_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ((R.lift.fundamental v.1 l v.2.2 v.2.1).mulVec
      (finiteSourceState R.lift v.1 l v.2.1)) r') (0, w 0, 0) := by
    have e : (fun v : ℂ × P9Pt × ℂ => ((R.lift.fundamental v.1 l v.2.2 v.2.1).mulVec (finiteSourceState R.lift v.1 l v.2.1)) r') =
        fun v => R.lift.fundamental v.1 l v.2.2 v.2.1 r' 0 * sourceRayDensity R.lift v.1 l v.2.1 0 +
          R.lift.fundamental v.1 l v.2.2 v.2.1 r' 1 * deriv (sourceRayDensity R.lift v.1 l v.2.1) 0 :=
      funext fun v => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet]; rfl
    rw [e]
    exact ((hFsrc_3an r' 0).fun_mul (c4_comp hσ1_y0_an (analyticAt_fst.prod (c4_snd_fst _)) rfl)).fun_add
      ((hFsrc_3an r' 1).fun_mul (c4_comp hσ1_d_3an (analyticAt_fst.prod ((c4_snd_fst _).prod analyticAt_const)) rfl))
  have hR_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => opticalCauchyJet (sourceRayDensity R.lift v.1 l v.2.1) v.2.2 r') (0, w 0, 0) := by
    fin_cases r'
    · exact hσ1_3an
    · exact hσ1_d_3an
  exact c4_comp_congr_fg_1d compCong N
    (fun v => ((R.lift.fundamental v.1 l v.2.2 v.2.1).mulVec (finiteSourceState R.lift v.1 l v.2.1)) r')
    (fun v => opticalCauchyJet (sourceRayDensity R.lift v.1 l v.2.1) v.2.2 r')
    w (fun ε => L.physicalHitTime ε l (w ε)) (w 0) 0 rfl ht0
    hw_an ht_an hL_an hR_an (hdom_nb.mono fun q ⟨hq1, hq2⟩ => ((hSel l q.1 hq1).2.2.2.2.2.2.2.2.2 q.2 hq2).2.2.2.2.1 r')

private theorem c4_frameChange_source_part
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ R_hit δ_sm R_sm rPt ρ_ray r : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt} {L : FiniteSourceMetricLift}
    (hSrc : IsSourceStageReadout C R) (hSel : IsSourceSelectedTractor Λ C R)
    (hRρ : R_hit < ρ₀) (hρ₀rPt : ρ₀ ≤ rPt) (hrPtR : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray)
    (hChart : ∀ l, C.chart l ⊆ k5Tube δ_sm R_sm)
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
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
    (l : K5Chart) {w : ℂ → P9Pt} (hw_an : ∀ q, AnalyticAt ℂ (fun ε => w ε q) 0)
    (hw_nhds : C.chart l ∈ 𝓝 (w 0))
    (hPl_21 : ‖ft2RayBase l (w 0)‖ < r / 4) :
    ‖R.lift.rayPoint 0 l (w 0) 0‖ < R_hit ∧
    ‖R.lift.rayPoint 0 l (w 0) 0‖ < r / 4 ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2) (0, w 0, 0) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceRayDensity R.lift v.1 l v.2.1 v.2.2) (0, w 0, 0) ∧
    sourceRayDensity R.lift 0 l (w 0) 0 = 1 ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceReadoutAffineOffset R v.1 l v.2.1 v.2.2) (0, w 0, 0) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => deriv (sourceReadoutAffineOffset R v.1 l v.2.1) v.2.2) (0, w 0, 0) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 l v.2.1 v.2.2) (0, w 0, 0) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 l v.2.1) v.2.2) (0, w 0, 0) ∧
    (∀ a b, AnalyticAt ℂ (fun ε => R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε) a b) 0) ∧
    AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε l (w ε) 0) 0 ∧
    AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε l (w ε) (L.physicalHitTime ε l (w ε))) 0 ∧
    AnalyticAt ℂ (fun ε => deriv (sourceRayDensity R.lift ε l (w ε)) 0) 0 ∧
    AnalyticAt ℂ (fun ε => deriv (sourceRayDensity R.lift ε l (w ε)) (L.physicalHitTime ε l (w ε))) 0 ∧
    AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε l (w ε) (L.physicalHitTime ε l (w ε))) 0 ∧
    jetTrunc N (fun ε => (R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε)).det) = 1 ∧
    (∀ r' : Fin 2,
      jetTrunc N (fun ε => ((R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε)).mulVec
        (finiteSourceState R.lift ε l (w ε))) r') =
      jetTrunc N (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε l (w ε)) (L.physicalHitTime ε l (w ε)) r')) ∧
    jetTrunc N (fun ε => deriv (sourceReadoutAffineOffset R ε l (w ε)) (L.physicalHitTime ε l (w ε))) =
      jetTrunc N (fun ε => (sourceRayDensity R.lift ε l (w ε) (L.physicalHitTime ε l (w ε)))⁻¹ ^ 2) := by
  have hw0_ch : w 0 ∈ C.chart l := mem_of_mem_nhds hw_nhds
  have hw0_sm : w 0 ∈ k5Tube δ_sm R_sm := hChart l hw0_ch
  have hFl := hFields l (w 0) hw0_sm
  have hw_pi : AnalyticAt ℂ w 0 := AnalyticAt.pi hw_an
  have ht_an : AnalyticAt ℂ (fun ε => L.physicalHitTime ε l (w ε)) 0 := c4_slice_curve hFl.2.2.2.1 hw_pi rfl
  have ht0 : L.physicalHitTime 0 l (w 0) = 0 := hFl.2.2.2.2.2.2.1
  -- Joint (ε, y, t) analyticity of rayPoint, σ₁, fundamental, affineOffset, and s_fn at (0, w 0, 0)
  have hrp0_eq : R.lift.rayPoint 0 l (w 0) 0 = ft2RayBase l (w 0) := by
    rw [(hFl.2.2.1 0 (mem_ball_self hρray)).2.1]; simp [ft2RayPoint]
  have hrp0_R : ‖R.lift.rayPoint 0 l (w 0) 0‖ < R_hit := by
    rw [hrp0_eq]; have hnn : 0 ≤ (2 * ρ_ray) * ‖ft2RayDir l (w 0)‖ := mul_nonneg (by linarith) (norm_nonneg _); linarith [hFl.2.1]
  have hrp0_r4 : ‖R.lift.rayPoint 0 l (w 0) 0‖ < r / 4 := by rw [hrp0_eq]; exact hPl_21
  have hrp_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2) (0, w 0, 0) :=
    AnalyticAt.pi fun b => (hFl.2.2.1 0 (mem_ball_self hρray)).1 b
  have hden_x0 : AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.density p.1 p.2) (0, R.lift.rayPoint 0 l (w 0) 0) :=
    (hSrc.2.2.2.1 _ (mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_trans hrp0_R hRρ) (hρ₀rPt.trans hrPtR)))).1
  have hσ1_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceRayDensity R.lift v.1 l v.2.1 v.2.2) (0, w 0, 0) :=
    c4_comp hden_x0 (analyticAt_fst.prod hrp_3an) rfl
  have hσ1_00 : sourceRayDensity R.lift 0 l (w 0) 0 = 1 :=
    (hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans hrp0_R hRρ))).2.2
  have hFsrc_3an : ∀ a b : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a b) (0, w 0, 0) :=
    (hFl.2.2.1 0 (mem_ball_self hρray)).2.2
  have hσ1_y0_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => sourceRayDensity R.lift v.1 l v.2 0) (0, w 0) :=
    c4_comp hσ1_3an (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
  have hoff_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceReadoutAffineOffset R v.1 l v.2.1 v.2.2) (0, w 0, 0) :=
    (hFsrc_3an 0 1).fun_div ((c4_comp hσ1_y0_an (analyticAt_fst.prod (c4_snd_fst _)) rfl).fun_mul hσ1_3an)
      (by rw [hσ1_00, mul_one]; exact one_ne_zero)
  have hσ1_d_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => deriv (sourceRayDensity R.lift v.1 l v.2.1) v.2.2) (0, w 0, 0) := by
    let G : (ℂ × P9Pt) × ℂ → ℂ := fun p => sourceRayDensity R.lift p.1.1 l p.1.2 p.2
    have hG : AnalyticAt ℂ G ((0, w 0), 0) :=
      c4_comp hσ1_3an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    exact c4_comp (jetCalc.2.1.2.1 hG) ((analyticAt_fst.prod (c4_snd_fst _)).prod (c4_snd_snd _)) rfl
  have hoff_d_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => deriv (sourceReadoutAffineOffset R v.1 l v.2.1) v.2.2) (0, w 0, 0) := by
    let G : (ℂ × P9Pt) × ℂ → ℂ := fun p => sourceReadoutAffineOffset R p.1.1 l p.1.2 p.2
    have hG : AnalyticAt ℂ G ((0, w 0), 0) :=
      c4_comp hoff_3an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    exact c4_comp (jetCalc.2.1.2.1 hG) ((analyticAt_fst.prod (c4_snd_fst _)).prod (c4_snd_snd _)) rfl
  have hs_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
      p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 l v.2.1 v.2.2) (0, w 0, 0) := by
    have h1 : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => L.affineSlope v.1 l v.2.1) (0, w 0, 0) :=
      c4_comp hFl.2.2.2.2.2.1 (analyticAt_fst.prod (c4_snd_fst (0, w 0, (0 : ℂ)))) rfl
    have h2 : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceReadoutAffineOffset R v.1 l v.2.1 (L.physicalHitTime v.1 l v.2.1)) (0, w 0, 0) :=
      c4_comp hoff_3an (analyticAt_fst.prod ((c4_snd_fst (0, w 0, (0 : ℂ))).prod
        (c4_comp hFl.2.2.2.1 (analyticAt_fst.prod (c4_snd_fst (0, w 0, (0 : ℂ)))) rfl)))
        (Prod.ext rfl (Prod.ext rfl ht0))
    exact h1.fun_mul (hoff_3an.fun_sub h2)
  have hs_d_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
      deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 l v.2.1) v.2.2) (0, w 0, 0) := by
    let G : (ℂ × P9Pt) × ℂ → ℂ := fun p => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime p.1.1 l p.1.2 p.2
    have hG : AnalyticAt ℂ G ((0, w 0), 0) :=
      c4_comp hs_3an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    exact c4_comp (jetCalc.2.1.2.1 hG) ((analyticAt_fst.prod (c4_snd_fst _)).prod (c4_snd_snd _)) rfl
  -- Lift hSel equations from (y, t) near (w 0, 0) to (w ε, t_* ε)
  have hF_an : ∀ a b, AnalyticAt ℂ (fun ε => R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε) a b) 0 := fun a b =>
    c4_comp (hFsrc_3an a b) (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0))
  have hσ1_0_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε l (w ε) 0) 0 :=
    c4_slice_curve hσ1_y0_an hw_pi rfl
  have hσ1_t_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε l (w ε) (L.physicalHitTime ε l (w ε))) 0 :=
    c4_comp hσ1_3an (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0))
  have hdσ1_0_an : AnalyticAt ℂ (fun ε => deriv (sourceRayDensity R.lift ε l (w ε)) 0) 0 :=
    c4_comp hσ1_d_3an (analyticAt_id.prod (hw_pi.prod analyticAt_const)) rfl
  have hdσ1_t_an : AnalyticAt ℂ (fun ε => deriv (sourceRayDensity R.lift ε l (w ε)) (L.physicalHitTime ε l (w ε))) 0 :=
    c4_comp hσ1_d_3an (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0))
  have hα_an : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε l (w ε) (L.physicalHitTime ε l (w ε))) 0 :=
    c4_comp hoff_3an (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0))
  have hdom_nb : ∀ᶠ q : P9Pt × ℂ in 𝓝 (w 0, 0), q.1 ∈ C.chart l ∧ q.2 ∈ R.rayDomain l q.1 := by
    have h1 : ∀ᶠ q : P9Pt × ℂ in 𝓝 (w 0, 0), q.1 ∈ C.chart l ∧ q.2 ∈ ball (0 : ℂ) ρ_ray :=
      ((continuousAt_fst (p := (w 0, (0 : ℂ)))).eventually hw_nhds).and
        ((continuousAt_snd (p := (w 0, (0 : ℂ)))).eventually (isOpen_ball.mem_nhds (mem_ball_self hρray)))
    exact h1.mono fun q ⟨hq1, hq2⟩ => ⟨hq1, (hFields l q.1 (hChart l hq1)).1 hq2⟩
  have hF_det : jetTrunc N (fun ε => (R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε)).det) = 1 :=
    c4_frameChange_source_det jetCalc compCong hSel l hw_an ht_an ht0 hFsrc_3an hdom_nb
  have hF_col : ∀ r' : Fin 2,
      jetTrunc N (fun ε => ((R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε)).mulVec
        (finiteSourceState R.lift ε l (w ε))) r') =
      jetTrunc N (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε l (w ε)) (L.physicalHitTime ε l (w ε)) r') :=
    c4_frameChange_source_col compCong hSel l hw_an ht_an ht0 hFsrc_3an hσ1_3an hσ1_y0_an hσ1_d_3an hdom_nb
  have hdoff_t : jetTrunc N (fun ε => deriv (sourceReadoutAffineOffset R ε l (w ε)) (L.physicalHitTime ε l (w ε))) =
      jetTrunc N (fun ε => (sourceRayDensity R.lift ε l (w ε) (L.physicalHitTime ε l (w ε)))⁻¹ ^ 2) :=
    c4_comp_congr_fg_1d compCong N
      (fun v => deriv (sourceReadoutAffineOffset R v.1 l v.2.1) v.2.2)
      (fun v => (sourceRayDensity R.lift v.1 l v.2.1 v.2.2)⁻¹ ^ 2)
      w (fun ε => L.physicalHitTime ε l (w ε)) (w 0) 0 rfl ht0
      hw_an ht_an hoff_d_3an ((hσ1_3an.inv (by rw [hσ1_00]; exact one_ne_zero)).pow 2)
      (hdom_nb.mono fun q ⟨hq1, hq2⟩ => ((hSel l q.1 hq1).2.2.2.2.2.2.2.2.2 q.2 hq2).2.2.2.2.2.1)
  exact ⟨hrp0_R, hrp0_r4, hrp_3an, hσ1_3an, hσ1_00, hoff_3an, hoff_d_3an, hs_3an, hs_d_3an,
    hF_an, hσ1_0_an, hσ1_t_an, hdσ1_0_an, hdσ1_t_an, hα_an, hF_det, hF_col, hdoff_t⟩


private theorem c4_frameChange_assemble
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {σ0 dσ0 σt dσt s2fn ds2fn αfn a_fn sl_fn Φ0 dΦ0 ds_t doff_t ρn_t dρn_t dc_t ddc_t : ℂ → ℂ}
    {clk_u rt_u : ℂ → ℂˣ} {Fmat : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hσ0_an : AnalyticAt ℂ σ0 0) (hdσ0_an : AnalyticAt ℂ dσ0 0)
    (hσt_an : AnalyticAt ℂ σt 0) (hdσt_an : AnalyticAt ℂ dσt 0)
    (hα_an : AnalyticAt ℂ αfn 0) (ha_an : AnalyticAt ℂ a_fn 0) (hsl_an : AnalyticAt ℂ sl_fn 0)
    (hΦ0_an : AnalyticAt ℂ Φ0 0) (hdΦ0_an : AnalyticAt ℂ dΦ0 0)
    (hds_t_an : AnalyticAt ℂ ds_t 0) (hdoff_t_an : AnalyticAt ℂ doff_t 0)
    (hρn_t_an : AnalyticAt ℂ ρn_t 0) (hdc_t_an : AnalyticAt ℂ dc_t 0) (hddc_t_an : AnalyticAt ℂ ddc_t 0)
    (hF_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun ε => Fmat ε a b) 0)
    (hσ0_ne : σ0 0 ≠ 0) (hσt_ne : σt 0 ≠ 0)
    (ha_ne : a_fn 0 ≠ 0) (hsl_ne : sl_fn 0 ≠ 0) (hΦ0_ne : Φ0 0 ≠ 0)
    (hp_an : AnalyticAt ℂ (fun ε => ((clk_u ε : ℂˣ) : ℂ)) 0)
    (hs2_ev : s2fn =ᶠ[𝓝 (0 : ℂ)] Φ0)
    (hds2_ev : ds2fn =ᶠ[𝓝 (0 : ℂ)] fun ε => dΦ0 ε * (a_fn ε * Φ0 ε ^ 2)⁻¹)
    (hclk_ev : (fun ε => ((clk_u ε : ℂˣ) : ℂ)) =ᶠ[𝓝 (0 : ℂ)] fun ε => a_fn ε * Φ0 ε ^ 2 * ds_t ε)
    (hds_t_ev : ds_t =ᶠ[𝓝 (0 : ℂ)] fun ε => sl_fn ε * doff_t ε)
    (hdoff_t : jetTrunc N doff_t = jetTrunc N (fun ε => (σt ε)⁻¹ ^ 2))
    (hroot_ev : (fun ε => ((rt_u ε : ℂˣ) : ℂ)) =ᶠ[𝓝 (0 : ℂ)] dc_t)
    (hroot_div : (fun ε => ((rt_u ε : ℂˣ) : ℂ)) =ᶠ[𝓝 (0 : ℂ)] fun ε => ρn_t ε / σt ε)
    (hρn_t_eq : jetTrunc N ρn_t = jetTrunc N s2fn)
    (hdρn_t_eq : jetTrunc N dρn_t = jetTrunc N (fun ε => ds_t ε * dΦ0 ε))
    (hprod_d_ev : dρn_t =ᶠ[𝓝 (0 : ℂ)] fun ε => ddc_t ε * σt ε + dc_t ε * dσt ε)
    (hF_det : jetTrunc N (fun ε => (Fmat ε).det) = 1)
    (hF_col0 : jetTrunc N (fun ε => Fmat ε 0 0 * σ0 ε + Fmat ε 0 1 * dσ0 ε) = jetTrunc N σt)
    (hF_col1 : jetTrunc N (fun ε => Fmat ε 1 0 * σ0 ε + Fmat ε 1 1 * dσ0 ε) = jetTrunc N dσt)
    (h01_ev : (fun ε => Fmat ε 0 1) =ᶠ[𝓝 (0 : ℂ)] fun ε => (σ0 ε * σt ε) * αfn ε) :
    jetTrunc N σ0 * jetTrunc N (fun ε => (σ0 ε)⁻¹) = 1 ∧
    jetTrunc N s2fn * jetTrunc N (fun ε => (s2fn ε)⁻¹) = 1 ∧
    jetTrunc N (fun ε => a_fn ε * sl_fn ε) * jetTrunc N (fun ε => (a_fn ε * sl_fn ε)⁻¹) = 1 ∧
    c4_jtMat N (fun ε => opticalJetChange (clk_u ε) (rt_u ε) (ddc_t ε) * Fmat ε) =
      !![jetTrunc N s2fn, 0; jetTrunc N ds2fn, jetTrunc N (fun ε => (s2fn ε)⁻¹)] *
      !![1, jetTrunc N αfn; 0, jetTrunc N (fun ε => (a_fn ε * sl_fn ε)⁻¹)] *
      !![jetTrunc N (fun ε => (σ0 ε)⁻¹), 0; -jetTrunc N dσ0, jetTrunc N σ0] := by
  set s1 : JetAlgebra N := jetTrunc N σ0
  set s1i : JetAlgebra N := jetTrunc N (fun ε => (σ0 ε)⁻¹)
  set ds1 : JetAlgebra N := jetTrunc N dσ0
  set s2 : JetAlgebra N := jetTrunc N s2fn
  set s2i : JetAlgebra N := jetTrunc N (fun ε => (s2fn ε)⁻¹)
  set ds2 : JetAlgebra N := jetTrunc N ds2fn
  set α_star : JetAlgebra N := jetTrunc N αfn
  set C_l : JetAlgebra N := jetTrunc N (fun ε => a_fn ε * sl_fn ε)
  set C_li : JetAlgebra N := jetTrunc N (fun ε => (a_fn ε * sl_fn ε)⁻¹)
  set s1t : JetAlgebra N := jetTrunc N σt
  set s1ti : JetAlgebra N := jetTrunc N (fun ε => (σt ε)⁻¹)
  set ds1t : JetAlgebra N := jetTrunc N dσt
  set ω_l : JetAlgebra N := jetTrunc N (fun ε => ((rt_u ε : ℂˣ) : ℂ))
  set dω_l : JetAlgebra N := jetTrunc N ddc_t
  set p_l : JetAlgebra N := jetTrunc N (fun ε => ((clk_u ε : ℂˣ) : ℂ))
  set pi_l : JetAlgebra N := jetTrunc N (fun ε => (((clk_u ε)⁻¹ : ℂˣ) : ℂ))
  have hs1_inv := c4_jt_inv_mul jetCalc N hσ0_an hσ0_ne
  have hs2_an : AnalyticAt ℂ s2fn 0 := hΦ0_an.congr (hs2_ev.mono fun _ h => h.symm)
  have hs2_0_ne : s2fn 0 ≠ 0 := by rw [hs2_ev.self_of_nhds]; exact hΦ0_ne
  have hs2_inv := c4_jt_inv_mul jetCalc N hs2_an hs2_0_ne
  have hC_inv := c4_jt_inv_mul jetCalc N (ha_an.fun_mul hsl_an) (mul_ne_zero ha_ne hsl_ne)
  have hs1t_inv := c4_jt_inv_mul jetCalc N hσt_an hσt_ne
  have hΦ0_sq : AnalyticAt ℂ (fun ε => Φ0 ε ^ 2) 0 := hΦ0_an.pow 2
  have haΦ_an : AnalyticAt ℂ (fun ε => a_fn ε * Φ0 ε ^ 2) 0 := ha_an.fun_mul hΦ0_sq
  have haΦ_0 : a_fn 0 * Φ0 0 ^ 2 ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero 2 hΦ0_ne)
  have haΦ_inv : AnalyticAt ℂ (fun ε => (a_fn ε * Φ0 ε ^ 2)⁻¹) 0 := haΦ_an.fun_inv haΦ_0
  have hω_eq : ω_l = s2 * s1ti := by
    rw [show ω_l = jetTrunc N (fun ε => ((rt_u ε : ℂˣ) : ℂ)) from rfl, c4_jt_congr jetCalc N hroot_div,
        c4_jt_div jetCalc N hρn_t_an hσt_an hσt_ne, hρn_t_eq]
  have hω_s1t : ω_l * s1t = s2 := by rw [hω_eq, mul_assoc, hs1t_inv.1, mul_one]
  have hp_inv : pi_l * p_l = 1 := by
    have hpi_eq : (fun ε => (((clk_u ε)⁻¹ : ℂˣ) : ℂ)) = fun ε => ((clk_u ε : ℂˣ) : ℂ)⁻¹ :=
      funext fun ε => by simp
    change jetTrunc N (fun ε => (((clk_u ε)⁻¹ : ℂˣ) : ℂ)) * jetTrunc N (fun ε => ((clk_u ε : ℂˣ) : ℂ)) = 1
    rw [hpi_eq]
    exact (c4_jt_inv_mul jetCalc N hp_an (Units.ne_zero (clk_u 0))).1
  have hp_eq : p_l = C_l * (ω_l * ω_l) := by
    have h1 := c4_jt_congr jetCalc N hclk_ev
    have h2 : jetTrunc N ds_t = jetTrunc N sl_fn * (s1ti * s1ti) := by
      rw [c4_jt_congr jetCalc N hds_t_ev, c4_jt_mul jetCalc N hsl_an hdoff_t_an, hdoff_t,
          c4_jt_pow2 jetCalc N (hσt_an.fun_inv hσt_ne), sq]
    rw [show p_l = jetTrunc N (fun ε => ((clk_u ε : ℂˣ) : ℂ)) from rfl, h1,
        c4_jt_mul jetCalc N haΦ_an hds_t_an, c4_jt_mul jetCalc N ha_an hΦ0_sq,
        c4_jt_pow2 jetCalc N hΦ0_an, ← c4_jt_congr jetCalc N hs2_ev, h2, hω_eq]
    have hC_mul : C_l = jetTrunc N a_fn * jetTrunc N sl_fn := c4_jt_mul jetCalc N ha_an hsl_an
    rw [hC_mul]; ring
  have hpi_eq : pi_l * (C_l * (ω_l * ω_l)) = 1 := by rw [← hp_eq]; exact hp_inv
  have hprod_d : jetTrunc N dρn_t = dω_l * s1t + ω_l * ds1t := by
    rw [c4_jt_congr jetCalc N hprod_d_ev, c4_jt_add jetCalc N (hddc_t_an.fun_mul hσt_an) (hdc_t_an.fun_mul hdσt_an),
        c4_jt_mul jetCalc N hddc_t_an hσt_an, c4_jt_mul jetCalc N hdc_t_an hdσt_an,
        ← c4_jt_congr jetCalc N hroot_ev]
  have hds2_eq : pi_l * dω_l * s1t + pi_l * ω_l * ds1t = ds2 := by
    have h1 : p_l * ds2 = dω_l * s1t + ω_l * ds1t := by
      rw [show p_l = jetTrunc N (fun ε => ((clk_u ε : ℂˣ) : ℂ)) from rfl, c4_jt_congr jetCalc N hclk_ev,
          show ds2 = jetTrunc N ds2fn from rfl, c4_jt_congr jetCalc N hds2_ev,
          c4_jt_mul jetCalc N haΦ_an hds_t_an, c4_jt_mul jetCalc N hdΦ0_an haΦ_inv]
      have hcan : jetTrunc N (fun ε => a_fn ε * Φ0 ε ^ 2) * jetTrunc N (fun ε => (a_fn ε * Φ0 ε ^ 2)⁻¹) = 1 :=
        (c4_jt_inv_mul jetCalc N haΦ_an haΦ_0).2
      have hLHS : jetTrunc N (fun ε => a_fn ε * Φ0 ε ^ 2) * jetTrunc N ds_t *
            (jetTrunc N dΦ0 * jetTrunc N (fun ε => (a_fn ε * Φ0 ε ^ 2)⁻¹)) =
          jetTrunc N ds_t * jetTrunc N dΦ0 := by
        linear_combination (jetTrunc N ds_t * jetTrunc N dΦ0) * hcan
      rw [hLHS, ← c4_jt_mul jetCalc N hds_t_an hdΦ0_an, ← hdρn_t_eq, hprod_d]
    linear_combination pi_l * h1.symm + ds2 * hp_inv
  have hF_fac : c4_jtMat N Fmat = !![s1t, s1t * α_star; ds1t, ds1t * α_star + s1ti] * !![s1i, 0; -ds1, s1] := by
    apply c4_mat_of_col0_entry01_det _ s1 s1i ds1 s1t s1ti ds1t α_star hs1_inv.2 hs1t_inv.2
    · have h1 := hF_det
      have e : (fun ε => (Fmat ε).det) = fun ε => Fmat ε 0 0 * Fmat ε 1 1 - Fmat ε 0 1 * Fmat ε 1 0 :=
        funext fun ε => Matrix.det_fin_two _
      rw [e, c4_jt_sub jetCalc N ((hF_an 0 0).fun_mul (hF_an 1 1)) ((hF_an 0 1).fun_mul (hF_an 1 0)),
          c4_jt_mul jetCalc N (hF_an 0 0) (hF_an 1 1), c4_jt_mul jetCalc N (hF_an 0 1) (hF_an 1 0)] at h1
      exact h1
    · have h1 := hF_col0
      rw [c4_jt_add jetCalc N ((hF_an 0 0).fun_mul hσ0_an) ((hF_an 0 1).fun_mul hdσ0_an),
          c4_jt_mul jetCalc N (hF_an 0 0) hσ0_an, c4_jt_mul jetCalc N (hF_an 0 1) hdσ0_an] at h1
      exact h1
    · have h1 := hF_col1
      rw [c4_jt_add jetCalc N ((hF_an 1 0).fun_mul hσ0_an) ((hF_an 1 1).fun_mul hdσ0_an),
          c4_jt_mul jetCalc N (hF_an 1 0) hσ0_an, c4_jt_mul jetCalc N (hF_an 1 1) hdσ0_an] at h1
      exact h1
    · change jetTrunc N (fun ε => Fmat ε 0 1) = s1 * s1t * α_star
      rw [c4_jt_congr jetCalc N h01_ev, c4_jt_mul jetCalc N (hσ0_an.fun_mul hσt_an) hα_an,
          c4_jt_mul jetCalc N hσ0_an hσt_an]
  have hpi_an : AnalyticAt ℂ (fun ε => (((clk_u ε)⁻¹ : ℂˣ) : ℂ)) 0 :=
    (hp_an.fun_inv (Units.ne_zero (clk_u 0))).congr (Filter.Eventually.of_forall fun _ => by simp)
  have hw_u_an : AnalyticAt ℂ (fun ε => ((rt_u ε : ℂˣ) : ℂ)) 0 := hdc_t_an.congr (hroot_ev.mono fun _ h => h.symm)
  have hJ_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun ε => opticalJetChange (clk_u ε) (rt_u ε) (ddc_t ε) a b) 0 := fun a b => by
    fin_cases a <;> fin_cases b
    · exact hw_u_an
    · exact analyticAt_const
    · exact hpi_an.fun_mul hddc_t_an
    · exact hpi_an.fun_mul hw_u_an
  have hJ_jt : c4_jtMat N (fun ε => opticalJetChange (clk_u ε) (rt_u ε) (ddc_t ε)) =
      !![ω_l, 0; pi_l * dω_l, pi_l * ω_l] := by
    ext a b; fin_cases a <;> fin_cases b
    · rfl
    · exact c4_jt_zero jetCalc N
    · exact c4_jt_mul jetCalc N hpi_an hddc_t_an
    · exact c4_jt_mul jetCalc N hpi_an hw_u_an
  refine ⟨hs1_inv.2, hs2_inv.2, hC_inv.2, ?_⟩
  rw [c4_jtMat_mul jetCalc N hJ_an hF_an, hJ_jt, hF_fac, ← Matrix.mul_assoc,
      c4_J_mul_P s1t s1ti ds1t s2 s2i ds2 α_star ω_l pi_l dω_l C_l C_li hs1t_inv.2 hs2_inv.2 hC_inv.2 hω_s1t hds2_eq hpi_eq]

private theorem c4_frameChange_factor
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1) (hTimeClock : T_6_2_an32_time_clock)
    (compInv : T_6_2_compact_parameter_inverse) (compCong : T_6_jet_multivariate_comp_congruent)
    {P : GenerationPresentation} {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac ρE δ_sm R_sm rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    {E4 : ℂ × MPt → MPt} {dens : ℂ × MPt → ℂ} {M : K5Chart → ℂ × P9Pt → P9Pt}
    {F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ} {L : FiniteSourceMetricLift}
    (hSrc : IsSourceStageReadout C R) (hSel : IsSourceSelectedTractor Λ C R)
    (hη_5b : 0 < η_5b) (hRρ : R_hit < ρ₀) (hm : 0 < m)
    (hδ₁ : 0 < δ₁) (hρ_jacT : ρ_jac ≤ T_hit)
    (hρX_eq : ρX = 600 * δ₁) (hρX_jac : ρX ≤ ρ_jac) (hδ₁R : δ₁ ≤ R_hit) (_hrE : r ≤ ρE / 100)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hρ₀rPt : ρ₀ ≤ rPt) (hrPtR : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hδsm_lt : δ_sm < min δ (min δ₁ (r / 4))) (hRsm_lt : R_sm < Rd)
    (hChart : ∀ l, C.chart l ⊆ k5Tube δ_sm R_sm)
    (htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2) (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit)
    (hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hdensA : AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hM0 : ∀ l, ∀ z ∈ k5Tube δ Rd, M l (0, z) = generationFlatToPhysical z)
    (hLraw : L.toRawSourceOpticalLift = R.lift) (hLtn : L.toNormal = toNormal)
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z)⁻¹] *
          F_0 l ((ε, M l (ε, z)), u / an20ChartUnit (Y_base ε) l z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (hPhysBounds : ∀ l, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖γ (q.1, hitBase (P.physicalChart l) q.2, canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t)‖ < ρE ∧
        ‖E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2, canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t))‖ < ρE ∧
        AnalyticAt ℂ (fun s => dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, s)))) t ∧
        ‖dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2)
    (hThk : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ l, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base ε) l false z = M l (ε, z) ∧
      storedMoser (Y_base ε) l false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base ε (.moserMultiplier l false) z ≠ 0 ∧
      Y_base ε (.moserMultiplier l false) z * Y_base ε (.moserMultiplier l true) z = 1)
    (hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) false x = E4 (ε, x) ∧ Y_base ε (.density false) x = dens (ε, x))
    (hLeftMoser : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ l, ∀ y ∈ k5Tube δ Rd,
      storedMoser (Y_base ε) l true (storedMoser (Y_base ε) l false y) = y)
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
    (hPush : ∀ l, ∀ y ∈ C.chart l,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ‖ft2RayBase l y‖ < r / 4 ∧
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
    (l : K5Chart) {w : ℂ → P9Pt} (hw_an : ∀ q, AnalyticAt ℂ (fun ε => w ε q) 0)
    (hw_nhds : C.chart l ∈ 𝓝 (w 0)) :
    let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
      (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
      (fun l' _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l' z')⁻¹] *
        F_0 l' ((ε, M l' (ε, z')), u / an20ChartUnit (Y_base ε) l' z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l' z'])
      (fun i j z' => if h : Y_base ε (.multiplier i j false) z' = 0 then 1 else Units.mk0 _ h)
    let timeChange := p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R
    let storedZ := fun ε l' z' => storedMoser (Y ε) l' true (L.chartToPhysical ε l' z')
    let normalizedPoint := fun ε l' z' t => storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε l' z' t))
    let densityChange := fun ε l' z' t => Y ε (.density false) (normalizedPoint ε l' z' t) / L.density ε (L.rayPoint ε l' z' t)
    let clockUnit := fun ε l' z' => p59UnitOrOne (deriv (timeChange ε l' z') (L.physicalHitTime ε l' z'))
    let rootUnit := fun ε l' z' => p59UnitOrOne (densityChange ε l' z' (L.physicalHitTime ε l' z'))
    let frameChange := fun ε l' z' =>
      let t := L.physicalHitTime ε l' z'
      opticalJetChange (clockUnit ε l' z') (rootUnit ε l' z') (deriv (densityChange ε l' z') t) * L.fundamental ε l' t z'
    let s1 : JetAlgebra N := jetTrunc N (fun ε => sourceRayDensity R.lift ε l (w ε) 0)
    let s1i : JetAlgebra N := jetTrunc N (fun ε => (sourceRayDensity R.lift ε l (w ε) 0)⁻¹)
    let ds1 : JetAlgebra N := jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε l (w ε)) 0)
    let s2 : JetAlgebra N := jetTrunc N (fun ε => Y ε (.cauchy l 0) (storedZ ε l (w ε)))
    let s2i : JetAlgebra N := jetTrunc N (fun ε => (Y ε (.cauchy l 0) (storedZ ε l (w ε)))⁻¹)
    let ds2 : JetAlgebra N := jetTrunc N (fun ε => Y ε (.cauchy l 1) (storedZ ε l (w ε)))
    let α_star : JetAlgebra N := jetTrunc N (fun ε => sourceReadoutAffineOffset R ε l (w ε) (L.physicalHitTime ε l (w ε)))
    let C_l : JetAlgebra N := jetTrunc N (fun ε => an20ChartUnit (Y ε) l (storedZ ε l (w ε)) * L.affineSlope ε l (w ε))
    let C_li : JetAlgebra N := jetTrunc N (fun ε => (an20ChartUnit (Y ε) l (storedZ ε l (w ε)) * L.affineSlope ε l (w ε))⁻¹)
    (∀ a b : Fin 2, AnalyticAt ℂ (fun ε => frameChange ε l (w ε) a b) 0) ∧
    (frameChange 0 l (w 0)).det ≠ 0 ∧
    s1 * s1i = 1 ∧ s2 * s2i = 1 ∧ C_l * C_li = 1 ∧
    c4_jtMat N (fun ε => frameChange ε l (w ε)) =
      !![s2, 0; ds2, s2i] * !![1, α_star; 0, C_li] * !![s1i, 0; -ds1, s1] := by
  intro Y timeChange storedZ normalizedPoint densityChange clockUnit rootUnit frameChange
    s1 s1i ds1 s2 s2i ds2 α_star C_l C_li
  have hw0_ch : w 0 ∈ C.chart l := mem_of_mem_nhds hw_nhds
  have hw0_sm : w 0 ∈ k5Tube δ_sm R_sm := hChart l hw0_ch
  have hw0_D : w 0 ∈ k5Tube δ Rd :=
    ⟨hw0_sm.1.trans (hδsm_lt.trans_le (min_le_left _ _)),
     hw0_sm.2.1.trans (hδsm_lt.trans_le (min_le_left _ _)),
     hw0_sm.2.2.1.trans (hδsm_lt.trans_le (min_le_left _ _)),
     hw0_sm.2.2.2.1.trans hRsm_lt, hw0_sm.2.2.2.2.trans hRsm_lt⟩
  have hFl := hFields l (w 0) hw0_sm
  have hPl := hPush l (w 0) hw0_ch
  have hρX0 : 0 < ρX := by linarith
  have hw_pi : AnalyticAt ℂ w 0 := AnalyticAt.pi hw_an
  have hw_phys0 : L.chartToPhysical 0 l (w 0) = generationFlatToPhysical (w 0) := hFl.2.2.2.2.2.2.2.1
  have hw_phys_an : ∀ q, AnalyticAt ℂ (fun ε => L.chartToPhysical ε l (w ε) q) 0 := fun q =>
    c4_slice_curve (hFl.2.2.2.2.1 q) hw_pi rfl
  have hw0_tube : L.chartToPhysical 0 l (w 0) ∈ launchPhysicalTube δ₁ R₁ := by
    rw [hw_phys0, ← hM0 l (w 0) hw0_D, ← (hThk 0 (mem_ball_self hη_5b) l (w 0) (self_subset_thickening hm _ hw0_D)).1]
    exact (hThk 0 (mem_ball_self hη_5b) l (w 0) (self_subset_thickening hm _ hw0_D)).2.1
  have hMR := c4_moser_joint_right_inv compInv hη_5b (fun _ => rfl) (fun _ _ => self_subset_thickening hm _) hAn
    (fun l' y hy => by
      change storedMoser (Y_base 0) l' false y = generationFlatToPhysical y
      rw [(hThk 0 (mem_ball_self hη_5b) l' y (self_subset_thickening hm _ hy)).1, hM0 l' y hy])
    (fun ε hε l' y hy => hLeftMoser ε hε l' y hy) l hw0_D
  have hsz_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      storedZ ε l (w ε) ∈ k5Tube δ Rd ∧ storedMoser (Y_base ε) l false (storedZ ε l (w ε)) = L.chartToPhysical ε l (w ε) := by
    have ht : Tendsto (fun ε => (ε, L.chartToPhysical ε l (w ε))) (𝓝 0) (𝓝 (0, generationFlatToPhysical (w 0))) := by
      rw [← hw_phys0]; exact (continuousAt_id.prodMk (AnalyticAt.pi hw_phys_an).continuousAt).tendsto
    exact ht.eventually hMR.2
  have hsz0 : storedZ 0 l (w 0) = w 0 := by
    change storedMoser (Y 0) l true (L.chartToPhysical 0 l (w 0)) = w 0; rw [hw_phys0]; exact hMR.1
  have hsz_an : ∀ q, AnalyticAt ℂ (fun ε => storedZ ε l (w ε) q) 0 := fun q =>
    c4_slice_curve (c4_stored_an_moser hAn l true q (self_subset_thickening hm _ hw0_tube)) (AnalyticAt.pi hw_phys_an) rfl
  have ht_an : AnalyticAt ℂ (fun ε => L.physicalHitTime ε l (w ε)) 0 := c4_slice_curve hFl.2.2.2.1 hw_pi rfl
  have ht0 : L.physicalHitTime 0 l (w 0) = 0 := hFl.2.2.2.2.2.2.1
  have hsl_an : AnalyticAt ℂ (fun ε => L.affineSlope ε l (w ε)) 0 := c4_slice_curve hFl.2.2.2.2.2.1 hw_pi rfl
  have hsl0 : L.affineSlope 0 l (w 0) = generationHilbertFrameSign l := hFl.2.2.2.2.2.2.2.2
  have hal_an : AnalyticAt ℂ (fun ε => an20ChartUnit (Y ε) l (storedZ ε l (w ε))) 0 :=
    analyticAt_const.fun_mul (c4_slice_curve (c4_stored_an_moserMul hAn l false (self_subset_thickening hm _ hw0_D))
      (AnalyticAt.pi hsz_an) hsz0)
  have hal0_ne : an20ChartUnit (Y 0) l (storedZ 0 l (w 0)) ≠ 0 := by
    rw [hsz0]; exact mul_ne_zero (c4_sign_ne l) (hThk 0 (mem_ball_self hη_5b) l (w 0) (self_subset_thickening hm _ hw0_D)).2.2.1
  obtain ⟨hrp0_R, hrp0_r4, hrp_3an, hσ1_3an, hσ1_00, hoff_3an, hoff_d_3an, hs_3an, hs_d_3an,
      hF_an, hσ1_0_an, hσ1_t_an, hdσ1_0_an, hdσ1_t_an, hα_an, hF_det, hF_col, hdoff_t⟩ :=
    c4_frameChange_source_part jetCalc compCong hSrc hSel hRρ hρ₀rPt hrPtR hρray hChart hFlat0 hFields l hw_an hw_nhds hPl.2.1
  -- Clock, densityChange, and Cauchy states on normalized side
  obtain ⟨η_c, hη_c, hη_c_le, hΦ_an, hClk_an, hClk_eq⟩ :=
    c4_single_chart_clock_an hClockFam hClock1 jetCalc hη_5b hρX0 hρX_jac hρ_jacT hδ₁R hcanonδ
      hFA hγA (fun ε hε => Or.inr fun c' w' hwc => (hHitAt ε hε).2.2.2.2.2.2.2.1 c' _ (hitDir w') hwc.1 hwc.2.1 hwc.2.2)
      hE4A hdensA (fun l' q hq t ht => let hp := hPhysBounds l' q hq t ht; ⟨hp.1, hp.2.1, hp.2.2.2⟩)
      hEvEq hw_phys_an hw0_tube hsz_ev
  set Φ_l : ℂ × ℂ → ℂ := fun p =>
    dens (p.1, E4 (p.1, γ (p.1, hitBase (P.physicalChart l) (L.chartToPhysical p.1 l (w p.1)),
      canonDir (fun x => F (p.1, x)) (P.physicalChart l) (L.chartToPhysical p.1 l (w p.1)), p.2)))
  have hΦ_0_ne : Φ_l (0, 0) ≠ 0 := by
    intro h0; have hb := (hPhysBounds l (0, L.chartToPhysical 0 l (w 0)) ⟨mem_ball_self hη_5b, hw0_tube⟩ 0 (mem_ball_self (by linarith))).2.2.2
    rw [show Φ_l (0, 0) = dens (0, E4 (0, γ (0, hitBase (P.physicalChart l) (L.chartToPhysical 0 l (w 0)),
      canonDir (fun x => F (0, x)) (P.physicalChart l) (L.chartToPhysical 0 l (w 0)), 0))) from rfl] at h0
    rw [h0] at hb; norm_num at hb
  have hs2_eq_ev : (fun ε => Y ε (.cauchy l 0) (storedZ ε l (w ε))) =ᶠ[𝓝 (0 : ℂ)] fun ε => Φ_l (ε, 0) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_c), hsz_ev] with ε hεc ⟨_, hszM⟩
    have hε5 := ball_subset_ball hη_c_le hεc
    have hC1 := hClock1 (f := fun s => Φ_l (ε, s) ^ 2) hρX0
      (fun s hs => ((((hΦ_an (ε, s) ⟨hεc, hs⟩).pow 2).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).congr
        (Filter.Eventually.of_forall fun _ => by simp)).differentiableAt.differentiableWithinAt)
      (fun s hs => (hPhysBounds l (ε, L.chartToPhysical ε l (w ε)) ⟨hε5, (hClk_eq ε hεc).1⟩ s (ball_subset_ball hρX_jac hs)).2.2.2)
    have hinv0 : an20ClockInv1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v t => γ (ε, x, v, t)) (Y_base ε) l (storedZ ε l (w ε)))) ρX (0 / an20ChartUnit (Y_base ε) l (storedZ ε l (w ε))) = 0 := by
      have hrate : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
          (fun x v t => γ (ε, x, v, t)) (Y_base ε) l (storedZ ε l (w ε))) = fun s => Φ_l (ε, s) ^ 2 := by
        funext s; unfold an20Rate an20PhysRay; rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2, hszM]
      have h0_eq : (0 : ℂ) / an20ChartUnit (Y_base ε) l (storedZ ε l (w ε)) = an20Clock1 (fun s => Φ_l (ε, s) ^ 2) 0 := by
        rw [zero_div, hC1.1]
      rw [h0_eq, hrate]; exact (hC1.2.2.2.2.2 0 (mem_ball_self (by linarith))).2
    show Y_base ε (.density false) (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX l (storedZ ε l (w ε)) 0) = _
    unfold an20Ray an18Ray; rw [hinv0, (hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2]; unfold an20PhysRay; rw [hszM]
  have hds2_eq_ev : (fun ε => Y ε (.cauchy l 1) (storedZ ε l (w ε))) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun s => Φ_l (ε, s)) 0 * (an20ChartUnit (Y ε) l (storedZ ε l (w ε)) * Φ_l (ε, 0) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_c), hsz_ev, hal_an.continuousAt.eventually_ne hal0_ne] with ε hεc ⟨_, hszM⟩ hane
    have hε5 := ball_subset_ball hη_c_le hεc
    have hrate : an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
        (fun x v t => γ (ε, x, v, t)) (Y_base ε) l (storedZ ε l (w ε))) = fun s => Φ_l (ε, s) ^ 2 := by
      funext s; unfold an20Rate an20PhysRay; rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2, hszM]
    have hTC := hTimeClock (Φ := fun s => Φ_l (ε, s)) hane hδ₁ (by linarith)
      (fun s hs => (hPhysBounds l (ε, L.chartToPhysical ε l (w ε)) ⟨hε5, (hClk_eq ε hεc).1⟩ s (ball_subset_ball hρX_jac hs)).2.2.1)
      (fun s hs => (hPhysBounds l (ε, L.chartToPhysical ε l (w ε)) ⟨hε5, (hClk_eq ε hεc).1⟩ s (ball_subset_ball hρX_jac hs)).2.2.2)
    have hfn : (Y_base ε (.density false) ∘ an20Ray P.physicalChart (fun x => F (ε, x))
        (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX l (storedZ ε l (w ε))) =
        fun u => Φ_l (ε, an32Time (fun s => Φ_l (ε, s)) ρX (an20ChartUnit (Y_base ε) l (storedZ ε l (w ε))) u) := by
      funext u; show Y_base ε (.density false) (storedEval (Y_base ε) false (an20PhysRay _ _ _ _ _ _ _)) = _
      rw [(hEvEq ε hε5 _).1, (hEvEq ε hε5 _).2, hrate]; unfold an20PhysRay; rw [hszM]; rfl
    show deriv (Y_base ε (.density false) ∘ an20Ray P.physicalChart (fun x => F (ε, x))
      (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX l (storedZ ε l (w ε))) 0 = _
    rw [hfn]
    have hfd0 := (hTC.2.2.2.2.2.2.2.2.1 0 hTC.2.2.1).2.2.2.self_of_nhds
    dsimp only at hfd0; rw [hTC.2.2.2.1] at hfd0
    have hΦd0 : HasDerivAt (fun s => Φ_l (ε, s)) (deriv (fun s => Φ_l (ε, s)) 0) 0 :=
      (c4_comp (hΦ_an (ε, 0) ⟨hεc, mem_ball_self hρX0⟩) (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
    have hch := HasDerivAt.comp (0 : ℂ) (by rw [hTC.2.2.2.1]; exact hΦd0) hfd0
    exact hch.deriv
  have hΦ0_an : AnalyticAt ℂ (fun ε => Φ_l (ε, 0)) 0 := c4_slice_eps (hΦ_an (0, 0) ⟨mem_ball_self hη_c, mem_ball_self hρX0⟩)
  have hdΦ0_an : AnalyticAt ℂ (fun ε => deriv (fun s => Φ_l (ε, s)) 0) 0 :=
    c4_slice_eps (jetCalc.2.1.2.1 (hΦ_an (0, 0) ⟨mem_ball_self hη_c, mem_ball_self hρX0⟩))
  -- Identify clockUnit = deriv (timeChange) (t_*) = a_l * Φ_l(ε, 0)^2 * deriv (s_l ε) (t_* ε)
  have htc_t_an : AnalyticAt ℂ (fun p : ℂ × ℂ => timeChange p.1 l (w p.1) p.2) (0, 0) := by
    have hs_2an : AnalyticAt ℂ (fun p : ℂ × ℂ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime p.1 l (w p.1) p.2) (0, 0) :=
      c4_comp hs_3an (analyticAt_fst.prod ((c4_comp hw_pi analyticAt_fst rfl).prod analyticAt_snd)) rfl
    have hs00 : p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 l (w 0) 0 = 0 := by
      unfold p59PhysicalAffineParam; rw [ht0, sub_self, mul_zero]
    have hprod := (c4_comp hal_an analyticAt_fst rfl).fun_mul
      (c4_comp (hClk_an (0, 0) ⟨mem_ball_self hη_c, mem_ball_self hρX0⟩) (analyticAt_fst.prod hs_2an) (Prod.ext rfl hs00))
    refine hprod.congr ?_
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hη_c),
      hs_2an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hs00]; exact mem_ball_self hρX0))] with p hp1 hp2
    change an20ChartUnit (Y_base p.1) l (storedZ p.1 l (w p.1)) *
        an20Clock1 (fun s => Φ_l (p.1, s) ^ 2) (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime p.1 l (w p.1) p.2) =
      an20ChartUnit (Y_base p.1) l (storedZ p.1 l (w p.1)) *
        an20Clock1 (an20Rate (Y_base p.1) (an20PhysRay P.physicalChart (fun x => F (p.1, x))
          (fun x v s => γ (p.1, x, v, s)) (Y_base p.1) l (storedZ p.1 l (w p.1))))
          (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime p.1 l (w p.1) p.2)
    rw [(hClk_eq p.1 hp1).2 _ hp2]
  have hdt_eq_ev : (fun ε => deriv (timeChange ε l (w ε)) (L.physicalHitTime ε l (w ε))) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => (an20ChartUnit (Y ε) l (storedZ ε l (w ε)) * Φ_l (ε, 0) ^ 2) *
        deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε)) := by
    have hs_2an : AnalyticAt ℂ (fun p : ℂ × ℂ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime p.1 l (w p.1) p.2) (0, 0) :=
      c4_comp hs_3an (analyticAt_fst.prod ((c4_comp hw_pi analyticAt_fst rfl).prod analyticAt_snd)) rfl
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_c),
      c4_ev_an_tendsto hs_2an ((continuousAt_id.prodMk ht_an.continuousAt).tendsto.mono_right (by rw [ht0]; exact le_rfl))]
      with ε hεc hs_ε
    have hε5 := ball_subset_ball hη_c_le hεc
    have hC1 := hClock1 (f := fun s => Φ_l (ε, s) ^ 2) hρX0
      (fun s hs => ((((hΦ_an (ε, s) ⟨hεc, hs⟩).pow 2).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).congr
        (Filter.Eventually.of_forall fun _ => by simp)).differentiableAt.differentiableWithinAt)
      (fun s hs => (hPhysBounds l (ε, L.chartToPhysical ε l (w ε)) ⟨hε5, (hClk_eq ε hεc).1⟩ s (ball_subset_ball hρX_jac hs)).2.2.2)
    have hsd : DifferentiableAt ℂ (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε)) :=
      (c4_comp hs_ε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hs0 : p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε) (L.physicalHitTime ε l (w ε)) = 0 := by
      unfold p59PhysicalAffineParam; rw [sub_self, mul_zero]
    have htc_ev : timeChange ε l (w ε) =ᶠ[𝓝 (L.physicalHitTime ε l (w ε))]
        fun τ => an20ChartUnit (Y_base ε) l (storedZ ε l (w ε)) *
          an20Clock1 (fun s => Φ_l (ε, s) ^ 2) (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε) τ) := by
      filter_upwards [hsd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hs0]; exact mem_ball_self hρX0))] with τ hτ
      change an20ChartUnit (Y_base ε) l (storedZ ε l (w ε)) *
          an20Clock1 (an20Rate (Y_base ε) (an20PhysRay P.physicalChart (fun x => F (ε, x))
            (fun x v s => γ (ε, x, v, s)) (Y_base ε) l (storedZ ε l (w ε))))
            (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε) τ) = _
      rw [(hClk_eq ε hεc).2 _ hτ]
    rw [htc_ev.deriv_eq]
    have hd1 : HasDerivAt (an20Clock1 (fun s => Φ_l (ε, s) ^ 2) ∘
        p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε))
        (Φ_l (ε, 0) ^ 2 * deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε)))
        (L.physicalHitTime ε l (w ε)) :=
      HasDerivAt.comp (L.physicalHitTime ε l (w ε)) (by rw [hs0]; exact hC1.2.1 0 (mem_ball_self hρX0)) hsd.hasDerivAt
    have hd2 := hd1.const_mul (an20ChartUnit (Y_base ε) l (storedZ ε l (w ε)))
    have hd2_eq : deriv (fun τ => an20ChartUnit (Y_base ε) l (storedZ ε l (w ε)) *
        an20Clock1 (fun s => Φ_l (ε, s) ^ 2) (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε) τ))
        (L.physicalHitTime ε l (w ε)) =
        an20ChartUnit (Y_base ε) l (storedZ ε l (w ε)) *
          (Φ_l (ε, 0) ^ 2 * deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε))) :=
      hd2.deriv
    change _ = (an20ChartUnit (Y_base ε) l (storedZ ε l (w ε)) * Φ_l (ε, 0) ^ 2) * _
    rw [hd2_eq]; ring
  have hds_t_ev : (fun ε => deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε))) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => L.affineSlope ε l (w ε) * deriv (sourceReadoutAffineOffset R ε l (w ε)) (L.physicalHitTime ε l (w ε)) := by
    filter_upwards [c4_ev_an_tendsto hoff_3an
      ((continuousAt_id.prodMk (hw_pi.continuousAt.prodMk ht_an.continuousAt)).tendsto.mono_right (by rw [ht0]; exact le_rfl))] with ε hε
    have hd : DifferentiableAt ℂ (sourceReadoutAffineOffset R ε l (w ε)) (L.physicalHitTime ε l (w ε)) :=
      (c4_comp hε (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    show deriv (fun τ => L.affineSlope ε l (w ε) * (sourceReadoutAffineOffset R ε l (w ε) τ -
      sourceReadoutAffineOffset R ε l (w ε) (L.physicalHitTime ε l (w ε)))) (L.physicalHitTime ε l (w ε)) = _
    rw [deriv_const_mul _ (hd.sub_const _), deriv_sub_const]
  have hds_t_an : AnalyticAt ℂ (fun ε => deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε))) 0 :=
    c4_comp hs_d_3an (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0))
  have hdoff_t_an : AnalyticAt ℂ (fun ε => deriv (sourceReadoutAffineOffset R ε l (w ε)) (L.physicalHitTime ε l (w ε))) 0 :=
    c4_comp hoff_d_3an (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0))
  have hdt_0_ne : deriv (timeChange 0 l (w 0)) (L.physicalHitTime 0 l (w 0)) ≠ 0 := by
    have hdt0 : deriv (timeChange 0 l (w 0)) (L.physicalHitTime 0 l (w 0)) =
        (an20ChartUnit (Y 0) l (storedZ 0 l (w 0)) * Φ_l (0, 0) ^ 2) *
          deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 l (w 0)) (L.physicalHitTime 0 l (w 0)) :=
      hdt_eq_ev.self_of_nhds
    have hds0 : deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 l (w 0)) (L.physicalHitTime 0 l (w 0)) =
        L.affineSlope 0 l (w 0) * deriv (sourceReadoutAffineOffset R 0 l (w 0)) (L.physicalHitTime 0 l (w 0)) :=
      hds_t_ev.self_of_nhds
    rw [hdt0, hds0]
    have hdoff0 : deriv (sourceReadoutAffineOffset R 0 l (w 0)) (L.physicalHitTime 0 l (w 0)) = 1 := by
      have h1 := c4_jt_eval_zero jetCalc N hdoff_t; rw [h1, ht0, hσ1_00]; norm_num
    rw [hdoff0, mul_one, hsl0]
    exact mul_ne_zero (mul_ne_zero hal0_ne (pow_ne_zero 2 hΦ_0_ne)) (c4_sign_ne l)
  have hclk_an : AnalyticAt ℂ (fun ε => deriv (timeChange ε l (w ε)) (L.physicalHitTime ε l (w ε))) 0 :=
    c4_slice_curve (jetCalc.2.1.2.1 htc_t_an) ht_an ht0
  have hclk_unit_ev : (fun ε => ((clockUnit ε l (w ε) : ℂˣ) : ℂ)) =ᶠ[𝓝 (0 : ℂ)] fun ε => deriv (timeChange ε l (w ε)) (L.physicalHitTime ε l (w ε)) :=
    (hclk_an.continuousAt.eventually_ne hdt_0_ne).mono fun ε hne => by simp [clockUnit, p59UnitOrOne, hne]
  -- Lift hPush position & velocity at (w ε, t_* ε) and compose with G(ε, x) = dens (ε, E4 (ε, x))
  have htn_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => toNormal v.1 (R.lift.rayPoint v.1 l v.2.1 v.2.2)) (0, w 0, 0) :=
    c4_comp (htoNormalA _ ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr (lt_trans hrp0_R hRρ)⟩) (analyticAt_fst.prod hrp_3an) rfl
  have htn_d_3an : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => deriv (fun τ => toNormal v.1 (R.lift.rayPoint v.1 l v.2.1 τ)) v.2.2 a) (0, w 0, 0) := fun a => by
    let G : (ℂ × P9Pt) × ℂ → ℂ := fun p => toNormal p.1.1 (R.lift.rayPoint p.1.1 l p.1.2 p.2) a
    have hG : AnalyticAt ℂ G ((0, w 0), 0) :=
      c4_comp (c4_proj_comp a htn_3an) ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    refine (c4_comp (jetCalc.2.1.2.1 hG) ((analyticAt_fst.prod (c4_snd_fst _)).prod (c4_snd_snd _)) rfl).congr ?_
    filter_upwards [htn_3an.eventually_analyticAt] with v hv
    have hd : DifferentiableAt ℂ (fun τ => toNormal v.1 (R.lift.rayPoint v.1 l v.2.1 τ)) v.2.2 :=
      (c4_comp hv (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt v.2.2 hd.hasDerivAt).deriv
  have hcc0 := hcanonδ (P.physicalChart l) hw0_tube
  have hbase_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => hitBase (P.physicalChart l) (L.chartToPhysical v.1 l v.2)) (0, w 0) :=
    AnalyticAt.pi fun q => by unfold hitBase; split_ifs <;> [exact analyticAt_const; exact hFl.2.2.2.2.1 0; exact hFl.2.2.2.2.1 1; exact hFl.2.2.2.2.1 2]
  have hk_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => canonDir (fun x => F (v.1, x)) (P.physicalChart l) (L.chartToPhysical v.1 l v.2)) (0, w 0) := by
    refine AnalyticAt.pi fun a => ?_

    simp only [canonDir, Matrix.mulVec, dotProduct]

    refine Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
    have hFa := c4_comp (hFA a b (0, hitBase (P.physicalChart l) (L.chartToPhysical 0 l (w 0))) ⟨mem_ball_self hη_5b, mem_ball_zero_iff.mpr (hcc0.1.trans_le hδ₁R)⟩)
      (analyticAt_fst.prod hbase_2an) rfl
    have hnda : AnalyticAt ℂ (fun v : ℂ × P9Pt => nullDir (P.physicalChart l) (hitDir (L.chartToPhysical v.1 l v.2)) b) (0, w 0) := by
      have h1 : AnalyticAt ℂ (fun v : ℂ × P9Pt => p1Spinor (P.physicalChart l).1 (L.chartToPhysical v.1 l v.2 3) b.1) (0, w 0) := by
        unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact hFl.2.2.2.2.1 3]
      have h2 : AnalyticAt ℂ (fun v : ℂ × P9Pt => p1Spinor (P.physicalChart l).2 (L.chartToPhysical v.1 l v.2 4) b.2) (0, w 0) := by
        unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact hFl.2.2.2.2.1 4]
      exact h1.fun_mul h2
    exact hFa.fun_mul hnda
  have hk5_0 := (hHitAt 0 (mem_ball_self hη_5b)).2.2.2.2.2.2.2.1 (P.physicalChart l) _ (hitDir _) (hcc0.1.trans_le hδ₁R) hcc0.2.1 hcc0.2.2
  have hγ_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => γ (v.1, hitBase (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1),
      canonDir (fun x => F (v.1, x)) (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1), v.2.2)) (0, w 0, 0) :=
    c4_comp (hγA _ ⟨mem_ball_self hη_5b, hcc0.1.trans_le hδ₁R, hk5_0, by rw [norm_zero]; linarith⟩)
      (analyticAt_fst.prod ((c4_comp hbase_2an (analyticAt_fst.prod (c4_snd_fst _)) rfl).prod
        ((c4_comp hk_2an (analyticAt_fst.prod (c4_snd_fst _)) rfl).prod (c4_snd_snd _)))) rfl
  have hγ_d_3an : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
      deriv (fun u => γ (v.1, hitBase (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1),
        canonDir (fun x => F (v.1, x)) (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1), u)) v.2.2 a) (0, w 0, 0) := fun a => by
    let G : (ℂ × P9Pt) × ℂ → ℂ := fun p => γ (p.1.1, hitBase (P.physicalChart l) (L.chartToPhysical p.1.1 l p.1.2),
      canonDir (fun x => F (p.1.1, x)) (P.physicalChart l) (L.chartToPhysical p.1.1 l p.1.2), p.2) a
    have hG : AnalyticAt ℂ G ((0, w 0), 0) :=
      c4_comp (c4_proj_comp a hγ_3an) ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    refine (c4_comp (jetCalc.2.1.2.1 hG) ((analyticAt_fst.prod (c4_snd_fst _)).prod (c4_snd_snd _)) rfl).congr ?_
    filter_upwards [hγ_3an.eventually_analyticAt] with v hv
    have hd : DifferentiableAt ℂ (fun u => γ (v.1, hitBase (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1),
        canonDir (fun x => F (v.1, x)) (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1), u)) v.2.2 :=
      (c4_comp hv (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt v.2.2 hd.hasDerivAt).deriv
  have hs00 : p59PhysicalAffineParam R L.affineSlope L.physicalHitTime 0 l (w 0) 0 = 0 := by
    unfold p59PhysicalAffineParam; rw [ht0, sub_self, mul_zero]
  have hPush_pos : ∀ a : Index,
      jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε))) a) =
        jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), 0) a) := fun a => by
    have h1 := c4_comp_congr_fg_1d compCong N
      (fun v => toNormal v.1 (R.lift.rayPoint v.1 l v.2.1 v.2.2) a)
      (fun v => γ (v.1, hitBase (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1),
        canonDir (fun x => F (v.1, x)) (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1),
        p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 l v.2.1 v.2.2) a)
      w (fun ε => L.physicalHitTime ε l (w ε)) (w 0) 0 rfl ht0 hw_an ht_an
      (c4_proj_comp a htn_3an)
      (c4_comp (c4_proj_comp a hγ_3an) (analyticAt_fst.prod ((c4_snd_fst _).prod hs_3an)) (Prod.ext rfl (Prod.ext rfl hs00)))
      (((Filter.eventually_of_mem (continuousAt_fst (p := (w 0, (0 : ℂ))).preimage_mem_nhds hw_nhds) fun _ h => h).and
        (Filter.eventually_of_mem (continuousAt_snd (p := (w 0, (0 : ℂ))).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hρray))) fun _ h => h)).mono
        fun q ⟨hq1, hq2⟩ => ((hPush l q.1 hq1).2.2 q.2 hq2 a).1)
    have h0 : ∀ ε, p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε) (L.physicalHitTime ε l (w ε)) = 0 := fun ε => by
      unfold p59PhysicalAffineParam; rw [sub_self, mul_zero]
    simpa only [h0] using h1
  have hPush_vel : ∀ a : Index,
      jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε)) a) =
        jetTrunc N (fun ε => deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε)) *
          deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
            canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), u)) 0 a) := fun a => by
    have h1 := c4_comp_congr_fg_1d compCong N
      (fun v => deriv (fun τ => toNormal v.1 (R.lift.rayPoint v.1 l v.2.1 τ)) v.2.2 a)
      (fun v => deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 l v.2.1) v.2.2 *
        deriv (fun u => γ (v.1, hitBase (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1),
          canonDir (fun x => F (v.1, x)) (P.physicalChart l) (L.chartToPhysical v.1 l v.2.1), u))
          (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime v.1 l v.2.1 v.2.2) a)
      w (fun ε => L.physicalHitTime ε l (w ε)) (w 0) 0 rfl ht0 hw_an ht_an
      (htn_d_3an a)
      (hs_d_3an.fun_mul (c4_comp (hγ_d_3an a) (analyticAt_fst.prod ((c4_snd_fst _).prod hs_3an)) (Prod.ext rfl (Prod.ext rfl hs00))))
      (((Filter.eventually_of_mem (continuousAt_fst (p := (w 0, (0 : ℂ))).preimage_mem_nhds hw_nhds) fun _ h => h).and
        (Filter.eventually_of_mem (continuousAt_snd (p := (w 0, (0 : ℂ))).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hρray))) fun _ h => h)).mono
        fun q ⟨hq1, hq2⟩ => ((hPush l q.1 hq1).2.2 q.2 hq2 a).2)
    have h0 : ∀ ε, p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε) (L.physicalHitTime ε l (w ε)) = 0 := fun ε => by
      unfold p59PhysicalAffineParam; rw [sub_self, mul_zero]
    simpa only [h0] using h1
  -- Compose with G(ε, x) = dens (ε, E4 (ε, x)) at y₀ = toNormal 0 (rayPoint 0 l (w 0) 0) = γ(0, hitBase, k, 0)
  set y₀ : MPt := toNormal 0 (R.lift.rayPoint 0 l (w 0) 0)
  have hy0_eq : y₀ = γ (0, hitBase (P.physicalChart l) (L.chartToPhysical 0 l (w 0)),
      canonDir (fun x => F (0, x)) (P.physicalChart l) (L.chartToPhysical 0 l (w 0)), 0) := by
    funext a; have h1 := c4_jt_eval_zero jetCalc N (hPush_pos a); rwa [ht0] at h1
  have hy0_E : y₀ ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by
    rw [hy0_eq]; exact (hPhysBounds l (0, L.chartToPhysical 0 l (w 0)) ⟨mem_ball_self hη_5b, hw0_tube⟩ 0 (mem_ball_self (by linarith))).1)
  have hE4_y0_E : E4 (0, y₀) ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by
    rw [hy0_eq]; exact (hPhysBounds l (0, L.chartToPhysical 0 l (w 0)) ⟨mem_ball_self hη_5b, hw0_tube⟩ 0 (mem_ball_self (by linarith))).2.1)
  have hG_an : AnalyticAt ℂ (fun p : ℂ × MPt => dens (p.1, E4 p)) (0, y₀) :=
    c4_comp (hdensA (0, E4 (0, y₀)) ⟨mem_ball_self hη_5b, hE4_y0_E⟩)
      (analyticAt_fst.prod (hE4A (0, y₀) ⟨mem_ball_self hη_5b, hy0_E⟩)) rfl
  have hρn_2an : AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 (.density false) (normalizedPoint p.1 l (w p.1) p.2)) (0, 0) := by
    have htn_2an : AnalyticAt ℂ (fun p : ℂ × ℂ => toNormal p.1 (R.lift.rayPoint p.1 l (w p.1) p.2)) (0, 0) :=
      c4_comp htn_3an (analyticAt_fst.prod ((c4_comp hw_pi analyticAt_fst rfl).prod analyticAt_snd)) rfl
    have h1 := c4_comp hG_an (analyticAt_fst.prod htn_2an) rfl
    refine h1.congr ?_
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds (mem_ball_self hη_5b)] with p hp
    change dens (p.1, E4 (p.1, toNormal p.1 (R.lift.rayPoint p.1 l (w p.1) p.2))) =
      Y_base p.1 (.density false) (storedEval (Y_base p.1) false (L.toNormal p.1 (L.rayPoint p.1 l (w p.1) p.2)))
    rw [hLtn, hLraw, (hEvEq p.1 hp _).1, (hEvEq p.1 hp _).2]
  have hdc_2an : AnalyticAt ℂ (fun p : ℂ × ℂ => densityChange p.1 l (w p.1) p.2) (0, 0) :=
    hρn_2an.fun_div (by
      have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceRayDensity R.lift p.1 l (w p.1) p.2) (0, 0) :=
        c4_comp hσ1_3an (analyticAt_fst.prod ((c4_comp hw_pi analyticAt_fst rfl).prod analyticAt_snd)) rfl
      simpa only [hLraw, sourceRayDensity] using h1) (by rw [hLraw]; change sourceRayDensity R.lift 0 l (w 0) 0 ≠ 0; rw [hσ1_00]; exact one_ne_zero)
  have hdc_t_an : AnalyticAt ℂ (fun ε => densityChange ε l (w ε) (L.physicalHitTime ε l (w ε))) 0 :=
    c4_slice_curve hdc_2an ht_an ht0
  have hd_dc_t_an : AnalyticAt ℂ (fun ε => deriv (densityChange ε l (w ε)) (L.physicalHitTime ε l (w ε))) 0 :=
    c4_slice_curve (jetCalc.2.1.2.1 hdc_2an) ht_an ht0
  have hdc0_ne : densityChange 0 l (w 0) (L.physicalHitTime 0 l (w 0)) ≠ 0 := by
    rw [ht0]
    have h1 : Y 0 (.density false) (normalizedPoint 0 l (w 0) 0) = Φ_l (0, 0) := by
      change Y_base 0 (.density false) (storedEval (Y_base 0) false (L.toNormal 0 (L.rayPoint 0 l (w 0) 0))) = _
      rw [hLtn, hLraw, (hEvEq 0 (mem_ball_self hη_5b) _).1, (hEvEq 0 (mem_ball_self hη_5b) _).2]
      show dens (0, E4 (0, y₀)) = _; rw [hy0_eq]
    show Y 0 (.density false) (normalizedPoint 0 l (w 0) 0) / L.density 0 (L.rayPoint 0 l (w 0) 0) ≠ 0
    rw [h1, hLraw]; exact div_ne_zero hΦ_0_ne (by change sourceRayDensity R.lift 0 l (w 0) 0 ≠ 0; rw [hσ1_00]; exact one_ne_zero)
  have hroot_unit_ev : (fun ε => ((rootUnit ε l (w ε) : ℂˣ) : ℂ)) =ᶠ[𝓝 (0 : ℂ)] fun ε => densityChange ε l (w ε) (L.physicalHitTime ε l (w ε)) :=
    (hdc_t_an.continuousAt.eventually_ne hdc0_ne).mono fun ε hne => by simp [rootUnit, p59UnitOrOne, hne]
  -- Analyticity & det ≠ 0 of frameChange
  have hfc_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun ε => frameChange ε l (w ε) a b) 0 := by
    have hp_an : AnalyticAt ℂ (fun ε => ((clockUnit ε l (w ε) : ℂˣ) : ℂ)) 0 := hclk_an.congr (hclk_unit_ev.mono fun _ h => h.symm)
    have hpi_an : AnalyticAt ℂ (fun ε => (((clockUnit ε l (w ε))⁻¹ : ℂˣ) : ℂ)) 0 :=
      (hp_an.inv (Units.ne_zero (clockUnit 0 l (w 0)))).congr (Filter.Eventually.of_forall fun _ => by simp)
    have hw_u_an : AnalyticAt ℂ (fun ε => ((rootUnit ε l (w ε) : ℂˣ) : ℂ)) 0 := hdc_t_an.congr (hroot_unit_ev.mono fun _ h => h.symm)
    have hJ_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun ε => opticalJetChange (clockUnit ε l (w ε)) (rootUnit ε l (w ε))
        (deriv (densityChange ε l (w ε)) (L.physicalHitTime ε l (w ε))) a b) 0 := fun a b => by
      fin_cases a <;> fin_cases b
      · exact hw_u_an
      · exact analyticAt_const
      · exact hpi_an.fun_mul hd_dc_t_an
      · exact hpi_an.fun_mul hw_u_an
    intro a b
    have e : (fun ε => frameChange ε l (w ε) a b) = fun ε => ∑ k : Fin 2,
        opticalJetChange (clockUnit ε l (w ε)) (rootUnit ε l (w ε))
          (deriv (densityChange ε l (w ε)) (L.physicalHitTime ε l (w ε))) a k *
          R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε) k b :=
      funext fun ε => by simp [frameChange, hLraw, Matrix.mul_apply]
    rw [e]; exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (hJ_an a k).fun_mul (hF_an k b)
  have hfc_det0 : (frameChange 0 l (w 0)).det ≠ 0 := by
    show (opticalJetChange (clockUnit 0 l (w 0)) (rootUnit 0 l (w 0)) (deriv (densityChange 0 l (w 0)) (L.physicalHitTime 0 l (w 0))) *
      L.fundamental 0 l (L.physicalHitTime 0 l (w 0)) (w 0)).det ≠ 0
    rw [hLraw]
    rw [Matrix.det_mul, Matrix.det_fin_two]
    have hF0d : (R.lift.fundamental 0 l (L.physicalHitTime 0 l (w 0)) (w 0)).det = 1 := by
      have h1 := c4_jt_eval_zero jetCalc N (hF_det.trans (c4_jt_one jetCalc N).symm); exact h1
    rw [hF0d, mul_one]
    simp only [opticalJetChange, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, sub_zero]
    exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
  -- Jet identities for ω, dω, p_l, and s2, ds2
  have hρn_t_eq : jetTrunc N (fun ε => Y ε (.density false) (normalizedPoint ε l (w ε) (L.physicalHitTime ε l (w ε)))) = s2 := by
    have hL_ev : (fun ε => Y ε (.density false) (normalizedPoint ε l (w ε) (L.physicalHitTime ε l (w ε)))) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => dens (ε, E4 (ε, toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε))))) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_5b)] with ε hε
      change Y_base ε (.density false) (storedEval (Y_base ε) false (L.toNormal ε (L.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε))))) = _
      rw [hLtn, hLraw, (hEvEq ε hε _).1, (hEvEq ε hε _).2]
    rw [show s2 = jetTrunc N (fun ε => Y ε (.cauchy l 0) (storedZ ε l (w ε))) from rfl,
        c4_jt_congr jetCalc N hL_ev, c4_jt_congr jetCalc N hs2_eq_ev]
    exact c4_comp_congr compCong N (fun p : ℂ × MPt => dens (p.1, E4 p))
      (fun ε => toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε))))
      (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
        canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), 0))
      y₀ (by rw [ht0])
      (fun a => c4_comp (c4_proj_comp a htn_3an) (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0)))
      (fun a => c4_comp (c4_proj_comp a hγ_3an) (analyticAt_id.prod (hw_pi.prod analyticAt_const)) rfl)
      hG_an hPush_pos
  have hdρn_t_eq : jetTrunc N (fun ε => deriv (fun τ => Y ε (.density false) (normalizedPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε))) =
      jetTrunc N (fun ε => deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε)) *
        deriv (fun u => Φ_l (ε, u)) 0) := by
    have hDG : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun y => dens (p.1, E4 (p.1, y))) p.2 (Pi.single a 1)) (0, y₀) :=
      fun a => c4_partial_snd_analyticAt hG_an (Pi.single a 1)
    have htn_c_an : AnalyticAt ℂ (fun ε => toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε)))) 0 :=
      c4_comp htn_3an (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0))
    have hγ_c_an : AnalyticAt ℂ (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
        canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), 0)) 0 :=
      hγ_3an.comp_of_eq (analyticAt_id.prod (hw_pi.prod analyticAt_const)) rfl
    have hL_ev : (fun ε => deriv (fun τ => Y ε (.density false) (normalizedPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε))) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, fderiv ℂ (fun y => dens (ε, E4 (ε, y)))
          (toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε)))) (Pi.single a 1) *
          deriv (fun τ => toNormal ε (R.lift.rayPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε)) a := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_5b),
        c4_ev_an_tendsto htn_3an ((continuousAt_id.prodMk (hw_pi.continuousAt.prodMk ht_an.continuousAt)).tendsto.mono_right (by rw [ht0]; exact le_rfl)),
        c4_ev_an_tendsto hG_an ((continuousAt_id.prodMk htn_c_an.continuousAt).tendsto.mono_right (by rw [ht0]; exact le_rfl))]
        with ε hε htn_ε hG_ε
      have hfn : (fun τ => Y ε (.density false) (normalizedPoint ε l (w ε) τ)) = fun τ => dens (ε, E4 (ε, toNormal ε (R.lift.rayPoint ε l (w ε) τ))) :=
        funext fun τ => by change Y_base ε (.density false) (storedEval (Y_base ε) false (L.toNormal ε (L.rayPoint ε l (w ε) τ))) = _; rw [hLtn, hLraw, (hEvEq ε hε _).1, (hEvEq ε hε _).2]
      rw [hfn]
      have hd1 : DifferentiableAt ℂ (fun τ => toNormal ε (R.lift.rayPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε)) :=
        (c4_comp htn_ε (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
      have hd2 : DifferentiableAt ℂ (fun y => dens (ε, E4 (ε, y))) (toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε)))) :=
        (c4_comp hG_ε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      have hcomp := HasFDerivAt.comp_hasDerivAt (L.physicalHitTime ε l (w ε)) hd2.hasFDerivAt hd1.hasDerivAt
      have hch : deriv (fun τ => dens (ε, E4 (ε, toNormal ε (R.lift.rayPoint ε l (w ε) τ)))) (L.physicalHitTime ε l (w ε)) =
          fderiv ℂ (fun y => dens (ε, E4 (ε, y))) (toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε))))
            (deriv (fun τ => toNormal ε (R.lift.rayPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε))) :=
        hcomp.deriv
      rw [hch]
      have hsplit : deriv (fun τ => toNormal ε (R.lift.rayPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε)) =
          ∑ a : Index, deriv (fun τ => toNormal ε (R.lift.rayPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε)) a • Pi.single a 1 := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hsplit, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hR_ev : (fun ε => deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε)) *
          deriv (fun u => Φ_l (ε, u)) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, fderiv ℂ (fun y => dens (ε, E4 (ε, y)))
          (γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
            canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), 0)) (Pi.single a 1) *
          (deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε)) *
            deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
              canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), u)) 0 a) := by
      filter_upwards [c4_ev_an_tendsto hγ_3an ((continuousAt_id.prodMk (hw_pi.continuousAt.prodMk continuousAt_const)).tendsto),
        c4_ev_an_tendsto hG_an ((continuousAt_id.prodMk hγ_c_an.continuousAt).tendsto.mono_right (by rw [← hy0_eq]; exact le_rfl))]
        with ε hγ_ε hG_ε
      have hd1 : DifferentiableAt ℂ (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), u)) 0 :=
        (c4_comp hγ_ε (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
      have hd2 : DifferentiableAt ℂ (fun y => dens (ε, E4 (ε, y)))
          (γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
            canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), 0)) :=
        (c4_comp hG_ε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℂ) hd2.hasFDerivAt hd1.hasDerivAt
      have hch : deriv (fun u => Φ_l (ε, u)) 0 =
          fderiv ℂ (fun y => dens (ε, E4 (ε, y)))
            (γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
              canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), 0))
            (deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
              canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), u)) 0) :=
        hcomp.deriv
      rw [hch]
      have hsplit : deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), u)) 0 =
          ∑ a : Index, deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
            canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), u)) 0 a • Pi.single a 1 := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hsplit, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]; ring
    rw [c4_jt_congr jetCalc N hL_ev, c4_jt_congr jetCalc N hR_ev]
    have hDGL : ∀ a, AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => dens (ε, E4 (ε, y)))
        (toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε)))) (Pi.single a 1)) 0 := fun a =>
      c4_slice_curve (hDG a) htn_c_an (by rw [ht0])
    have hDGR : ∀ a, AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => dens (ε, E4 (ε, y)))
        (γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
          canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), 0)) (Pi.single a 1)) 0 := fun a =>
      c4_slice_curve (hDG a) hγ_c_an hy0_eq.symm
    have hvL : ∀ a, AnalyticAt ℂ (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε)) a) 0 :=
      fun a => c4_comp (htn_d_3an a) (analyticAt_id.prod (hw_pi.prod ht_an)) (Prod.ext rfl (Prod.ext rfl ht0))
    have hvR : ∀ a, AnalyticAt ℂ (fun ε => deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
        canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), u)) 0 a) 0 :=
      fun a => c4_comp (hγ_d_3an a) (analyticAt_id.prod (hw_pi.prod analyticAt_const)) rfl
    rw [c4_jt_sum jetCalc N Finset.univ _ fun a _ => (hDGL a).fun_mul (hvL a),
        c4_jt_sum jetCalc N Finset.univ _ fun a _ => (hDGR a).fun_mul (hds_t_an.fun_mul (hvR a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [c4_jt_mul jetCalc N (hDGL a) (hvL a), c4_jt_mul jetCalc N (hDGR a) (hds_t_an.fun_mul (hvR a)),
        c4_comp_congr compCong N (fun p : ℂ × MPt => fderiv ℂ (fun y => dens (p.1, E4 (p.1, y))) p.2 (Pi.single a 1))
          (fun ε => toNormal ε (R.lift.rayPoint ε l (w ε) (L.physicalHitTime ε l (w ε))))
          (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l (w ε)),
            canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l (w ε)), 0))
          y₀ (by rw [ht0]) (fun b => c4_proj_comp b htn_c_an) (fun b => c4_proj_comp b hγ_c_an)
          (hDG a) hPush_pos, hPush_vel a]
  -- Delegate CommRing/jet matrix factorization to opaque helper c4_frameChange_assemble
  have hρn_t_an : AnalyticAt ℂ (fun ε => Y ε (.density false) (normalizedPoint ε l (w ε) (L.physicalHitTime ε l (w ε)))) 0 :=
    c4_slice_curve hρn_2an ht_an ht0
  have hprod_d_ev : (fun ε => deriv (fun τ => Y ε (.density false) (normalizedPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε))) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (densityChange ε l (w ε)) (L.physicalHitTime ε l (w ε)) *
        sourceRayDensity R.lift ε l (w ε) (L.physicalHitTime ε l (w ε)) +
        densityChange ε l (w ε) (L.physicalHitTime ε l (w ε)) *
        deriv (sourceRayDensity R.lift ε l (w ε)) (L.physicalHitTime ε l (w ε)) := by
    filter_upwards [c4_ev_an_tendsto hdc_2an ((continuousAt_id.prodMk ht_an.continuousAt).tendsto.mono_right (by rw [ht0]; exact le_rfl)),
      c4_ev_an_tendsto hσ1_3an ((continuousAt_id.prodMk (hw_pi.continuousAt.prodMk ht_an.continuousAt)).tendsto.mono_right (by rw [ht0]; exact le_rfl)),
      hσ1_t_an.continuousAt.eventually_ne (by rw [ht0, hσ1_00]; exact one_ne_zero)] with ε hdc_ε hσ_ε hσne
    have hd1 : DifferentiableAt ℂ (densityChange ε l (w ε)) (L.physicalHitTime ε l (w ε)) :=
      (c4_comp hdc_ε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hd2 : DifferentiableAt ℂ (sourceRayDensity R.lift ε l (w ε)) (L.physicalHitTime ε l (w ε)) :=
      (c4_comp hσ_ε (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    have hfn : (fun τ => Y ε (.density false) (normalizedPoint ε l (w ε) τ)) =ᶠ[𝓝 (L.physicalHitTime ε l (w ε))]
        fun τ => densityChange ε l (w ε) τ * sourceRayDensity R.lift ε l (w ε) τ := by
      filter_upwards [hd2.continuousAt.eventually_ne hσne] with τ hτ
      show Y ε (.density false) (normalizedPoint ε l (w ε) τ) =
        (Y ε (.density false) (normalizedPoint ε l (w ε) τ) / L.density ε (L.rayPoint ε l (w ε) τ)) *
          sourceRayDensity R.lift ε l (w ε) τ
      rw [hLraw]; exact (div_mul_cancel₀ _ hτ).symm
    rw [hfn.deriv_eq]; exact (hd1.hasDerivAt.mul hd2.hasDerivAt).deriv
  have hroot_div_ev : (fun ε => ((rootUnit ε l (w ε) : ℂˣ) : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => Y ε (.density false) (normalizedPoint ε l (w ε) (L.physicalHitTime ε l (w ε))) /
        sourceRayDensity R.lift ε l (w ε) (L.physicalHitTime ε l (w ε)) :=
    hroot_unit_ev.mono fun ε hε => by dsimp only at hε ⊢; rw [hε]; simp only [densityChange, hLraw, sourceRayDensity]
  have hfc_eq : (fun ε => frameChange ε l (w ε)) = fun ε =>
      opticalJetChange (clockUnit ε l (w ε)) (rootUnit ε l (w ε))
        (deriv (densityChange ε l (w ε)) (L.physicalHitTime ε l (w ε))) *
        R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε) :=
    funext fun ε => by simp [frameChange, hLraw]
  refine ⟨hfc_an, hfc_det0, ?_⟩
  rw [hfc_eq]
  exact c4_frameChange_assemble jetCalc N
    (σ0 := fun ε => sourceRayDensity R.lift ε l (w ε) 0)
    (dσ0 := fun ε => deriv (sourceRayDensity R.lift ε l (w ε)) 0)
    (σt := fun ε => sourceRayDensity R.lift ε l (w ε) (L.physicalHitTime ε l (w ε)))
    (dσt := fun ε => deriv (sourceRayDensity R.lift ε l (w ε)) (L.physicalHitTime ε l (w ε)))
    (s2fn := fun ε => Y ε (.cauchy l 0) (storedZ ε l (w ε)))
    (ds2fn := fun ε => Y ε (.cauchy l 1) (storedZ ε l (w ε)))
    (αfn := fun ε => sourceReadoutAffineOffset R ε l (w ε) (L.physicalHitTime ε l (w ε)))
    (a_fn := fun ε => an20ChartUnit (Y ε) l (storedZ ε l (w ε)))
    (sl_fn := fun ε => L.affineSlope ε l (w ε))
    (Φ0 := fun ε => Φ_l (ε, 0)) (dΦ0 := fun ε => deriv (fun u => Φ_l (ε, u)) 0)
    (ds_t := fun ε => deriv (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l (w ε)) (L.physicalHitTime ε l (w ε)))
    (doff_t := fun ε => deriv (sourceReadoutAffineOffset R ε l (w ε)) (L.physicalHitTime ε l (w ε)))
    (ρn_t := fun ε => Y ε (.density false) (normalizedPoint ε l (w ε) (L.physicalHitTime ε l (w ε))))
    (dρn_t := fun ε => deriv (fun τ => Y ε (.density false) (normalizedPoint ε l (w ε) τ)) (L.physicalHitTime ε l (w ε)))
    (dc_t := fun ε => densityChange ε l (w ε) (L.physicalHitTime ε l (w ε)))
    (ddc_t := fun ε => deriv (densityChange ε l (w ε)) (L.physicalHitTime ε l (w ε)))
    (clk_u := fun ε => clockUnit ε l (w ε)) (rt_u := fun ε => rootUnit ε l (w ε))
    (Fmat := fun ε => R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε))
    hσ1_0_an hdσ1_0_an hσ1_t_an hdσ1_t_an hα_an hal_an hsl_an hΦ0_an hdΦ0_an hds_t_an hdoff_t_an
    hρn_t_an hdc_t_an hd_dc_t_an hF_an
    (by rw [hσ1_00]; exact one_ne_zero) (by rw [ht0, hσ1_00]; exact one_ne_zero)
    hal0_ne (by rw [hsl0]; exact c4_sign_ne l) hΦ_0_ne
    (hclk_an.congr (hclk_unit_ev.mono fun _ h => h.symm))
    hs2_eq_ev hds2_eq_ev (hclk_unit_ev.trans hdt_eq_ev) hds_t_ev hdoff_t
    hroot_unit_ev hroot_div_ev hρn_t_eq hdρn_t_eq hprod_d_ev hF_det
    (by
      have h1 := hF_col 0
      have e : (fun ε => ((R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε)).mulVec (finiteSourceState R.lift ε l (w ε))) 0) =
          fun ε => R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε) 0 0 * sourceRayDensity R.lift ε l (w ε) 0 +
            R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε) 0 1 * deriv (sourceRayDensity R.lift ε l (w ε)) 0 :=
        funext fun ε => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rwa [e] at h1)
    (by
      have h1 := hF_col 1
      have e : (fun ε => ((R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε)).mulVec (finiteSourceState R.lift ε l (w ε))) 1) =
          fun ε => R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε) 1 0 * sourceRayDensity R.lift ε l (w ε) 0 +
            R.lift.fundamental ε l (L.physicalHitTime ε l (w ε)) (w ε) 1 1 * deriv (sourceRayDensity R.lift ε l (w ε)) 0 :=
        funext fun ε => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rwa [e] at h1)
    (by
      filter_upwards [hσ1_0_an.continuousAt.eventually_ne (by rw [hσ1_00]; exact one_ne_zero),
        hσ1_t_an.continuousAt.eventually_ne (by rw [ht0, hσ1_00]; exact one_ne_zero)] with ε h1 h2
      unfold sourceReadoutAffineOffset generationAffineDisplacement
      exact (mul_div_cancel₀ _ (mul_ne_zero h1 h2)).symm)


private theorem c4_source_optical_factor
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ R_hit δ_sm R_sm rPt ρ_ray : ℝ}
    (hSrc : IsSourceStageReadout C R) (hAnSrc : IsAnalyticSourceReadout C R)
    (hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (hStrict : IsStrictSourceContactMultiplierV2 C R) (hSel : IsSourceSelectedTractor Λ C R)
    (hRρ : R_hit < ρ₀) (hρ₀rPt : ρ₀ ≤ rPt) (hrPtR : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hChart : ∀ l, C.chart l ⊆ k5Tube δ_sm R_sm)
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (hFields : ∀ l, ∀ y ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ‖ft2RayBase l y‖ + (2 * ρ_ray) * ‖ft2RayDir l y‖ < R_hit ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2 b) (0, y, t)) ∧
        R.lift.rayPoint 0 l y t = ft2RayPoint l y t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a' b') (0, y, t))
    (hOvData : ∀ i j, ∀ z ∈ C.overlap i j,
      R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < ρ_ray ∧ k5Transition i j z ∈ k5Tube δ_sm R_sm)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) (hC_chart_i : z ∈ C.chart i) :
    let w_j : ℂ → P9Pt := fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
    let c_src : ℂ → ℂ := fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z
    let s1i : JetAlgebra N := jetTrunc N (fun ε => sourceRayDensity R.lift ε i z 0)
    let s1ii : JetAlgebra N := jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z 0)⁻¹)
    let ds1i : JetAlgebra N := jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε i z) 0)
    let s1j : JetAlgebra N := jetTrunc N (fun ε => sourceRayDensity R.lift ε j (w_j ε) 0)
    let s1ji : JetAlgebra N := jetTrunc N (fun ε => (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹)
    let ds1j : JetAlgebra N := jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε j (w_j ε)) 0)
    let α_τ : JetAlgebra N := jetTrunc N (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z))
    (∀ a b : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceOpticalMatrix R.lift ε i j z a b) 0) ∧
    c4_jtMat N (fun ε => finiteSourceOpticalMatrix R.lift ε i j z) =
      !![s1j, 0; ds1j, s1ji] * !![1, α_τ; 0, jetTrunc N c_src] * !![s1ii, 0; -ds1i, s1i] := by
  intro w_j c_src s1i s1ii ds1i s1j s1ji ds1j α_τ
  have hOv := hOvData i j z hz
  have hFi := hFields i z (hChart i hC_chart_i)
  have hwj0_eq : w_j 0 = k5Transition i j z := hStrict.2.2 i j z hz
  have hFj := hFields j (w_j 0) (by rw [hwj0_eq]; exact hOv.2.2)
  have hwj_an : AnalyticAt ℂ w_j 0 := AnalyticAt.pi fun q => c4_slice_eps (hSrc.2.2.2.2 i j z hz q).1
  have hc_an : AnalyticAt ℂ c_src 0 := c4_slice_eps (hAnSrc.2.2.2.2.2.1 i j z hz).2.1
  have hτ_an : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 := (hAnSrc.2.2.2.2.2.1 i j z hz).1
  have hτ0_ball : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ_ray := mem_ball_zero_iff.mpr (by rw [hOv.1]; exact hOv.2.1)
  have hτ0_dom : R.lift.hitTime 0 i j z ∈ R.rayDomain i z := hFi.1 hτ0_ball
  have hrp_i0_R : ‖R.lift.rayPoint 0 i z 0‖ < R_hit := by
    rw [(hFi.2.2 0 (mem_ball_self hρray)).2.1]; simp only [ft2RayPoint, zero_smul, add_zero]
    have hnn : 0 ≤ (2 * ρ_ray) * ‖ft2RayDir i z‖ := by positivity
    linarith [hFi.2.1]
  have hrp_iτ_R : ‖R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)‖ < R_hit := by
    rw [(hFi.2.2 _ hτ0_ball).2.1]
    calc ‖ft2RayBase i z + R.lift.hitTime 0 i j z • ft2RayDir i z‖
        ≤ ‖ft2RayBase i z‖ + ‖R.lift.hitTime 0 i j z‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by
          linarith [mul_le_mul_of_nonneg_right (by linarith [mem_ball_zero_iff.mp hτ0_ball] : ‖R.lift.hitTime 0 i j z‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
      _ < R_hit := hFi.2.1
  obtain ⟨hDom_open, _, _, _, _, _, _, _, _, hSelRay⟩ := hSel i z hC_chart_i
  have hσi_0_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z 0) 0 :=
    c4_slice_eps (hSelRay 0 (hFi.1 (mem_ball_self hρray))).1
  have hσi_2an : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) (0, R.lift.hitTime 0 i j z) :=
    (hSelRay _ hτ0_dom).1
  have hσi_τ_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z)) 0 :=
    c4_slice_curve hσi_2an hτ_an rfl
  have hdσi_0_an : AnalyticAt ℂ (fun ε => deriv (sourceRayDensity R.lift ε i z) 0) 0 :=
    c4_slice_eps (jetCalc.2.1.2.1 (hSelRay 0 (hFi.1 (mem_ball_self hρray))).1)
  have hdσi_τ_an : AnalyticAt ℂ (fun ε => deriv (sourceRayDensity R.lift ε i z) (R.lift.hitTime ε i j z)) 0 :=
    c4_slice_curve (jetCalc.2.1.2.1 hσi_2an) hτ_an rfl
  have hσi00 : sourceRayDensity R.lift 0 i z 0 = 1 := hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans hrp_i0_R hRρ))
  have hσi0τ : sourceRayDensity R.lift 0 i z (R.lift.hitTime 0 i j z) = 1 := hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans hrp_iτ_R hRρ))
  have hF_2an : ∀ a b, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.fundamental v.1 i v.2 z a b) (0, R.lift.hitTime 0 i j z) :=
    (hSelRay _ hτ0_dom).2.1
  have hF_τ_an : ∀ a b, AnalyticAt ℂ (fun ε => R.lift.fundamental ε i (R.lift.hitTime ε i j z) z a b) 0 :=
    fun a b => c4_slice_curve (hF_2an a b) hτ_an rfl
  have hα_τ_an : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z)) 0 :=
    (hF_τ_an 0 1).fun_div (hσi_0_an.fun_mul hσi_τ_an) (by rw [hσi00, hσi0τ, mul_one]; exact one_ne_zero)
  have hM_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceOpticalMatrix R.lift ε i j z a b) 0 := fun a b => by
    have e : (fun ε => finiteSourceOpticalMatrix R.lift ε i j z a b) =
        fun ε => (if a = 0 then (1 : ℂ) else c_src ε) * R.lift.fundamental ε i (R.lift.hitTime ε i j z) z a b := by
      funext ε; unfold finiteSourceOpticalMatrix
      fin_cases a <;> fin_cases b <;> simp [c_src, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]; fin_cases a
    · exact analyticAt_const.fun_mul (hF_τ_an 0 b)
    · exact hc_an.fun_mul (hF_τ_an 1 b)
  -- Lift hSel to τ ε via c4_jt_comp_eq_1d
  have hdet_τ : jetTrunc N (fun ε => (R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).det) = 1 := by
    have hD_an : AnalyticAt ℂ (fun v : ℂ × ℂ => (R.lift.fundamental v.1 i v.2 z).det) (0, R.lift.hitTime 0 i j z) := by
      have e : (fun v : ℂ × ℂ => (R.lift.fundamental v.1 i v.2 z).det) = fun v =>
          R.lift.fundamental v.1 i v.2 z 0 0 * R.lift.fundamental v.1 i v.2 z 1 1 -
          R.lift.fundamental v.1 i v.2 z 0 1 * R.lift.fundamental v.1 i v.2 z 1 0 := funext fun _ => Matrix.det_fin_two _
      rw [e]; exact ((hF_2an 0 0).fun_mul (hF_2an 1 1)).fun_sub ((hF_2an 0 1).fun_mul (hF_2an 1 0))
    have hD_ev : ∀ᶠ t in 𝓝 (R.lift.hitTime 0 i j z),
        jetTrunc N (fun ε => (R.lift.fundamental ε i t z).det) = jetTrunc N (fun _ => (1 : ℂ)) :=
      Filter.eventually_of_mem (hDom_open.mem_nhds hτ0_dom) fun t ht =>
        (hSelRay t ht).2.2.2.1.trans (c4_jt_one jetCalc N).symm
    have h1 := c4_jt_comp_eq_1d jetCalc N
      (F := fun v : ℂ × ℂ => (R.lift.fundamental v.1 i v.2 z).det)
      (G := fun _ : ℂ × ℂ => (1 : ℂ)) hD_an (analyticAt_const (v := (1 : ℂ))) hτ_an hD_ev
    exact h1.trans (c4_jt_one jetCalc N)
  have hcol_τ : ∀ r' : Fin 2,
      jetTrunc N (fun ε => ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) r') =
      jetTrunc N (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε i z) (R.lift.hitTime ε i j z) r') := fun r' => by
    have hL_an : AnalyticAt ℂ (fun v : ℂ × ℂ => ((R.lift.fundamental v.1 i v.2 z).mulVec (finiteSourceState R.lift v.1 i z)) r')
        (0, R.lift.hitTime 0 i j z) := by
      have e : (fun v : ℂ × ℂ => ((R.lift.fundamental v.1 i v.2 z).mulVec (finiteSourceState R.lift v.1 i z)) r') =
          fun v => R.lift.fundamental v.1 i v.2 z r' 0 * sourceRayDensity R.lift v.1 i z 0 +
            R.lift.fundamental v.1 i v.2 z r' 1 * deriv (sourceRayDensity R.lift v.1 i z) 0 :=
        funext fun _ => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rw [e]; exact ((hF_2an r' 0).fun_mul (c4_comp hσi_0_an analyticAt_fst rfl)).fun_add ((hF_2an r' 1).fun_mul (c4_comp hdσi_0_an analyticAt_fst rfl))
    have hR_an : AnalyticAt ℂ (fun v : ℂ × ℂ => opticalCauchyJet (sourceRayDensity R.lift v.1 i z) v.2 r') (0, R.lift.hitTime 0 i j z) := by
      fin_cases r' <;> [exact hσi_2an; exact jetCalc.2.1.2.1 hσi_2an]
    have hC_ev : ∀ᶠ t in 𝓝 (R.lift.hitTime 0 i j z),
        jetTrunc N (fun ε => ((R.lift.fundamental ε i t z).mulVec (finiteSourceState R.lift ε i z)) r') =
          jetTrunc N (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε i z) t r') :=
      Filter.eventually_of_mem (hDom_open.mem_nhds hτ0_dom) fun t ht => (hSelRay t ht).2.2.2.2.1 r'
    exact c4_jt_comp_eq_1d jetCalc N
      (F := fun v : ℂ × ℂ => ((R.lift.fundamental v.1 i v.2 z).mulVec (finiteSourceState R.lift v.1 i z)) r')
      (G := fun v : ℂ × ℂ => opticalCauchyJet (sourceRayDensity R.lift v.1 i z) v.2 r')
      hL_an hR_an hτ_an hC_ev
  -- Optical defect = 0 gives s1_τ = s1j and c_src * ds1_τ = ds1j
  have hrp_j_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
    AnalyticAt.pi fun b => (hFj.2.2 0 (mem_ball_self hρray)).1 b
  have hrp_j0_R : ‖R.lift.rayPoint 0 j (w_j 0) 0‖ < R_hit := by
    rw [(hFj.2.2 0 (mem_ball_self hρray)).2.1]; simp only [ft2RayPoint, zero_smul, add_zero]
    have hnn : 0 ≤ (2 * ρ_ray) * ‖ft2RayDir j (w_j 0)‖ := mul_nonneg (by linarith) (norm_nonneg _); linarith [hFj.2.1]
  have hσj_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => sourceRayDensity R.lift v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
    c4_comp (hSrc.2.2.2.1 _ (mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_trans hrp_j0_R hRρ) (hρ₀rPt.trans hrPtR)))).1
      (analyticAt_fst.prod hrp_j_3an) rfl
  have hσj_0_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε j (w_j ε) 0) 0 :=
    c4_comp hσj_3an (analyticAt_id.prod (hwj_an.prod analyticAt_const)) rfl
  have hdσj_0_an : AnalyticAt ℂ (fun ε => deriv (sourceRayDensity R.lift ε j (w_j ε)) 0) 0 := by
    let G : (ℂ × P9Pt) × ℂ → ℂ := fun p => sourceRayDensity R.lift p.1.1 j p.1.2 p.2
    have hG : AnalyticAt ℂ G ((0, w_j 0), 0) :=
      c4_comp hσj_3an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    exact c4_comp (jetCalc.2.1.2.1 hG) ((analyticAt_id.prod hwj_an).prod analyticAt_const) rfl
  have hdef0 : s1j = jetTrunc N (fun ε => sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z)) := by
    have h0 := hRawOpt.2.2 i j z hz 0
    have e : (fun ε => finiteSourceOpticalDefect R.lift ε i j z 0) =
        fun ε => sourceRayDensity R.lift ε j (w_j ε) 0 -
          ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) 0 := by
      funext ε; unfold finiteSourceOpticalDefect finiteSourceOpticalMatrix
      rw [← Matrix.mulVec_mulVec]
      change sourceRayDensity R.lift ε j (w_j ε) 0 -
        ((!![(1 : ℂ), 0; 0, c_src ε]).mulVec ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z))) 0 = _
      congr 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hR0_an : AnalyticAt ℂ (fun ε => ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) 0) 0 := by
      have e2 : (fun ε => ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) 0) =
          fun ε => R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 0 0 * sourceRayDensity R.lift ε i z 0 +
            R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 0 1 * deriv (sourceRayDensity R.lift ε i z) 0 :=
        funext fun _ => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rw [e2]; exact ((hF_τ_an 0 0).fun_mul hσi_0_an).fun_add ((hF_τ_an 0 1).fun_mul hdσi_0_an)
    rw [e, c4_jt_sub jetCalc N hσj_0_an hR0_an] at h0
    exact (sub_eq_zero.mp h0).trans (hcol_τ 0)
  have hdef1 : ds1j = jetTrunc N c_src * jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε i z) (R.lift.hitTime ε i j z)) := by
    have h1 := hRawOpt.2.2 i j z hz 1
    have e : (fun ε => finiteSourceOpticalDefect R.lift ε i j z 1) =
        fun ε => deriv (sourceRayDensity R.lift ε j (w_j ε)) 0 -
          c_src ε * ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) 1 := by
      funext ε; unfold finiteSourceOpticalDefect finiteSourceOpticalMatrix
      rw [← Matrix.mulVec_mulVec]
      change deriv (sourceRayDensity R.lift ε j (w_j ε)) 0 -
        ((!![(1 : ℂ), 0; 0, c_src ε]).mulVec ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z))) 1 = _
      congr 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hR1_an : AnalyticAt ℂ (fun ε => ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) 1) 0 := by
      have e2 : (fun ε => ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) 1) =
          fun ε => R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 1 0 * sourceRayDensity R.lift ε i z 0 +
            R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 1 1 * deriv (sourceRayDensity R.lift ε i z) 0 :=
        funext fun _ => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rw [e2]; exact ((hF_τ_an 1 0).fun_mul hσi_0_an).fun_add ((hF_τ_an 1 1).fun_mul hdσi_0_an)
    rw [e, c4_jt_sub jetCalc N hdσj_0_an (hc_an.fun_mul hR1_an), c4_jt_mul jetCalc N hc_an hR1_an] at h1
    exact (sub_eq_zero.mp h1).trans (congrArg (jetTrunc N c_src * ·) (hcol_τ 1))
  -- Apply c4_mat_of_col0_entry01_det to F_τ, then left-multiply by diag(1, c_src)
  have hs1i_inv := c4_jt_inv_mul jetCalc N hσi_0_an (by rw [hσi00]; exact one_ne_zero)
  have hs1j_inv := c4_jt_inv_mul jetCalc N hσj_0_an (by rw [show sourceRayDensity R.lift 0 j (w_j 0) 0 = 1 from hFlat0 _ (mem_ball_zero_iff.mpr (lt_trans hrp_j0_R hRρ))]; exact one_ne_zero)
  set ds1_τ : JetAlgebra N := jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε i z) (R.lift.hitTime ε i j z))
  have hF_fac : c4_jtMat N (fun ε => R.lift.fundamental ε i (R.lift.hitTime ε i j z) z) =
      !![s1j, s1j * α_τ; ds1_τ, ds1_τ * α_τ + s1ji] * !![s1ii, 0; -ds1i, s1i] := by
    apply c4_mat_of_col0_entry01_det _ s1i s1ii ds1i s1j s1ji ds1_τ α_τ hs1i_inv.2 hs1j_inv.2
    · have h1 := hdet_τ
      have e : (fun ε => (R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).det) = fun ε =>
          R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 0 0 * R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 1 1 -
          R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 0 1 * R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 1 0 :=
        funext fun _ => Matrix.det_fin_two _
      rw [e, c4_jt_sub jetCalc N ((hF_τ_an 0 0).fun_mul (hF_τ_an 1 1)) ((hF_τ_an 0 1).fun_mul (hF_τ_an 1 0)),
          c4_jt_mul jetCalc N (hF_τ_an 0 0) (hF_τ_an 1 1), c4_jt_mul jetCalc N (hF_τ_an 0 1) (hF_τ_an 1 0)] at h1
      exact h1
    · have h1 := (hcol_τ 0).trans hdef0.symm
      have e : (fun ε => ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) 0) =
          fun ε => R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 0 0 * sourceRayDensity R.lift ε i z 0 +
            R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 0 1 * deriv (sourceRayDensity R.lift ε i z) 0 :=
        funext fun _ => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rw [e, c4_jt_add jetCalc N ((hF_τ_an 0 0).fun_mul hσi_0_an) ((hF_τ_an 0 1).fun_mul hdσi_0_an),
          c4_jt_mul jetCalc N (hF_τ_an 0 0) hσi_0_an, c4_jt_mul jetCalc N (hF_τ_an 0 1) hdσi_0_an] at h1
      exact h1
    · have h1 := hcol_τ 1
      have e : (fun ε => ((R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec (finiteSourceState R.lift ε i z)) 1) =
          fun ε => R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 1 0 * sourceRayDensity R.lift ε i z 0 +
            R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 1 1 * deriv (sourceRayDensity R.lift ε i z) 0 :=
        funext fun _ => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rw [e, c4_jt_add jetCalc N ((hF_τ_an 1 0).fun_mul hσi_0_an) ((hF_τ_an 1 1).fun_mul hdσi_0_an),
          c4_jt_mul jetCalc N (hF_τ_an 1 0) hσi_0_an, c4_jt_mul jetCalc N (hF_τ_an 1 1) hdσi_0_an] at h1
      exact h1
    · have h01_ev : (fun ε => R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 0 1) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => (sourceRayDensity R.lift ε i z 0 * sourceRayDensity R.lift ε i z (R.lift.hitTime ε i j z)) *
            sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z) := by
        filter_upwards [hσi_0_an.continuousAt.eventually_ne (by rw [hσi00]; exact one_ne_zero),
          hσi_τ_an.continuousAt.eventually_ne (by rw [hσi0τ]; exact one_ne_zero)] with ε h1 h2
        unfold sourceReadoutAffineOffset generationAffineDisplacement; exact (mul_div_cancel₀ _ (mul_ne_zero h1 h2)).symm
      change jetTrunc N (fun ε => R.lift.fundamental ε i (R.lift.hitTime ε i j z) z 0 1) = s1i * s1j * α_τ
      rw [c4_jt_congr jetCalc N h01_ev, c4_jt_mul jetCalc N (hσi_0_an.fun_mul hσi_τ_an) hα_τ_an,
          c4_jt_mul jetCalc N hσi_0_an hσi_τ_an, ← hdef0]
  refine ⟨hM_an, ?_⟩
  have hdiag_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun ε => (!![(1 : ℂ), 0; 0, c_src ε] : Matrix (Fin 2) (Fin 2) ℂ) a b) 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> [exact analyticAt_const; exact analyticAt_const; exact analyticAt_const; exact hc_an]
  have hdiag_jt : c4_jtMat N (fun ε => (!![(1 : ℂ), 0; 0, c_src ε] : Matrix (Fin 2) (Fin 2) ℂ)) = !![1, 0; 0, jetTrunc N c_src] := by
    ext a b; fin_cases a <;> fin_cases b
    · exact c4_jt_one jetCalc N
    · exact c4_jt_zero jetCalc N
    · exact c4_jt_zero jetCalc N
    · rfl
  have hM_mul : (fun ε => finiteSourceOpticalMatrix R.lift ε i j z) =
      fun ε => !![(1 : ℂ), 0; 0, c_src ε] * R.lift.fundamental ε i (R.lift.hitTime ε i j z) z :=
    funext fun ε => by unfold finiteSourceOpticalMatrix; rfl
  rw [hM_mul, c4_jtMat_mul jetCalc N hdiag_an hF_τ_an, hdiag_jt, hF_fac, ← Matrix.mul_assoc]
  congr 1
  ext a b; fin_cases a <;> fin_cases b
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hdef1]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hdef1]; ring



private theorem c4_source_vel_eq_i
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout} {ρ_ray : ℝ}
    (hAnSrc : IsAnalyticSourceReadout C R)
    (hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) (hz_ch : z ∈ C.chart i)
    (hFi1 : ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hτ_an : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0)
    (hτ0_ball : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ_ray)
    (hGi_an : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2)
      (0, R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z), ![z 2, z 4]))
    (hAux_an : ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => R.lift.auxMetric v.1 v.2 a b)
      (0, R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)))
    (hrp_i_2an : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, R.lift.hitTime 0 i j z))
    (v : MPt) :
    jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)))
      (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) v) =
      jetTrunc N (fun ε => fderiv ℂ (fun x => R.lift.graph ε i x ![z 2, z 4])
        (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) := by
  set q₀ : K5Dir := ![z 2, z 4]
  have hL_an : AnalyticAt ℂ (fun p : ℂ × ℂ => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2))
      (deriv (R.lift.rayPoint p.1 i z) p.2) v) (0, R.lift.hitTime 0 i j z) := by
    have e : (fun p : ℂ × ℂ => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2)) (deriv (R.lift.rayPoint p.1 i z) p.2) v) =
        fun p => ∑ a : Index, ∑ b : Index, R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2) a b *
          (deriv (R.lift.rayPoint p.1 i z) p.2 a * v b) := funext fun _ => by
      unfold metricPair Matrix.mulVec dotProduct; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    refine Finset.analyticAt_fun_sum Finset.univ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
    have hA := c4_comp (hAux_an a b) (analyticAt_fst.prod hrp_i_2an) rfl
    have hV : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R.lift.rayPoint p.1 i z) p.2 a) (0, R.lift.hitTime 0 i j z) := by
      refine (jetCalc.2.1.2.1 (c4_proj_comp a hrp_i_2an)).congr ?_
      filter_upwards [hrp_i_2an.eventually_analyticAt] with p hp
      have hd : DifferentiableAt ℂ (R.lift.rayPoint p.1 i z) p.2 := (c4_comp hp (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt p.2 hd.hasDerivAt).deriv
    exact hA.fun_mul (hV.fun_mul analyticAt_const)
  have hDGi_an : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun x => R.lift.graph p.1 i x q₀) p.2 v)
      (0, R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)) :=
    c4_partial_snd_analyticAt (c4_comp hGi_an (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl) v
  have hR_an : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ (fun x => R.lift.graph p.1 i x q₀) (R.lift.rayPoint p.1 i z p.2) v)
      (0, R.lift.hitTime 0 i j z) :=
    c4_comp hDGi_an (analyticAt_fst.prod hrp_i_2an) rfl
  refine c4_jt_comp_eq_1d jetCalc N
    (F := fun p : ℂ × ℂ => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2)) (deriv (R.lift.rayPoint p.1 i z) p.2) v)
    (G := fun p : ℂ × ℂ => fderiv ℂ (fun x => R.lift.graph p.1 i x q₀) (R.lift.rayPoint p.1 i z p.2) v)
    hL_an hR_an hτ_an ?_
  have hball_nhds : ∀ᶠ t in 𝓝 (R.lift.hitTime 0 i j z), t ∈ ball (0 : ℂ) ρ_ray ∧
      AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => R.lift.graph u.1 i u.2.1 u.2.2) (0, R.lift.rayPoint 0 i z t, q₀) := by
    have hcont : ContinuousAt (fun t : ℂ => ((0 : ℂ), R.lift.rayPoint 0 i z t, q₀)) (R.lift.hitTime 0 i j z) :=
      continuousAt_const.prodMk ((c4_comp hrp_i_2an (analyticAt_const.prod analyticAt_id) rfl).continuousAt.prodMk continuousAt_const)
    exact Filter.inter_mem (isOpen_ball.mem_nhds hτ0_ball) (hcont.eventually hGi_an.eventually_analyticAt)
  filter_upwards [hball_nhds] with t ⟨htb, hGt⟩
  have htd : t ∈ R.rayDomain i z := hFi1 htb
  have hinc := (hRawOpt.1.2.2.2.2.2 i j z hz).2.2.1 t htd
  have hray := (hRawOpt.1.2.2.2.2.2 i j z hz).2.2.2.1 t htd v
  have hrd_an := (hAnSrc.2.2.2.1 i z (Or.inl hz_ch) t htd).2.1
  have hq_congr : ∀ s : Fin 2, jetTrunc N (fun ε => (![(R.lift.rayDir ε i z t).1, (R.lift.rayDir ε i z t).2] : K5Dir) s) =
      jetTrunc N (fun _ => q₀ s) := fun s => by fin_cases s <;> [simpa [k5Jet1, q₀] using hinc 2; simpa [k5Jet1, q₀] using hinc 4]
  have hq_0 : (![(R.lift.rayDir 0 i z t).1, (R.lift.rayDir 0 i z t).2] : K5Dir) = q₀ :=
    funext fun s => c4_jt_eval_zero jetCalc N (hq_congr s)
  let G : (ℂ × K5Dir) × MPt → ℂ := fun u => R.lift.graph u.1.1 i u.2 u.1.2
  have hG : AnalyticAt ℂ G ((0, q₀), R.lift.rayPoint 0 i z t) :=
    c4_comp hGt ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))) rfl
  have hrp_eps : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z t) 0 :=
    AnalyticAt.pi fun b => c4_slice_eps ((hAnSrc.2.2.2.1 i z (Or.inl hz_ch) t htd).1 b)
  have hF_q : AnalyticAt ℂ (fun u : ℂ × K5Dir => fderiv ℂ (fun x => R.lift.graph u.1 i x u.2) (R.lift.rayPoint u.1 i z t) v) (0, q₀) :=
    c4_comp (c4_partial_snd_analyticAt hG v) (analyticAt_id.prod (c4_comp hrp_eps analyticAt_fst rfl)) rfl
  exact hray.trans (c4_comp_congr compCong N
    (fun u : ℂ × K5Dir => fderiv ℂ (fun x => R.lift.graph u.1 i x u.2) (R.lift.rayPoint u.1 i z t) v)
    (fun ε => ![(R.lift.rayDir ε i z t).1, (R.lift.rayDir ε i z t).2])
    (fun _ => q₀) q₀ hq_0
    (fun s => by fin_cases s <;> [exact c4_slice_eps (analyticAt_fst.comp hrd_an); exact c4_slice_eps (analyticAt_snd.comp hrd_an)])
    (fun _ => analyticAt_const) hF_q hq_congr)

private theorem c4_source_vel_eq_j
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    (hC : IsFiniteContactStage C) (hAnSrc : IsAnalyticSourceReadout C R)
    (hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (hSel : IsSourceSelectedTractor Λ C R)
    {i j : K5Chart} {z : P9Pt} {w_j : ℂ → P9Pt}
    (hwj0_ov : w_j 0 ∈ C.overlap j i)
    (hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0)
    (hy0_eq_xj0 : R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z) = R.lift.rayPoint 0 j (w_j 0) 0)
    (hGj_an : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 j v.2.1 v.2.2)
      (0, R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z), ![w_j 0 2, w_j 0 4]))
    (hAux_an : ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => R.lift.auxMetric v.1 v.2 a b)
      (0, R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)))
    (hrp_j_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2) (0, w_j 0, 0))
    (hvj_2an : ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt => deriv (R.lift.rayPoint v.1 j v.2) 0 b) (0, w_j 0))
    (v : MPt) :
    jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε j (w_j ε) 0))
      (deriv (R.lift.rayPoint ε j (w_j ε)) 0) v) =
      jetTrunc N (fun ε => fderiv ℂ (fun x => R.lift.graph ε j x ![w_j ε 2, w_j ε 4])
        (R.lift.rayPoint ε j (w_j ε) 0) v) := by
  have hL_an : AnalyticAt ℂ (fun p : ℂ × P9Pt => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 j p.2 0))
      (deriv (R.lift.rayPoint p.1 j p.2) 0) v) (0, w_j 0) := by
    have e : (fun p : ℂ × P9Pt => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 j p.2 0)) (deriv (R.lift.rayPoint p.1 j p.2) 0) v) =
        fun p => ∑ a : Index, ∑ b : Index, R.lift.auxMetric p.1 (R.lift.rayPoint p.1 j p.2 0) a b *
          (deriv (R.lift.rayPoint p.1 j p.2) 0 a * v b) := funext fun _ => by
      unfold metricPair Matrix.mulVec dotProduct; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    refine Finset.analyticAt_fun_sum Finset.univ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
    have hrp0 : AnalyticAt ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 j p.2 0) (0, w_j 0) :=
      hrp_j_3an.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.prod (analyticAt_const (v := (0 : ℂ))))) rfl
    have hA := c4_comp (hAux_an a b) (analyticAt_fst.prod hrp0) (Prod.ext rfl hy0_eq_xj0.symm)
    exact hA.fun_mul ((hvj_2an a).fun_mul analyticAt_const)
  let Gj : (ℂ × K5Dir) × MPt → ℂ := fun u => R.lift.graph u.1.1 j u.2 u.1.2
  have hGj : AnalyticAt ℂ Gj ((0, ![w_j 0 2, w_j 0 4]), R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)) :=
    c4_comp hGj_an ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))) rfl
  have hDGj_an := c4_partial_snd_analyticAt hGj v
  have hq_2an : AnalyticAt ℂ (fun p : ℂ × P9Pt => (![p.2 2, p.2 4] : K5Dir)) (0, w_j 0) :=
    AnalyticAt.pi fun s => by fin_cases s <;> [exact c4_proj_comp (2 : Fin 5) analyticAt_snd; exact c4_proj_comp (4 : Fin 5) analyticAt_snd]
  have hrp0_2an : AnalyticAt ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 j p.2 0) (0, w_j 0) :=
    hrp_j_3an.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.prod (analyticAt_const (v := (0 : ℂ))))) rfl
  have hR_an : AnalyticAt ℂ (fun p : ℂ × P9Pt => fderiv ℂ (fun x => R.lift.graph p.1 j x ![p.2 2, p.2 4])
      (R.lift.rayPoint p.1 j p.2 0) v) (0, w_j 0) :=
    c4_comp hDGj_an ((analyticAt_fst.prod hq_2an).prod hrp0_2an) (Prod.ext rfl hy0_eq_xj0.symm)
  refine c4_comp_congr_fg compCong N
    (fun p : ℂ × P9Pt => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 j p.2 0)) (deriv (R.lift.rayPoint p.1 j p.2) 0) v)
    (fun p : ℂ × P9Pt => fderiv ℂ (fun x => R.lift.graph p.1 j x ![p.2 2, p.2 4]) (R.lift.rayPoint p.1 j p.2 0) v)
    w_j (w_j 0) rfl hwj_an hL_an hR_an ?_
  have hcont : ContinuousAt (fun y : P9Pt => ((0 : ℂ), R.lift.rayPoint 0 j y 0, (![y 2, y 4] : K5Dir))) (w_j 0) :=
    continuousAt_const.prodMk ((c4_comp hrp0_2an (analyticAt_const.prod analyticAt_id) rfl).continuousAt.prodMk
      (c4_comp hq_2an (analyticAt_const.prod analyticAt_id) rfl).continuousAt)
  filter_upwards [(hC.2.1 j i).1.mem_nhds hwj0_ov,
    hcont.eventually (by dsimp only; rw [← hy0_eq_xj0]; exact hGj_an.eventually_analyticAt)] with y hy_ov hGy
  have hy_ch : y ∈ C.chart j := (hC.2.1 j i).2 hy_ov
  have hy_jj : y ∈ C.overlap j j := by rw [(hC.2.2.1 j).1]; exact hy_ch
  have h0_dom : (0 : ℂ) ∈ R.rayDomain j y := (hSel j y hy_ch).2.2.1
  have hinc := (hRawOpt.1.2.2.2.2.2 j j y hy_jj).2.2.1 0 h0_dom
  have hray := (hRawOpt.1.2.2.2.2.2 j j y hy_jj).2.2.2.1 0 h0_dom v
  have hrd_an := (hAnSrc.2.2.2.1 j y (Or.inl hy_ch) 0 h0_dom).2.1
  have hq_congr : ∀ s : Fin 2, jetTrunc N (fun ε => (![(R.lift.rayDir ε j y 0).1, (R.lift.rayDir ε j y 0).2] : K5Dir) s) =
      jetTrunc N (fun _ => (![y 2, y 4] : K5Dir) s) := fun s => by fin_cases s <;> [simpa [k5Jet1] using hinc 2; simpa [k5Jet1] using hinc 4]
  have hq_0 : (![(R.lift.rayDir 0 j y 0).1, (R.lift.rayDir 0 j y 0).2] : K5Dir) = ![y 2, y 4] :=
    funext fun s => c4_jt_eval_zero jetCalc N (hq_congr s)
  let Gy : (ℂ × K5Dir) × MPt → ℂ := fun u => R.lift.graph u.1.1 j u.2 u.1.2
  have hGy' : AnalyticAt ℂ Gy ((0, ![y 2, y 4]), R.lift.rayPoint 0 j y 0) :=
    hGy.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))) rfl
  have hrp_eps : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε j y 0) 0 :=
    AnalyticAt.pi fun b => c4_slice_eps ((hAnSrc.2.2.2.1 j y (Or.inl hy_ch) 0 h0_dom).1 b)
  have hF_q : AnalyticAt ℂ (fun u : ℂ × K5Dir => fderiv ℂ (fun x => R.lift.graph u.1 j x u.2) (R.lift.rayPoint u.1 j y 0) v) (0, ![y 2, y 4]) :=
    c4_comp (c4_partial_snd_analyticAt hGy' v) (analyticAt_id.prod (c4_comp hrp_eps analyticAt_fst rfl)) rfl
  exact hray.trans (c4_comp_congr compCong N
    (fun u : ℂ × K5Dir => fderiv ℂ (fun x => R.lift.graph u.1 j x u.2) (R.lift.rayPoint u.1 j y 0) v)
    (fun ε => ![(R.lift.rayDir ε j y 0).1, (R.lift.rayDir ε j y 0).2])
    (fun _ => ![y 2, y 4]) ![y 2, y 4] hq_0
    (fun s => by fin_cases s <;> [exact c4_slice_eps (analyticAt_fst.comp hrd_an); exact c4_slice_eps (analyticAt_snd.comp hrd_an)])
    (fun _ => analyticAt_const) hF_q hq_congr)

private theorem c4_source_graph_ratio_pull
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} (φ_fn : ℂ → P9Pt → P9Pt) (c_fn : ℂ → P9Pt → ℂ) (J_fn : ℂ → P9Pt) (z : P9Pt)
    (hc_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => c_fn v.1 v.2) (0, z))
    (hc_an : AnalyticAt ℂ (fun ε => c_fn ε z) 0)
    (hφ_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => φ_fn v.1 v.2) (0, z))
    (hJ_an : ∀ d : Fin 5, AnalyticAt ℂ (fun ε => J_fn ε d) 0)
    (hJ_eq : ∀ d : Fin 5, jetTrunc N (fun ε => J_fn ε d) = jetTrunc N (fun _ => z d))
    (hJ0 : J_fn 0 = z)
    (m : Fin 5)
    (hPull_ev : ∀ᶠ w in 𝓝 z,
      jetTrunc N (fun ε => k5Alpha (φ_fn ε w) (fderiv ℂ (φ_fn ε) w (Pi.single m 1))) =
        jetTrunc N (fun ε => c_fn ε w * k5Alpha w (Pi.single m 1))) :
    AnalyticAt ℂ (fun ε => k5Alpha (φ_fn ε (J_fn ε)) (fderiv ℂ (φ_fn ε) (J_fn ε) (Pi.single m 1))) 0 ∧
    AnalyticAt ℂ (fun ε => c_fn ε z * k5Alpha (J_fn ε) (Pi.single m 1)) 0 ∧
    jetTrunc N (fun ε => k5Alpha (φ_fn ε (J_fn ε)) (fderiv ℂ (φ_fn ε) (J_fn ε) (Pi.single m 1))) =
      jetTrunc N (fun ε => c_fn ε z * k5Alpha (J_fn ε) (Pi.single m 1)) := by
  have hDφ_m := c4_partial_snd_analyticAt hφ_2an (Pi.single m 1)
  have hAL : AnalyticAt ℂ (fun p : ℂ × P9Pt => k5Alpha (φ_fn p.1 p.2) (fderiv ℂ (φ_fn p.1) p.2 (Pi.single m 1))) (0, z) := by
    unfold k5Alpha
    exact ((c4_proj_comp (0 : Fin 5) hDφ_m).fun_add ((c4_proj_comp (2 : Fin 5) hφ_2an).fun_mul (c4_proj_comp (1 : Fin 5) hDφ_m))).fun_add
      ((c4_proj_comp (3 : Fin 5) hφ_2an).fun_mul (c4_proj_comp (4 : Fin 5) hDφ_m))
  have hk_2 : AnalyticAt ℂ (fun p : ℂ × P9Pt => k5Alpha p.2 (Pi.single m 1)) (0, z) := by
    unfold k5Alpha
    exact (analyticAt_const.fun_add ((c4_proj_comp (2 : Fin 5) analyticAt_snd).fun_mul analyticAt_const)).fun_add
      ((c4_proj_comp (3 : Fin 5) analyticAt_snd).fun_mul analyticAt_const)
  have hAR : AnalyticAt ℂ (fun p : ℂ × P9Pt => c_fn p.1 p.2 * k5Alpha p.2 (Pi.single m 1)) (0, z) := hc_2an.fun_mul hk_2
  have hJpi : AnalyticAt ℂ J_fn 0 := AnalyticAt.pi hJ_an
  have hAL_c := c4_slice_curve hAL hJpi hJ0
  have hk_an := c4_slice_curve hk_2 hJpi hJ0
  have hc_c := c4_slice_curve hc_2an hJpi hJ0
  refine ⟨hAL_c, hc_an.fun_mul hk_an, ?_⟩
  have h1 := c4_comp_congr_fg compCong N
    (fun p : ℂ × P9Pt => k5Alpha (φ_fn p.1 p.2) (fderiv ℂ (φ_fn p.1) p.2 (Pi.single m 1)))
    (fun p : ℂ × P9Pt => c_fn p.1 p.2 * k5Alpha p.2 (Pi.single m 1))
    J_fn z hJ0 hJ_an hAL hAR hPull_ev
  have h2 := c4_comp_congr compCong N
    (fun p : ℂ × P9Pt => c_fn p.1 p.2) J_fn (fun _ => z) z hJ0 hJ_an (fun _ => analyticAt_const) hc_2an hJ_eq
  rw [h1, c4_jt_mul jetCalc N hc_c hk_an, h2, ← c4_jt_mul jetCalc N hc_an hk_an]

private theorem c4_source_graph_ratio_lhs
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    (hC : IsFiniteContactStage C)
    (hStrict : IsStrictSourceContactMultiplierV2 C R)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j)
    {y_star : ℂ → MPt} {q₀ : K5Dir}
    (hc_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with | (_, _, _, _, c, _, _, _, _, _, _) => c i j v.2) (0, z))
    (hc_an : AnalyticAt ℂ (fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) 0)
    (hφ_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j v.2) (0, z))
    (hy_an : ∀ b : Index, AnalyticAt ℂ (fun ε => y_star ε b) 0)
    (hGi_an : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2) (0, y_star 0, q₀))
    (hJi_2an : AnalyticAt ℂ (fun p : ℂ × MPt => k5Jet1 (R.lift.graph p.1 i p.2) q₀) (0, y_star 0))
    (hJi_at_y : ∀ m : Fin 5, jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε i (y_star ε)) q₀ m) = jetTrunc N (fun _ => z m))
    (hJi0 : k5Jet1 (R.lift.graph 0 i (y_star 0)) q₀ = z)
    (v : MPt) :
    let J_i : ℂ × MPt → P9Pt := fun p => k5Jet1 (R.lift.graph p.1 i p.2) q₀
    let Φ_i : ℂ × MPt → P9Pt := fun p => match R.lift.raw p.1 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j (J_i p)
    jetTrunc N (fun ε => k5Alpha (Φ_i (ε, y_star ε)) (fderiv ℂ (fun x => Φ_i (ε, x)) (y_star ε) v)) =
      jetTrunc N (fun ε => (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) *
        fderiv ℂ (fun x => R.lift.graph ε i x q₀) (y_star ε) v) := by
  intro J_i Φ_i
  have hDJi_an : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v m) 0 := fun m => by
    have h1 := c4_slice_curve (c4_partial_snd_analyticAt (c4_proj_comp m hJi_2an) v) (AnalyticAt.pi hy_an) rfl
    refine h1.congr ?_
    filter_upwards [c4_ev_an_tendsto hJi_2an (continuousAt_id.prodMk (AnalyticAt.pi hy_an).continuousAt).tendsto] with ε hε
    have hd := (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasFDerivAt
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L v) ((ContinuousLinearMap.proj m).hasFDerivAt.comp _ hd).fderiv
  have hch_ev : (fun ε => k5Alpha (Φ_i (ε, y_star ε)) (fderiv ℂ (fun x => Φ_i (ε, x)) (y_star ε) v)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ m : Fin 5, fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v m *
        k5Alpha (Φ_i (ε, y_star ε)) (fderiv ℂ (fun w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w)
          (J_i (ε, y_star ε)) (Pi.single m 1)) := by
    filter_upwards [c4_ev_an_tendsto hJi_2an (continuousAt_id.prodMk (AnalyticAt.pi hy_an).continuousAt).tendsto,
      c4_ev_an_tendsto hφ_2an
        ((continuousAt_id.prodMk (c4_slice_curve hJi_2an (AnalyticAt.pi hy_an) rfl).continuousAt).tendsto.mono_right (by rw [hJi0]; exact le_rfl))]
      with ε hJε hφε
    have hdJ : DifferentiableAt ℂ (fun x => J_i (ε, x)) (y_star ε) := (c4_comp hJε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hdφ : DifferentiableAt ℂ (fun w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w) (J_i (ε, y_star ε)) :=
      (c4_comp hφε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hcomp := (hdφ.hasFDerivAt.comp (y_star ε) hdJ.hasFDerivAt).fderiv
    have hfd : fderiv ℂ (fun x => Φ_i (ε, x)) (y_star ε) v =
        fderiv ℂ (fun w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w) (J_i (ε, y_star ε))
          (fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v) := congrArg (fun L : MPt →L[ℂ] P9Pt => L v) hcomp
    rw [hfd]
    have hsplit : fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v =
        ∑ m : Fin 5, fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v m • Pi.single m 1 := by
      funext d; simp [Finset.sum_apply, Pi.single_apply]
    have hlin : ∀ u : P9Pt, k5Alpha (Φ_i (ε, y_star ε)) u = k5AlphaCLM (Φ_i (ε, y_star ε)) u := fun _ => rfl
    conv_lhs => rw [hlin, hsplit, map_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul, smul_eq_mul]; rfl
  have hJi_c : ∀ d : Fin 5, AnalyticAt ℂ (fun ε => J_i (ε, y_star ε) d) 0 := fun d => by
    have h := c4_slice_curve (c4_proj_comp d hJi_2an) (AnalyticAt.pi hy_an) rfl
    exact h
  have hp := fun m => c4_source_graph_ratio_pull jetCalc compCong
    (fun ε w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w)
    (fun ε w => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j w)
    (fun ε => J_i (ε, y_star ε)) z hc_2an hc_an hφ_2an hJi_c hJi_at_y hJi0 m
    (Filter.eventually_of_mem ((hC.2.1 i j).1.mem_nhds hz) fun w hw => hStrict.1.2.1 i j w hw (Pi.single m 1))
  rw [c4_jt_congr jetCalc N hch_ev, c4_jt_sum jetCalc N Finset.univ _ fun m _ => (hDJi_an m).fun_mul (hp m).1]
  have hsum_eq : ∑ m : Fin 5, jetTrunc N (fun ε => fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v m *
        k5Alpha (Φ_i (ε, y_star ε)) (fderiv ℂ (fun w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w)
          (J_i (ε, y_star ε)) (Pi.single m 1))) =
      jetTrunc N (fun ε => ∑ m : Fin 5, fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v m *
        ((match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) * k5Alpha (J_i (ε, y_star ε)) (Pi.single m 1))) := by
    rw [c4_jt_sum jetCalc N Finset.univ _ fun m _ => (hDJi_an m).fun_mul (hp m).2.1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [c4_jt_mul jetCalc N (hDJi_an m) (hp m).1, c4_jt_mul jetCalc N (hDJi_an m) (hp m).2.1, (hp m).2.2]
  rw [hsum_eq]
  refine c4_jt_congr jetCalc N ?_
  filter_upwards [c4_ev_an_tendsto hGi_an
    (continuousAt_id.prodMk ((AnalyticAt.pi hy_an).continuousAt.prodMk continuousAt_const)).tendsto] with ε hGε
  have hsplit : fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v =
      ∑ m : Fin 5, fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v m • Pi.single m 1 := by
    funext d; simp [Finset.sum_apply, Pi.single_apply]
  have hfact : ∑ m : Fin 5, fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v m *
        ((match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) * k5Alpha (J_i (ε, y_star ε)) (Pi.single m 1)) =
      (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) *
        k5Alpha (J_i (ε, y_star ε)) (fderiv ℂ (fun x => J_i (ε, x)) (y_star ε) v) := by
    have hlin : ∀ u, k5Alpha (J_i (ε, y_star ε)) u = k5AlphaCLM (J_i (ε, y_star ε)) u := fun _ => rfl
    conv_rhs => rw [hlin, hsplit, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul, ← hlin]; ring
  rw [hfact]; congr 1
  exact c4_k5Alpha_k5Jet1_fderiv (g := fun u : MPt × K5Dir => R.lift.graph ε i u.1 u.2) (q := fun _ => q₀)
    (c4_comp hGε (analyticAt_const.prod analyticAt_id) rfl) analyticAt_const v

private theorem c4_source_graph_ratio
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    (hC : IsFiniteContactStage C)
    (hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (hStrict : IsStrictSourceContactMultiplierV2 C R)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j)
    {y_star x_j : ℂ → MPt} {w_j : ℂ → P9Pt} {c_src : ℂ → ℂ} {q₀ : K5Dir}
    (hy0_pt : y_star 0 ∈ ball (0 : MPt) R.pointRadius)
    (hq0_dir : ‖q₀‖ < R.directionRadius)
    (hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0)
    (hc_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with | (_, _, _, _, c, _, _, _, _, _, _) => c i j v.2) (0, z))
    (hc_an : AnalyticAt ℂ c_src 0)
    (hφ_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j v.2) (0, z))
    (hy_eq_xj : ∀ b : Index, jetTrunc N (fun ε => y_star ε b) = jetTrunc N (fun ε => x_j ε b))
    (hy_an : ∀ b : Index, AnalyticAt ℂ (fun ε => y_star ε b) 0)
    (hxj_an : ∀ b : Index, AnalyticAt ℂ (fun ε => x_j ε b) 0)
    (hGi_an : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2) (0, y_star 0, q₀))
    (hGj_an : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 j v.2.1 v.2.2) (0, y_star 0, ![w_j 0 2, w_j 0 4]))
    (hJi_2an : AnalyticAt ℂ (fun p : ℂ × MPt => k5Jet1 (R.lift.graph p.1 i p.2) q₀) (0, y_star 0))
    (hJi_at_y : ∀ m : Fin 5, jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε i (y_star ε)) q₀ m) = jetTrunc N (fun _ => z m))
    (hJi0 : k5Jet1 (R.lift.graph 0 i (y_star 0)) q₀ = z)
    (hwj_def : w_j = fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z)
    (hc_def : c_src = fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z)
    (v : MPt) :
    jetTrunc N (fun ε => fderiv ℂ (fun x => R.lift.graph ε j x ![w_j ε 2, w_j ε 4]) (x_j ε) v) =
      jetTrunc N (fun ε => c_src ε * fderiv ℂ (fun x => R.lift.graph ε i x q₀) (y_star ε) v) := by
  subst hwj_def; subst hc_def
  let J_i : ℂ × MPt → P9Pt := fun p => k5Jet1 (R.lift.graph p.1 i p.2) q₀
  let Φ_i : ℂ × MPt → P9Pt := fun p => match R.lift.raw p.1 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j (J_i p)
  let q_j' : ℂ × MPt → K5Dir := fun p => ![Φ_i p 2, Φ_i p 4]
  let J_j : ℂ × MPt → P9Pt := fun p => k5Jet1 (R.lift.graph p.1 j p.2) (q_j' p)
  have hΦ_an : AnalyticAt ℂ Φ_i (0, y_star 0) := c4_comp hφ_2an (analyticAt_fst.prod hJi_2an) (Prod.ext rfl hJi0)
  have hΦ0 : Φ_i (0, y_star 0) = (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) := by
    dsimp only [Φ_i, J_i]; rw [hJi0]
  have hqj'_an : AnalyticAt ℂ q_j' (0, y_star 0) :=
    AnalyticAt.pi fun s => by fin_cases s <;> [exact c4_proj_comp (2 : Fin 5) hΦ_an; exact c4_proj_comp (4 : Fin 5) hΦ_an]
  have hqj'0 : q_j' (0, y_star 0) = ![(match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
      (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4] := by
    show ![Φ_i (0, y_star 0) 2, Φ_i (0, y_star 0) 4] = _; rw [hΦ0]
  have hJj_an : AnalyticAt ℂ J_j (0, y_star 0) := AnalyticAt.pi fun m =>
    let G : (ℂ × MPt) × K5Dir → ℂ := fun u => R.lift.graph u.1.1 j u.1.2 u.2
    have hG : AnalyticAt ℂ G ((0, y_star 0), ![(match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
        (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4]) :=
      c4_comp hGj_an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    (c4_k5Jet1_analyticAt hG m).comp_of_eq (analyticAt_id.prod hqj'_an) (Prod.ext rfl hqj'0)
  have hAct_ev : ∀ᶠ y in 𝓝 (y_star 0), ∀ m : Fin 5,
      jetTrunc N (fun ε => Φ_i (ε, y) m) = jetTrunc N (fun ε => J_j (ε, y) m) := by
    have hJ0_cont : ContinuousAt (fun y => J_i (0, y)) (y_star 0) :=
      (c4_comp hJi_2an (analyticAt_const.prod analyticAt_id) rfl).continuousAt
    filter_upwards [isOpen_ball.mem_nhds hy0_pt, hJ0_cont.eventually ((hC.2.1 i j).1.mem_nhds (by dsimp only [J_i]; rw [hJi0]; exact hz))] with y hy hov m
    exact hRawOpt.1.2.2.1 i j y hy q₀ hq0_dir hov m
  have hAct_y : ∀ m : Fin 5, jetTrunc N (fun ε => Φ_i (ε, y_star ε) m) = jetTrunc N (fun ε => J_j (ε, y_star ε) m) := fun m =>
    c4_comp_congr_fg compCong N (fun p => Φ_i p m) (fun p => J_j p m) y_star (y_star 0) rfl hy_an
      (c4_proj_comp m hΦ_an) (c4_proj_comp m hJj_an) (hAct_ev.mono fun y hy => hy m)
  have hDAct_y : ∀ m : Fin 5,
      jetTrunc N (fun ε => fderiv ℂ (fun x => Φ_i (ε, x)) (y_star ε) v m) =
        jetTrunc N (fun ε => fderiv ℂ (fun x => J_j (ε, x)) (y_star ε) v m) := fun m => by
    have hL_d := c4_partial_snd_analyticAt (c4_proj_comp m hΦ_an) v
    have hR_d := c4_partial_snd_analyticAt (c4_proj_comp m hJj_an) v
    have hL_eq : ∀ᶠ p : ℂ × MPt in 𝓝 (0, y_star 0), fderiv ℂ (fun x => Φ_i (p.1, x)) p.2 v m = fderiv ℂ (fun x => Φ_i (p.1, x) m) p.2 v :=
      hΦ_an.eventually_analyticAt.mono fun p hp => by
        have hd := (c4_comp hp (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasFDerivAt
        exact (congrArg (fun L : MPt →L[ℂ] ℂ => L v) ((ContinuousLinearMap.proj m).hasFDerivAt.comp p.2 hd).fderiv).symm
    have hR_eq : ∀ᶠ p : ℂ × MPt in 𝓝 (0, y_star 0), fderiv ℂ (fun x => J_j (p.1, x)) p.2 v m = fderiv ℂ (fun x => J_j (p.1, x) m) p.2 v :=
      hJj_an.eventually_analyticAt.mono fun p hp => by
        have hd := (c4_comp hp (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasFDerivAt
        exact (congrArg (fun L : MPt →L[ℂ] ℂ => L v) ((ContinuousLinearMap.proj m).hasFDerivAt.comp p.2 hd).fderiv).symm
    have hL_an : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun x => Φ_i (p.1, x)) p.2 v m) (0, y_star 0) :=
      hL_d.congr (hL_eq.mono fun _ h => h.symm)
    have hR_an : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun x => J_j (p.1, x)) p.2 v m) (0, y_star 0) :=
      hR_d.congr (hR_eq.mono fun _ h => h.symm)
    refine c4_comp_congr_fg compCong N
      (fun p : ℂ × MPt => fderiv ℂ (fun x => Φ_i (p.1, x)) p.2 v m)
      (fun p : ℂ × MPt => fderiv ℂ (fun x => J_j (p.1, x)) p.2 v m)
      y_star (y_star 0) rfl hy_an hL_an hR_an ?_
    filter_upwards [eventually_eventually_nhds.mpr hAct_ev,
      (continuousAt_const.prodMk continuousAt_id).eventually hΦ_an.eventually_analyticAt,
      (continuousAt_const.prodMk continuousAt_id).eventually hJj_an.eventually_analyticAt] with y hy hΦy hJjy
    have hF_s : AnalyticAt ℂ (fun p : ℂ × ℂ => Φ_i (p.1, y + p.2 • v) m) (0, 0) :=
      c4_comp (c4_proj_comp m hΦy) (analyticAt_fst.prod (analyticAt_const.fun_add (analyticAt_snd.smul analyticAt_const))) (by simp)
    have hG_s : AnalyticAt ℂ (fun p : ℂ × ℂ => J_j (p.1, y + p.2 • v) m) (0, 0) :=
      c4_comp (c4_proj_comp m hJjy) (analyticAt_fst.prod (analyticAt_const.fun_add (analyticAt_snd.smul analyticAt_const))) (by simp)
    have hline : HasDerivAt (fun s : ℂ => y + s • v) v (0 : ℂ) := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add y
    have hs_ev : ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), jetTrunc N (fun ε => Φ_i (ε, y + s • v) m) = jetTrunc N (fun ε => J_j (ε, y + s • v) m) := by
      have ht : Tendsto (fun s : ℂ => y + s • v) (𝓝 (0 : ℂ)) (𝓝 y) := by
        simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto
      exact (ht.eventually hy).mono fun s hs => hs m
    have h1 := c4_jt_param_deriv jetCalc N hF_s hG_s hs_ev
    have hLe : (fun ε => deriv (fun s : ℂ => Φ_i (ε, y + s • v) m) (0 : ℂ)) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (fun x => Φ_i (ε, x)) y v m := by
      filter_upwards [c4_ev_an_tendsto hΦy (continuousAt_id.prodMk continuousAt_const).tendsto] with ε hε
      have hd : HasFDerivAt (fun x => Φ_i (ε, x)) (fderiv ℂ (fun x => Φ_i (ε, x)) y) y :=
        (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasFDerivAt
      have hproj_y : HasFDerivAt (fun x => Φ_i (ε, x) m)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).comp (fderiv ℂ (fun x => Φ_i (ε, x)) y)) (y + (0 : ℂ) • v) := by
        rw [zero_smul, add_zero]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).hasFDerivAt.comp y hd
      have hch := (hproj_y.comp_hasDerivAt (0 : ℂ) hline).deriv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, zero_smul, add_zero] using hch
    have hRe : (fun ε => deriv (fun s : ℂ => J_j (ε, y + s • v) m) (0 : ℂ)) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (fun x => J_j (ε, x)) y v m := by
      filter_upwards [c4_ev_an_tendsto hJjy (continuousAt_id.prodMk continuousAt_const).tendsto] with ε hε
      have hd : HasFDerivAt (fun x => J_j (ε, x)) (fderiv ℂ (fun x => J_j (ε, x)) y) y :=
        (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasFDerivAt
      have hproj_y : HasFDerivAt (fun x => J_j (ε, x) m)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).comp (fderiv ℂ (fun x => J_j (ε, x)) y)) (y + (0 : ℂ) • v) := by
        rw [zero_smul, add_zero]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).hasFDerivAt.comp y hd
      have hch := (hproj_y.comp_hasDerivAt (0 : ℂ) hline).deriv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, zero_smul, add_zero] using hch
    rw [← c4_jt_congr jetCalc N hLe, ← c4_jt_congr jetCalc N hRe]; exact h1
  have hDΦ_an : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => fderiv ℂ (fun x => Φ_i (ε, x)) (y_star ε) v m) 0 := fun m => by
    have h1 := c4_slice_curve (c4_partial_snd_analyticAt (c4_proj_comp m hΦ_an) v) (AnalyticAt.pi hy_an) rfl
    refine h1.congr ?_
    filter_upwards [c4_ev_an_tendsto hΦ_an (continuousAt_id.prodMk (AnalyticAt.pi hy_an).continuousAt).tendsto] with ε hε
    have hd := (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasFDerivAt
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L v) ((ContinuousLinearMap.proj m).hasFDerivAt.comp _ hd).fderiv
  have hDJj_an : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => fderiv ℂ (fun x => J_j (ε, x)) (y_star ε) v m) 0 := fun m => by
    have h1 := c4_slice_curve (c4_partial_snd_analyticAt (c4_proj_comp m hJj_an) v) (AnalyticAt.pi hy_an) rfl
    refine h1.congr ?_
    filter_upwards [c4_ev_an_tendsto hJj_an (continuousAt_id.prodMk (AnalyticAt.pi hy_an).continuousAt).tendsto] with ε hε
    have hd := (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasFDerivAt
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L v) ((ContinuousLinearMap.proj m).hasFDerivAt.comp _ hd).fderiv
  have hΦy_an : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => Φ_i (ε, y_star ε) m) 0 := fun m =>
    c4_slice_curve (c4_proj_comp m hΦ_an) (AnalyticAt.pi hy_an) rfl
  have hJjy_an : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => J_j (ε, y_star ε) m) 0 := fun m =>
    c4_slice_curve (c4_proj_comp m hJj_an) (AnalyticAt.pi hy_an) rfl
  have hAlpha_eq : jetTrunc N (fun ε => k5Alpha (Φ_i (ε, y_star ε)) (fderiv ℂ (fun x => Φ_i (ε, x)) (y_star ε) v)) =
      jetTrunc N (fun ε => k5Alpha (J_j (ε, y_star ε)) (fderiv ℂ (fun x => J_j (ε, x)) (y_star ε) v)) := by
    unfold k5Alpha
    rw [c4_jt_add jetCalc N ((hDΦ_an 0).fun_add ((hΦy_an 2).fun_mul (hDΦ_an 1))) ((hΦy_an 3).fun_mul (hDΦ_an 4)),
        c4_jt_add jetCalc N (hDΦ_an 0) ((hΦy_an 2).fun_mul (hDΦ_an 1)),
        c4_jt_mul jetCalc N (hΦy_an 2) (hDΦ_an 1), c4_jt_mul jetCalc N (hΦy_an 3) (hDΦ_an 4),
        c4_jt_add jetCalc N ((hDJj_an 0).fun_add ((hJjy_an 2).fun_mul (hDJj_an 1))) ((hJjy_an 3).fun_mul (hDJj_an 4)),
        c4_jt_add jetCalc N (hDJj_an 0) ((hJjy_an 2).fun_mul (hDJj_an 1)),
        c4_jt_mul jetCalc N (hJjy_an 2) (hDJj_an 1), c4_jt_mul jetCalc N (hJjy_an 3) (hDJj_an 4),
        hDAct_y 0, hDAct_y 1, hDAct_y 4, hAct_y 2, hAct_y 3]
  have hRHS_ev : (fun ε => k5Alpha (J_j (ε, y_star ε)) (fderiv ℂ (fun x => J_j (ε, x)) (y_star ε) v)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ (fun x => R.lift.graph ε j x (q_j' (ε, y_star ε))) (y_star ε) v := by
    have ht1 : Tendsto (fun ε : ℂ => (ε, y_star ε, q_j' (ε, y_star ε))) (𝓝 (0 : ℂ))
        (𝓝 (0, y_star 0, ![(match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
          (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4])) := by
      have hy_c : ContinuousAt y_star (0 : ℂ) := (AnalyticAt.pi hy_an).continuousAt
      have hq_c : ContinuousAt (fun ε => q_j' (ε, y_star ε)) (0 : ℂ) :=
        (c4_slice_curve hqj'_an (AnalyticAt.pi hy_an) rfl).continuousAt
      have h : Tendsto (fun ε : ℂ => (ε, y_star ε, q_j' (ε, y_star ε))) (𝓝 (0 : ℂ)) (𝓝 (0, y_star 0, q_j' (0, y_star 0))) :=
        (continuousAt_id.prodMk (hy_c.prodMk hq_c)).tendsto
      rwa [hqj'0] at h
    filter_upwards [ht1.eventually hGj_an.eventually_analyticAt,
      c4_ev_an_tendsto hqj'_an (continuousAt_id.prodMk (AnalyticAt.pi hy_an).continuousAt).tendsto] with ε hGε hqε
    exact c4_k5Alpha_k5Jet1_fderiv (g := fun u : MPt × K5Dir => R.lift.graph ε j u.1 u.2) (q := fun x => q_j' (ε, x))
      (c4_comp hGε (analyticAt_const.prod analyticAt_id) rfl) (c4_comp hqε (analyticAt_const.prod analyticAt_id) rfl) v
  have hRHS_tr : jetTrunc N (fun ε => fderiv ℂ (fun x => R.lift.graph ε j x (q_j' (ε, y_star ε))) (y_star ε) v) =
      jetTrunc N (fun ε => fderiv ℂ (fun x => R.lift.graph ε j x
        ![(match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
          (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4]) (x_j ε) v) := by
    let pack : (Index ⊕ Fin 2 → ℂ) → MPt × K5Dir := fun u => (fun a => u (Sum.inl a), fun s => u (Sum.inr s))
    let H : ℂ × (Index ⊕ Fin 2 → ℂ) → ℂ := fun p => fderiv ℂ (fun x => R.lift.graph p.1 j x (pack p.2).2) (pack p.2).1 v
    let Y1 : ℂ → (Index ⊕ Fin 2 → ℂ) := fun ε u => Sum.elim (y_star ε) (q_j' (ε, y_star ε)) u
    let Y2 : ℂ → (Index ⊕ Fin 2 → ℂ) := fun ε u => Sum.elim (x_j ε)
      ![(match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
        (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4] u
    let G : (ℂ × K5Dir) × MPt → ℂ := fun u => R.lift.graph u.1.1 j u.2 u.1.2
    have hG : AnalyticAt ℂ G ((0, ![(match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
        (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4]), y_star 0) :=
      c4_comp hGj_an ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))) rfl
    have hpack : ∀ u, AnalyticAt ℂ pack u := fun _ =>
      (AnalyticAt.pi fun a => c4_proj_comp (Sum.inl a) analyticAt_id).prod (AnalyticAt.pi fun s => c4_proj_comp (Sum.inr s) analyticAt_id)
    have hY10 : pack (Y1 0) = (y_star 0, ![(match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
        (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4]) := Prod.ext rfl hqj'0
    have hpack_snd : AnalyticAt ℂ (fun u : ℂ × (Index ⊕ Fin 2 → ℂ) => pack u.2) (0, Y1 0) :=
      c4_comp (hpack (Y1 0)) analyticAt_snd rfl
    have harg : AnalyticAt ℂ (fun u : ℂ × (Index ⊕ Fin 2 → ℂ) => ((u.1, (pack u.2).2), (pack u.2).1)) (0, Y1 0) :=
      (analyticAt_fst.prod (c4_comp analyticAt_snd hpack_snd rfl)).prod (c4_comp analyticAt_fst hpack_snd rfl)
    have harg0 : (((0 : ℂ), (pack (Y1 0)).2), (pack (Y1 0)).1) =
        (((0 : ℂ), ![(match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
          (match R.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4]), y_star 0) :=
      by rw [hY10]
    have hH_an : AnalyticAt ℂ H (0, Y1 0) := by
      have h := c4_comp (c4_partial_snd_analyticAt hG v) harg harg0
      exact h
    have hqj_congr : ∀ s : Fin 2, jetTrunc N (fun ε => q_j' (ε, y_star ε) s) =
        jetTrunc N (fun ε => (![(match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 2,
          (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) 4] : K5Dir) s) := by
      intro s
      have hΦ_wj : ∀ m : Fin 5, jetTrunc N (fun ε => Φ_i (ε, y_star ε) m) =
          jetTrunc N (fun ε => (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) m) := fun m =>
        c4_comp_congr compCong N (fun p : ℂ × P9Pt => match R.lift.raw p.1 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j p.2 m)
          (fun ε => J_i (ε, y_star ε)) (fun _ => z) z hJi0
          (fun d => c4_slice_curve (c4_proj_comp d hJi_2an) (AnalyticAt.pi hy_an) rfl) (fun _ => analyticAt_const)
          (c4_proj_comp m hφ_2an) hJi_at_y
      fin_cases s <;> [exact hΦ_wj 2; exact hΦ_wj 4]
    exact c4_comp_congr compCong N H Y1 Y2 (Y1 0) rfl
      (fun u => by cases u with | inl a => exact hy_an a | inr s => exact c4_slice_curve (c4_proj_comp s hqj'_an) (AnalyticAt.pi hy_an) rfl)
      (fun u => by cases u with | inl a => exact hxj_an a | inr s => fin_cases s <;> [exact hwj_an 2; exact hwj_an 4])
      hH_an (fun u => by cases u with | inl a => exact hy_eq_xj a | inr s => exact hqj_congr s)
  have hLHS_eq := c4_source_graph_ratio_lhs jetCalc compCong hC hStrict hz hc_2an hc_an hφ_2an hy_an hGi_an hJi_2an hJi_at_y hJi0 v
  exact (hRHS_tr.symm.trans ((c4_jt_congr jetCalc N hRHS_ev).symm.trans (hAlpha_eq.symm.trans hLHS_eq)))

private theorem c4_source_vel_ratio
    (jetCalc : T_5_ft14_step_jet_calculus_v1) (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ R_hit δ_sm R_sm rPt ρ_ray : ℝ}
    (hC : IsFiniteContactStage C) (hSrc : IsSourceStageReadout C R) (hAnSrc : IsAnalyticSourceReadout C R)
    (hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (hStrict : IsStrictSourceContactMultiplierV2 C R) (hSel : IsSourceSelectedTractor Λ C R)
    (hRρ : R_hit < ρ₀) (hρ₀rPt : ρ₀ ≤ rPt) (hrPtR : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hRsm_dir : R_sm ≤ R.directionRadius)
    (hChart : ∀ l, C.chart l ⊆ k5Tube δ_sm R_sm)
    (hFields : ∀ l, ∀ y ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ‖ft2RayBase l y‖ + (2 * ρ_ray) * ‖ft2RayDir l y‖ < R_hit ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2 b) (0, y, t)) ∧
        R.lift.rayPoint 0 l y t = ft2RayPoint l y t)
    (hOvData : ∀ i j, ∀ z ∈ C.overlap i j,
      R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < ρ_ray ∧ k5Transition i j z ∈ k5Tube δ_sm R_sm)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) :
    let w_j : ℂ → P9Pt := fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
    let c_src : ℂ → ℂ := fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z
    ∀ a : Index,
      jetTrunc N (fun ε => deriv (R.lift.rayPoint ε j (w_j ε)) 0 a) =
        jetTrunc N (fun ε => c_src ε * deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) a) := by
  intro w_j c_src
  have hz_ch : z ∈ C.chart i := (hC.2.1 i j).2 hz
  have hz_sm : z ∈ k5Tube δ_sm R_sm := hChart i hz_ch
  have hOv := hOvData i j z hz
  have hFi := hFields i z hz_sm
  have hwj0_eq : w_j 0 = k5Transition i j z := hStrict.2.2 i j z hz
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
  have hwj0_sm : w_j 0 ∈ k5Tube δ_sm R_sm := by rw [hwj0_eq]; exact hOv.2.2
  have hFj := hFields j (w_j 0) hwj0_sm
  have hτ_an : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 := (hAnSrc.2.2.2.2.2.1 i j z hz).1
  have hτ0_ball : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ_ray := mem_ball_zero_iff.mpr (by rw [hOv.1]; exact hOv.2.1)
  have hτ0_dom : R.lift.hitTime 0 i j z ∈ R.rayDomain i z := hFi.1 hτ0_ball
  have hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0 := fun q => c4_slice_eps (hSrc.2.2.2.2 i j z hz q).1
  have hc_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with | (_, _, _, _, c, _, _, _, _, _, _) => c i j v.2) (0, z) :=
    (hStrict.1.1 i j z hz).1
  have hc_an : AnalyticAt ℂ c_src 0 := c4_slice_eps hc_2an
  have hφ_2an : AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j v.2) (0, z) :=
    AnalyticAt.pi fun q => (hSrc.2.2.2.2 i j z hz q).1
  set y_star : ℂ → MPt := fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)
  set x_j : ℂ → MPt := fun ε => R.lift.rayPoint ε j (w_j ε) 0
  have hy_eq_xj : ∀ b : Index, jetTrunc N (fun ε => y_star ε b) = jetTrunc N (fun ε => x_j ε b) :=
    (hRawOpt.1.2.2.2.2.2 i j z hz).2.2.2.2.1
  have hy0_eq_xj0 : y_star 0 = x_j 0 := funext fun b => c4_jt_eval_zero jetCalc N (hy_eq_xj b)
  have hy0_R : ‖y_star 0‖ < R_hit := by
    show ‖R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)‖ < R_hit
    rw [(hFi.2.2 _ hτ0_ball).2]
    calc ‖ft2RayBase i z + R.lift.hitTime 0 i j z • ft2RayDir i z‖
        ≤ ‖ft2RayBase i z‖ + ‖R.lift.hitTime 0 i j z‖ * ‖ft2RayDir i z‖ := by rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by
          linarith [mul_le_mul_of_nonneg_right (by linarith [mem_ball_zero_iff.mp hτ0_ball] : ‖R.lift.hitTime 0 i j z‖ ≤ 2 * ρ_ray) (norm_nonneg (ft2RayDir i z))]
      _ < R_hit := hFi.2.1
  have hy0_pt : y_star 0 ∈ ball (0 : MPt) R.pointRadius :=
    mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_trans hy0_R hRρ) (hρ₀rPt.trans hrPtR))
  set q₀ : K5Dir := ![z 2, z 4]
  have hq0_dir : ‖q₀‖ < R.directionRadius := by
    have hR0 : 0 < R.directionRadius := by linarith [hSrc.2.1]
    exact (pi_norm_lt_iff hR0).2 fun s => by fin_cases s <;> [exact hz_sm.2.2.2.1.trans_le hRsm_dir; exact hz_sm.2.2.2.2.trans_le hRsm_dir]
  have hqj0_dir : ‖(![w_j 0 2, w_j 0 4] : K5Dir)‖ < R.directionRadius := by
    have hR0 : 0 < R.directionRadius := by linarith [hSrc.2.1]
    exact (pi_norm_lt_iff hR0).2 fun s => by fin_cases s <;> [exact hwj0_sm.2.2.2.1.trans_le hRsm_dir; exact hwj0_sm.2.2.2.2.trans_le hRsm_dir]
  have hGi_an : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2) (0, y_star 0, q₀) :=
    hAnSrc.1 i (y_star 0) hy0_pt q₀ hq0_dir
  have hGj_an : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 j v.2.1 v.2.2) (0, y_star 0, ![w_j 0 2, w_j 0 4]) :=
    hAnSrc.1 j (y_star 0) hy0_pt ![w_j 0 2, w_j 0 4] hqj0_dir
  have hAux_an : ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => R.lift.auxMetric v.1 v.2 a b) (0, y_star 0) :=
    hAnSrc.2.2.1 (y_star 0) hy0_pt
  have hrp_i_2an : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, R.lift.hitTime 0 i j z) :=
    AnalyticAt.pi fun b => c4_comp ((hFi.2.2 _ hτ0_ball).1 b) (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have hrp_j_3an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2) (0, w_j 0, 0) :=
    AnalyticAt.pi fun b => (hFj.2.2 0 (mem_ball_self hρray)).1 b
  have hy_an : ∀ b : Index, AnalyticAt ℂ (fun ε => y_star ε b) 0 := fun b => c4_slice_curve (c4_proj_comp b hrp_i_2an) hτ_an rfl
  have hxj_an : ∀ b : Index, AnalyticAt ℂ (fun ε => x_j ε b) 0 := fun b =>
    c4_comp (c4_proj_comp b hrp_j_3an) (analyticAt_id.prod ((AnalyticAt.pi hwj_an).prod analyticAt_const)) rfl
  have hvi_an : ∀ b : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) b) 0 := fun b => by
    have hd := c4_slice_curve (jetCalc.2.1.2.1 (c4_proj_comp b hrp_i_2an)) hτ_an rfl
    refine hd.congr ?_
    filter_upwards [c4_ev_an_tendsto hrp_i_2an (continuousAt_id.prodMk hτ_an.continuousAt).tendsto] with ε hε
    have hdiff : DifferentiableAt ℂ (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) :=
      (c4_comp hε (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt.comp_hasDerivAt _ hdiff.hasDerivAt).deriv
  have hvj_2an : ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt => deriv (R.lift.rayPoint v.1 j v.2) 0 b) (0, w_j 0) := fun b => by
    let G : (ℂ × P9Pt) × ℂ → ℂ := fun p => R.lift.rayPoint p.1.1 j p.1.2 p.2 b
    have hG : AnalyticAt ℂ G ((0, w_j 0), 0) :=
      c4_comp (c4_proj_comp b hrp_j_3an) ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    refine (c4_comp (jetCalc.2.1.2.1 hG) (analyticAt_id.prod analyticAt_const) rfl).congr ?_
    filter_upwards [c4_ev_an_tendsto hrp_j_3an (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)).tendsto] with v hv
    have hdiff : DifferentiableAt ℂ (R.lift.rayPoint v.1 j v.2) 0 :=
      (c4_comp hv (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt).deriv
  have hvj_an : ∀ b : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε j (w_j ε)) 0 b) 0 := fun b =>
    c4_slice_curve (hvj_2an b) (AnalyticAt.pi hwj_an) rfl
  -- Step 1: On chart i near τ 0, replace rayDir by constant q₀ and lift to τ ε
  have hJi_2an : AnalyticAt ℂ (fun p : ℂ × MPt => k5Jet1 (R.lift.graph p.1 i p.2) q₀) (0, y_star 0) := by
    refine AnalyticAt.pi fun m => ?_
    let G : (ℂ × MPt) × K5Dir → ℂ := fun u => R.lift.graph u.1.1 i u.1.2 u.2
    have hG : AnalyticAt ℂ G ((0, y_star 0), q₀) :=
      c4_comp hGi_an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    exact c4_comp (c4_k5Jet1_analyticAt hG m) (f := fun p : ℂ × MPt => (p, q₀)) (analyticAt_id.prod analyticAt_const) rfl
  have hJi_at_y : ∀ m : Fin 5, jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε i (y_star ε)) q₀ m) = jetTrunc N (fun _ => z m) := by
    intro m
    have hJi_m : AnalyticAt ℂ (fun p : ℂ × MPt => k5Jet1 (R.lift.graph p.1 i p.2) q₀ m) (0, y_star 0) :=
      c4_proj_comp m hJi_2an
    have hL_an : AnalyticAt ℂ (fun v : ℂ × ℂ => k5Jet1 (R.lift.graph v.1 i (R.lift.rayPoint v.1 i z v.2)) q₀ m) (0, R.lift.hitTime 0 i j z) :=
      hJi_m.comp_of_eq (analyticAt_fst.prod hrp_i_2an) rfl
    refine c4_jt_comp_eq_1d jetCalc N
      (F := fun v : ℂ × ℂ => k5Jet1 (R.lift.graph v.1 i (R.lift.rayPoint v.1 i z v.2)) q₀ m)
      (G := fun _ : ℂ × ℂ => z m) hL_an (analyticAt_const (v := z m)) hτ_an ?_
    have hball_nhds : ∀ᶠ t in 𝓝 (R.lift.hitTime 0 i j z), t ∈ ball (0 : ℂ) ρ_ray ∧
        AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2) (0, R.lift.rayPoint 0 i z t, q₀) := by
      have hcont : ContinuousAt (fun t : ℂ => ((0 : ℂ), R.lift.rayPoint 0 i z t, q₀)) (R.lift.hitTime 0 i j z) :=
        continuousAt_const.prodMk ((c4_comp hrp_i_2an (analyticAt_const.prod analyticAt_id) rfl).continuousAt.prodMk continuousAt_const)
      exact Filter.inter_mem (isOpen_ball.mem_nhds hτ0_ball) (hcont.eventually hGi_an.eventually_analyticAt)
    filter_upwards [hball_nhds] with t ⟨htb, hGt⟩
    have htd : t ∈ R.rayDomain i z := hFi.1 htb
    have hinc := (hRawOpt.1.2.2.2.2.2 i j z hz).2.2.1 t htd
    have hrd_an := (hAnSrc.2.2.2.1 i z (Or.inl hz_ch) t htd).2.1
    have hq_congr : ∀ s : Fin 2, jetTrunc N (fun ε => (![(R.lift.rayDir ε i z t).1, (R.lift.rayDir ε i z t).2] : K5Dir) s) =
        jetTrunc N (fun _ => q₀ s) := fun s => by
      fin_cases s
      · simpa [k5Jet1, q₀] using hinc 2
      · simpa [k5Jet1, q₀] using hinc 4
    have hq_0 : (![(R.lift.rayDir 0 i z t).1, (R.lift.rayDir 0 i z t).2] : K5Dir) = q₀ :=
      funext fun s => c4_jt_eval_zero jetCalc N (hq_congr s)
    let G : (ℂ × MPt) × K5Dir → ℂ := fun u => R.lift.graph u.1.1 i u.1.2 u.2
    have hG : AnalyticAt ℂ G ((0, R.lift.rayPoint 0 i z t), q₀) :=
      c4_comp hGt ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
    have hrp_eps : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z t) 0 :=
      AnalyticAt.pi fun b => c4_slice_eps ((hAnSrc.2.2.2.1 i z (Or.inl hz_ch) t htd).1 b)
    have hF_q : AnalyticAt ℂ (fun u : ℂ × K5Dir => k5Jet1 (R.lift.graph u.1 i (R.lift.rayPoint u.1 i z t)) u.2 m) (0, q₀) :=
      (c4_k5Jet1_analyticAt hG m).comp_of_eq ((analyticAt_fst.prod (c4_comp hrp_eps analyticAt_fst rfl)).prod analyticAt_snd) rfl
    have hrep := c4_comp_congr compCong N (fun u : ℂ × K5Dir => k5Jet1 (R.lift.graph u.1 i (R.lift.rayPoint u.1 i z t)) u.2 m)
      (fun ε => ![(R.lift.rayDir ε i z t).1, (R.lift.rayDir ε i z t).2]) (fun _ => q₀) q₀ hq_0
      (fun s => by fin_cases s <;> [exact c4_slice_eps (analyticAt_fst.comp hrd_an); exact c4_slice_eps (analyticAt_snd.comp hrd_an)])
      (fun _ => analyticAt_const) hF_q hq_congr
    exact hrep.symm.trans (hinc m)
  have hJi0 : k5Jet1 (R.lift.graph 0 i (y_star 0)) q₀ = z := funext fun m => c4_jt_eval_zero jetCalc N (hJi_at_y m)
  have hEq_i : ∀ v : MPt,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (y_star ε)) (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun x => R.lift.graph ε i x q₀) (y_star ε) v) :=
    c4_source_vel_eq_i jetCalc compCong hAnSrc hRawOpt hz hz_ch hFi.1 hτ_an hτ0_ball hGi_an hAux_an hrp_i_2an
  have hEq_j : ∀ v : MPt,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (x_j ε)) (deriv (R.lift.rayPoint ε j (w_j ε)) 0) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun x => R.lift.graph ε j x ![w_j ε 2, w_j ε 4]) (x_j ε) v) :=
    c4_source_vel_eq_j jetCalc compCong hC hAnSrc hRawOpt hSel hwj0_ov hwj_an hy0_eq_xj0 hGj_an hAux_an hrp_j_3an hvj_2an
  -- Step 3: Differentiate scalar graph action φ(J_i(y)) ≡ k5Jet1(graph_j(y), q_j'(y)) via helper
  have hGraph_ratio : ∀ v : MPt,
      jetTrunc N (fun ε => fderiv ℂ (fun x => R.lift.graph ε j x ![w_j ε 2, w_j ε 4]) (x_j ε) v) =
        jetTrunc N (fun ε => c_src ε * fderiv ℂ (fun x => R.lift.graph ε i x q₀) (y_star ε) v) :=
    c4_source_graph_ratio jetCalc compCong hC hRawOpt hStrict hz hy0_pt hq0_dir
      hwj_an hc_2an hc_an hφ_2an hy_eq_xj hy_an hxj_an hGi_an hGj_an hJi_2an hJi_at_y hJi0 rfl rfl
  -- Step 4: Invert auxMetric ε (y_star ε) on ℂ to cancel metricPair!
  have hM_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => R.lift.auxMetric ε (y_star ε) a b) 0 := fun a b =>
    c4_slice_curve (hAux_an a b) (AnalyticAt.pi hy_an) rfl
  have hM0_det : (R.lift.auxMetric 0 (y_star 0)).det ≠ 0 := (hRawOpt.1.2.1 (y_star 0) hy0_pt).1
  have hMinv_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => (R.lift.auxMetric ε (y_star ε))⁻¹ a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component _ hM_an hM0_det
  have hPair_b : ∀ b : Index,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (y_star ε)) (deriv (R.lift.rayPoint ε j (w_j ε)) 0) (Pi.single b 1)) =
        jetTrunc N (fun ε => c_src ε * metricPair (R.lift.auxMetric ε (y_star ε))
          (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) (Pi.single b 1)) := fun b => by
    have htr : jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (y_star ε)) (deriv (R.lift.rayPoint ε j (w_j ε)) 0) (Pi.single b 1)) =
        jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (x_j ε)) (deriv (R.lift.rayPoint ε j (w_j ε)) 0) (Pi.single b 1)) := by
      have hmp : ∀ x : ℂ → MPt, (fun ε => metricPair (R.lift.auxMetric ε (x ε)) (deriv (R.lift.rayPoint ε j (w_j ε)) 0) (Pi.single b 1)) =
          fun ε => ∑ a : Index, R.lift.auxMetric ε (x ε) a b * deriv (R.lift.rayPoint ε j (w_j ε)) 0 a := fun x => funext fun ε => by
        simp only [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hmp y_star, hmp x_j,
          c4_jt_sum jetCalc N Finset.univ _ fun a _ => (hM_an a b).fun_mul (hvj_an a),
          c4_jt_sum jetCalc N Finset.univ _ fun a _ => (c4_slice_curve (hAux_an a b) (AnalyticAt.pi hxj_an) hy0_eq_xj0.symm).fun_mul (hvj_an a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c4_jt_mul jetCalc N (hM_an a b) (hvj_an a),
          c4_jt_mul jetCalc N (c4_slice_curve (hAux_an a b) (AnalyticAt.pi hxj_an) hy0_eq_xj0.symm) (hvj_an a),
          c4_comp_congr compCong N (fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 a b) y_star x_j (y_star 0) rfl hy_an hxj_an (hAux_an a b) hy_eq_xj]
    have hmi_an : AnalyticAt ℂ (fun ε => metricPair (R.lift.auxMetric ε (y_star ε))
        (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) (Pi.single b 1)) 0 := by
      have e : (fun ε => metricPair (R.lift.auxMetric ε (y_star ε)) (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) (Pi.single b 1)) =
          fun ε => ∑ a : Index, R.lift.auxMetric ε (y_star ε) a b * deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) a :=
        funext fun ε => by
          simp only [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [e]; exact Finset.analyticAt_fun_sum Finset.univ fun a _ => (hM_an a b).fun_mul (hvi_an a)
    have hgi_an : AnalyticAt ℂ (fun ε => fderiv ℂ (fun x => R.lift.graph ε i x q₀) (y_star ε) (Pi.single b 1)) 0 :=
      c4_slice_curve (c4_partial_snd_analyticAt (c4_comp hGi_an (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl) (Pi.single b 1))
        (AnalyticAt.pi hy_an) rfl
    rw [htr, hEq_j (Pi.single b 1), hGraph_ratio (Pi.single b 1),
        c4_jt_mul jetCalc N hc_an hgi_an, ← hEq_i (Pi.single b 1), ← c4_jt_mul jetCalc N hc_an hmi_an]
  intro a
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (R.lift.auxMetric ε (y_star ε)).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det _ hM_an).continuousAt.eventually_ne hM0_det
  have hinv_id : ∀ u : ℂ → MPt,
      (fun ε => ∑ b : Index, (R.lift.auxMetric ε (y_star ε))⁻¹ b a *
          metricPair (R.lift.auxMetric ε (y_star ε)) (u ε) (Pi.single b 1)) =ᶠ[𝓝 (0 : ℂ)] fun ε => u ε a := fun u =>
    hdet_ev.mono fun ε hdet => by
      have h1 : ∀ b : Index, metricPair (R.lift.auxMetric ε (y_star ε)) (u ε) (Pi.single b 1) =
          ∑ c : Index, u ε c * R.lift.auxMetric ε (y_star ε) c b := fun b => by
        simp only [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ c : Index, ∑ b : Index, (R.lift.auxMetric ε (y_star ε))⁻¹ b a * (u ε c * R.lift.auxMetric ε (y_star ε) c b)
          = ∑ c : Index, u ε c * (R.lift.auxMetric ε (y_star ε) * (R.lift.auxMetric ε (y_star ε))⁻¹) c a :=
              Finset.sum_congr rfl fun c _ => by simp only [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ c : Index, u ε c * (1 : Matrix Index Index ℂ) c a := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
        _ = u ε a := by
            rw [Finset.sum_eq_single a (fun c _ hc => by simp [Matrix.one_apply_ne hc]) (fun h => absurd (Finset.mem_univ a) h)]; simp
  have hL_ev := hinv_id (fun ε => deriv (R.lift.rayPoint ε j (w_j ε)) 0)
  have hR_ev := hinv_id (fun ε => c_src ε • deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z))
  have hR_ev' : (fun ε => ∑ b : Index, (R.lift.auxMetric ε (y_star ε))⁻¹ b a *
      (c_src ε * metricPair (R.lift.auxMetric ε (y_star ε)) (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) (Pi.single b 1))) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => c_src ε * deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) a :=
    hR_ev.mono fun ε hε => by
      have hsc : ∀ b, metricPair (R.lift.auxMetric ε (y_star ε)) (c_src ε • deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) (Pi.single b 1) =
          c_src ε * metricPair (R.lift.auxMetric ε (y_star ε)) (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) (Pi.single b 1) := fun b => by
        unfold metricPair; rw [smul_dotProduct, smul_eq_mul]
      simp_rw [← hsc]; exact hε
  have hmp_an : ∀ (u : ℂ → MPt), (∀ c, AnalyticAt ℂ (fun ε => u ε c) 0) → ∀ b,
      AnalyticAt ℂ (fun ε => metricPair (R.lift.auxMetric ε (y_star ε)) (u ε) (Pi.single b 1)) 0 := fun u hu b => by
    have e : (fun ε => metricPair (R.lift.auxMetric ε (y_star ε)) (u ε) (Pi.single b 1)) =
        fun ε => ∑ c : Index, u ε c * R.lift.auxMetric ε (y_star ε) c b := funext fun ε => by
      simp only [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [e]; exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hu c).fun_mul (hM_an c b)
  rw [← c4_jt_congr jetCalc N hL_ev, ← c4_jt_congr jetCalc N hR_ev',
      c4_jt_sum jetCalc N Finset.univ _ fun b _ => (hMinv_an b a).fun_mul (hmp_an _ hvj_an b),
      c4_jt_sum jetCalc N Finset.univ _ fun b _ => (hMinv_an b a).fun_mul (hc_an.fun_mul (hmp_an _ hvi_an b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [c4_jt_mul jetCalc N (hMinv_an b a) (hmp_an _ hvj_an b),
      c4_jt_mul jetCalc N (hMinv_an b a) (hc_an.fun_mul (hmp_an _ hvi_an b)), hPair_b b]



theorem S_5_9_rehit_overlap_factors_v1_v1
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1)
    (hTimeClock : T_6_2_an32_time_clock)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent) :
    T_5_9_rehit_overlap_factors_v1 :=
  ⟨c4_frameChange_factor jetCalc hClockFam hClock1 hTimeClock compInv compCong,
   c4_source_optical_factor jetCalc,
   c4_source_vel_ratio jetCalc compCong⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
