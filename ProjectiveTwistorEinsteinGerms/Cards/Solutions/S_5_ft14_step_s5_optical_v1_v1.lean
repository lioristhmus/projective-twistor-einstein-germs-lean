module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s5_optical_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_optical_ode_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

private class FT14S5OptCtx : Prop where
  u1 : T_6_jet_multivariate_comp_inner
  u2 : T_6_jet_trunc_residue
  u3 : T_6_jet_trunc_truncate
  u4 : T_5_ft14_step_jet_calculus_v1
  u5 : T_5_ft14_step_optical_ode_v1

private abbrev C_6_jet_multivariate_comp_inner [h : FT14S5OptCtx] : T_6_jet_multivariate_comp_inner := h.u1
private abbrev C_6_jet_trunc_residue [h : FT14S5OptCtx] : T_6_jet_trunc_residue := h.u2
private abbrev C_6_jet_trunc_truncate [h : FT14S5OptCtx] : T_6_jet_trunc_truncate := h.u3
-- Block 1 of T_5_ft14_step_jet_calculus_v1
private abbrev ft14j_jetLift_zero [h : FT14S5OptCtx] := h.u4.1.1
private abbrev ft14j_jetTrunc_congr [h : FT14S5OptCtx] := h.u4.1.2.1
private abbrev ft14j_jetTrunc_const [h : FT14S5OptCtx] := h.u4.1.2.2.1
private abbrev ft14j_jetTrunc_zero [h : FT14S5OptCtx] := h.u4.1.2.2.2.1
private abbrev ft14j_jetTrunc_add [h : FT14S5OptCtx] := h.u4.1.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_mul [h : FT14S5OptCtx] := h.u4.1.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_sub [h : FT14S5OptCtx] := h.u4.1.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_sum [h : FT14S5OptCtx] := h.u4.1.2.2.2.2.2.2.2.2.2.1
private abbrev ft14j_jetTrunc_eq_zero_iff [h : FT14S5OptCtx] := h.u4.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
-- Block 2 of T_5_ft14_step_jet_calculus_v1
private abbrev ft14j_hasDerivAt_pi [h : FT14S5OptCtx] {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ} := h.u4.2.1.1 (ι := ι) (f := f) (f' := f') (t := t)
private abbrev ft14j_analyticAt_deriv_snd [h : FT14S5OptCtx] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E × ℂ → ℂ} {p₀ : E × ℂ} := h.u4.2.1.2.1 (E := E) (F := F) (p₀ := p₀)
private abbrev ft14j_jetTrunc_deriv_snd_congr [h : FT14S5OptCtx] := h.u4.2.1.2.2.2.1
private abbrev ft14j_jetTrunc_fderiv_zero [h : FT14S5OptCtx] {ι : Type} [Fintype ι] := h.u4.2.1.2.2.2.2.2.2.1 (ι := ι)
-- Block 3 of T_5_ft14_step_jet_calculus_v1
private abbrev ft14_trialMetricOfGraph_symm [h : FT14S5OptCtx] := h.u4.2.2.1
private abbrev ft14_stage_point_residue [h : FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation} := h.u4.2.2.2.1 (N := N) (P := P)
private abbrev ft14_flat_rayDir_mul [h : FT14S5OptCtx] := h.u4.2.2.2.2.2.1
private abbrev ft14_auxMetric_zero_eq_flat [h : FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation} := h.u4.2.2.2.2.2.2.1 (N := N) (P := P)
private abbrev ft14_flat_ray_eq [h : FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation} := h.u4.2.2.2.2.2.2.2.2.1 (N := N) (P := P)
-- T_5_ft14_step_optical_ode_v1
private abbrev ft14_fundamental_evolution_of_schouten_zero [h : FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation} := h.u5.1 (N := N) (P := P)

private theorem ft14j_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  convert (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt using 1
  apply Prod.ext <;> simp


/-! ## Section 1: Moving-argument vanishing under `jetTrunc` -/

private theorem s5o_slice_eps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {x : E} (hF : AnalyticAt ℂ F (0, x)) :
    AnalyticAt ℂ (fun ε => F (ε, x)) 0 :=
  AnalyticAt.comp (g := F) (f := fun ε : ℂ => (ε, x)) hF (analyticAt_id.prod analyticAt_const)

private theorem s5o_ampTaylorCoeff_succ (f : ℂ → ℂ) (k : ℕ) :
    ampTaylorCoeff f (k + 1) = (((k + 1 : ℕ) : ℂ))⁻¹ * ampTaylorCoeff (deriv f) k := by
  unfold ampTaylorCoeff
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv, smul_eq_mul, smul_eq_mul,
    mul_assoc]

private theorem s5o_jetTrunc_succ_eq_zero_of_deriv [FT14S5OptCtx] (M : ℕ) (f : ℂ → ℂ)
    (hf0 : f 0 = 0) (hd : jetTrunc M (deriv f) = 0) :
    jetTrunc (M + 1) f = 0 := by
  rw [ft14j_jetTrunc_eq_zero_iff] at hd ⊢
  intro k hk
  cases k with
  | zero => simpa [ampTaylorCoeff] using hf0
  | succ m => rw [s5o_ampTaylorCoeff_succ, hd m (by omega), mul_zero]

private theorem s5o_jetTrunc_deriv_eq_zero_of_succ [FT14S5OptCtx] (M : ℕ) (f : ℂ → ℂ)
    (h : jetTrunc (M + 1) f = 0) : jetTrunc M (deriv f) = 0 := by
  rw [ft14j_jetTrunc_eq_zero_iff] at h ⊢
  intro k hk
  have h1 := h (k + 1) (by omega)
  rw [s5o_ampTaylorCoeff_succ] at h1
  exact (mul_eq_zero.1 h1).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)))

private theorem s5o_analyticAt_deriv_1d {f : ℂ → ℂ} {t₀ : ℂ} (hf : AnalyticAt ℂ f t₀) :
    AnalyticAt ℂ (deriv f) t₀ := by
  let ev : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  have hlin : AnalyticAt ℂ (fun t : ℂ => fderiv ℂ f t (1 : ℂ)) t₀ :=
    AnalyticAt.comp (g := ev) (f := fderiv ℂ f) (ev.analyticAt _) hf.fderiv
  refine hlin.congr ?_
  filter_upwards [hf.eventually_analyticAt] with t ht
  exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).deriv.symm

private theorem s5o_chain_deriv_comp [FT14S5OptCtx] {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ)
    (hH : AnalyticAt ℂ H (0, Y 0))
    (hY : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0) :
    (deriv (fun ε => H (ε, Y ε))) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ H (ε, Y ε) ((1 : ℂ), (0 : ι → ℂ)) +
        ∑ a : ι, deriv (fun s => Y s a) ε *
          fderiv ℂ H (ε, Y ε) ((0 : ℂ), Pi.single a (1 : ℂ)) := by
  have hYp : AnalyticAt ℂ Y 0 := AnalyticAt.pi hY
  have hpair : ContinuousAt (fun ε : ℂ => (ε, Y ε)) 0 := continuousAt_id.prodMk hYp.continuousAt
  have hevH : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ H (ε, Y ε) :=
    hpair.eventually hH.eventually_analyticAt
  have hevY : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a : ι, AnalyticAt ℂ (fun s => Y s a) ε := by
    rw [Filter.eventually_all]; exact fun a => (hY a).eventually_analyticAt
  filter_upwards [hevH, hevY] with ε hHε hYε
  have hYd : HasDerivAt Y (fun a => deriv (fun s => Y s a) ε) ε :=
    ft14j_hasDerivAt_pi fun a => (hYε a).differentiableAt.hasDerivAt
  have hpd : HasDerivAt (fun s => (s, Y s)) ((1 : ℂ), fun a => deriv (fun s => Y s a) ε) ε :=
    ft14j_hasDerivAt_prodMk (hasDerivAt_id ε) hYd
  have hcomp : HasDerivAt (fun s => H (s, Y s)) _ ε :=
    hHε.differentiableAt.hasFDerivAt.comp_hasDerivAt ε hpd
  rw [hcomp.deriv]
  have hdecomp : ((1 : ℂ), fun a => deriv (fun s => Y s a) ε) =
      ((1 : ℂ), (0 : ι → ℂ)) +
        ∑ a : ι, deriv (fun s => Y s a) ε • ((0 : ℂ), Pi.single a (1 : ℂ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext b
      simp only [Prod.snd_add, zero_add, Prod.snd_sum, Finset.sum_apply,
        Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdecomp, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]

/-- If `H(ε, x)` has vanishing `M`-jet in `ε` for every `x` in a neighborhood of `y 0`, then
`H(ε, y ε)` also has vanishing `M`-jet in `ε`. -/
private theorem s5o_jetTrunc_comp_zero_of_nhds [FT14S5OptCtx] {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (H : ℂ × (ι → ℂ) → ℂ) (y : ℂ → ι → ℂ)
    (hH : AnalyticAt ℂ H (0, y 0))
    (hy : ∀ a : ι, AnalyticAt ℂ (fun ε => y ε a) 0)
    (h0 : ∀ᶠ x in 𝓝 (y 0), jetTrunc M (fun ε => H (ε, x)) = 0) :
    jetTrunc M (fun ε => H (ε, y ε)) = 0 := by
  induction M generalizing H with
  | zero =>
    have h00 := h0.self_of_nhds
    have hv0 : H (0, y 0) = 0 := by
      have hr := congrArg (residue 0) h00
      rwa [C_6_jet_trunc_residue, map_zero] at hr
    rw [ft14j_jetTrunc_eq_zero_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [ampTaylorCoeff] using hv0
  | succ m ih =>
    have h00 := h0.self_of_nhds
    have hv0 : H (0, y 0) = 0 := by
      have hr := congrArg (residue (m + 1)) h00
      rwa [C_6_jet_trunc_residue, map_zero] at hr
    let Hε : ℂ × (ι → ℂ) → ℂ := fun p => fderiv ℂ H p ((1 : ℂ), (0 : ι → ℂ))
    let Ha : ι → ℂ × (ι → ℂ) → ℂ := fun a p => fderiv ℂ H p ((0 : ℂ), Pi.single a (1 : ℂ))
    have hHεA : AnalyticAt ℂ Hε (0, y 0) := by
      let ev : (ℂ × (ι → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ι → ℂ))
      exact AnalyticAt.comp (g := ev) (f := fderiv ℂ H) (ev.analyticAt _) hH.fderiv
    have hHaA : ∀ a : ι, AnalyticAt ℂ (Ha a) (0, y 0) := fun a => by
      let ev : (ℂ × (ι → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : ι → ℂ))
      exact AnalyticAt.comp (g := ev) (f := fderiv ℂ H) (ev.analyticAt _) hH.fderiv
    have hHε0 : ∀ᶠ x in 𝓝 (y 0), jetTrunc m (fun ε => Hε (ε, x)) = 0 := by
      have hH_ev : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ H (0, x) :=
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : ι → ℂ => ((0 : ℂ), x)) (y 0)).eventually
          hH.eventually_analyticAt
      filter_upwards [h0, hH_ev] with x hx hHx
      have hder_eq : (fun ε => Hε (ε, x)) =ᶠ[𝓝 (0 : ℂ)] deriv (fun ε => H (ε, x)) := by
        have hev := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
          hHx.eventually_analyticAt
        filter_upwards [hev] with ε hε
        have hd : HasDerivAt (fun s : ℂ => (s, x)) ((1 : ℂ), (0 : ι → ℂ)) ε :=
          ft14j_hasDerivAt_prodMk (hasDerivAt_id ε) (hasDerivAt_const ε x)
        exact (hε.differentiableAt.hasFDerivAt.comp_hasDerivAt ε hd).deriv.symm
      rw [ft14j_jetTrunc_congr m hder_eq]
      exact s5o_jetTrunc_deriv_eq_zero_of_succ m (fun ε => H (ε, x)) hx
    have hHa0 : ∀ a : ι, ∀ᶠ x in 𝓝 (y 0), jetTrunc m (fun ε => Ha a (ε, x)) = 0 := fun a =>
      (ft14j_jetTrunc_fderiv_zero (m + 1) H (y 0) hH h0 (Pi.single a 1)).mono fun x hx => by
        have hr := congrArg (restriction m) hx
        rwa [C_6_jet_trunc_truncate m (m + 1) (Nat.le_succ m), map_zero] at hr
    have hYp : AnalyticAt ℂ y 0 := AnalyticAt.pi hy
    have hHε_comp : AnalyticAt ℂ (fun ε => Hε (ε, y ε)) 0 :=
      AnalyticAt.comp (g := Hε) (f := fun ε => (ε, y ε)) hHεA (analyticAt_id.prod hYp)
    have hHa_comp : ∀ a : ι, AnalyticAt ℂ (fun ε => Ha a (ε, y ε)) 0 := fun a =>
      AnalyticAt.comp (g := Ha a) (f := fun ε => (ε, y ε)) (hHaA a) (analyticAt_id.prod hYp)
    have hder0 : jetTrunc m (deriv (fun ε => H (ε, y ε))) = 0 := by
      rw [ft14j_jetTrunc_congr m (s5o_chain_deriv_comp H y hH hy),
        ft14j_jetTrunc_add m hHε_comp (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          (s5o_analyticAt_deriv_1d (hy a)).fun_mul (hHa_comp a)),
        ih Hε hHεA hHε0, zero_add,
        ft14j_jetTrunc_sum m Finset.univ _ fun a _ =>
          (s5o_analyticAt_deriv_1d (hy a)).fun_mul (hHa_comp a)]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ft14j_jetTrunc_mul m (s5o_analyticAt_deriv_1d (hy a)) (hHa_comp a),
        ih (Ha a) (hHaA a) (hHa0 a), mul_zero]
    exact s5o_jetTrunc_succ_eq_zero_of_deriv m _ hv0 hder0

/-- 1-dimensional specialization of `s5o_jetTrunc_comp_zero_of_nhds` for scalar moving time `τ ε`. -/
private theorem s5o_jetTrunc_comp_zero_of_nhds_1d [FT14S5OptCtx] (M : ℕ)
    (H : ℂ × ℂ → ℂ) (τ : ℂ → ℂ)
    (hH : AnalyticAt ℂ H (0, τ 0)) (hτ : AnalyticAt ℂ τ 0)
    (h0 : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => H (ε, t)) = 0) :
    jetTrunc M (fun ε => H (ε, τ ε)) = 0 := by
  let H1 : ℂ × (Fin 1 → ℂ) → ℂ := fun p => H (p.1, p.2 0)
  let y : ℂ → Fin 1 → ℂ := fun ε _ => τ ε
  have hH1 : AnalyticAt ℂ H1 (0, y 0) :=
    AnalyticAt.comp (g := H) (f := fun p : ℂ × (Fin 1 → ℂ) => (p.1, p.2 0)) hH
      (analyticAt_fst.prod (AnalyticAt.comp (g := fun v : Fin 1 → ℂ => v 0) (f := Prod.snd)
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _)
        analyticAt_snd))
  have h01 : ∀ᶠ x : Fin 1 → ℂ in 𝓝 (y 0), jetTrunc M (fun ε => H1 (ε, x)) = 0 :=
    ((continuous_apply (0 : Fin 1)).continuousAt (x := y 0)).eventually h0
  exact s5o_jetTrunc_comp_zero_of_nhds M H1 y hH1 (fun _ => hτ) h01

/-! ## Section 2: Helper lemmas for `k5Jet1` and flat 3×3 invertibility -/

private theorem s5o_k5Multiplier_ne_zero {i j : K5Chart} {z : P9Pt} (hz : z ∈ k5Overlap i j) :
    k5Multiplier i j z ≠ 0 := by
  unfold k5Multiplier
  refine mul_ne_zero ?_ ?_
  · by_cases h1 : i.1 = j.1
    · simp [h1]
    · simp only [h1, ↓reduceIte]; exact inv_ne_zero (hz.1 h1)
  · by_cases h2 : i.2 = j.2
    · simp [h2]
    · simp only [h2, ↓reduceIte]; exact inv_ne_zero (hz.2 h2)

private theorem s5o_ft2Sign_ne_zero (j : K5Chart) : ft2Sign j ≠ 0 := by
  rcases j with ⟨_ | _, _ | _⟩ <;> simp [ft2Sign]

private theorem s5o_rayDir_other (j : K5Chart) (w : P9Pt) :
    ft2RayDir j w (p1Other j.2, p1Other j.1) = ft2Sign j := by
  rcases j with ⟨_ | _, _ | _⟩ <;> simp [ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]

private theorem s5o_metric_inv_grad_flat (i : K5Chart) (q : K5Dir) (a : Index) :
    (∑ b : Index, (FixedTangent.metric)⁻¹ a b *
      fderiv ℂ (fun y => ft2FlatScalar i y q) 0 (Pi.single b 1)) =
      ft2RayDir i ![0, 0, q 0, 0, q 1] a := by
  have hclm : (fun y => ft2FlatScalar i y q) = ⇑(ft2ScalarCLM i q) :=
    funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
  rw [hclm, ContinuousLinearMap.fderiv]
  have hinv : (FixedTangent.metric)⁻¹ = FixedTangent.metric :=
    Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
  rw [hinv]
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases a with ⟨a1, a2⟩ <;> fin_cases a1 <;> fin_cases a2 <;>
    simp [Fintype.sum_prod_type, FixedTangent.metric, epsilonLower,
      ft2ScalarCLM, ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]

private theorem s5o_rayDir_of_q (i : K5Chart) (z : P9Pt) :
    ft2RayDir i ![0, 0, z 2, 0, z 4] = ft2RayDir i z := rfl

private theorem s5o_k5Jet1_analyticAt {G : ℂ × MPt × K5Dir → ℂ} {ε₀ : ℂ} {x₀ : MPt} {q₀ : K5Dir}
    (hG : AnalyticAt ℂ G (ε₀, x₀, q₀)) (m : Fin 5) :
    AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
      k5Jet1 (fun q => G (v.1, v.2.1, q)) v.2.2 m) (ε₀, x₀, q₀) := by
  have hpd : ∀ s : Fin 2, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
      fderiv ℂ (fun q => G (v.1, v.2.1, q)) v.2.2 (Pi.single s 1)) (ε₀, x₀, q₀) := fun s => by
    let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((0 : MPt), (Pi.single s (1 : ℂ) : K5Dir)))
    have hlin : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
        fderiv ℂ G v ((0 : ℂ), ((0 : MPt), Pi.single s (1 : ℂ)))) (ε₀, x₀, q₀) :=
      AnalyticAt.comp (g := ev) (f := fderiv ℂ G) (ev.analyticAt _) hG.fderiv
    refine hlin.congr ?_
    filter_upwards [hG.eventually_analyticAt] with v hv
    have hcomp := hv.differentiableAt.hasFDerivAt.comp v.2.2
      ((hasFDerivAt_const (𝕜 := ℂ) v.1 v.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℂ) v.2.1 v.2.2).prodMk (hasFDerivAt_id v.2.2)))
    have hfd : fderiv ℂ (fun q => G (v.1, v.2.1, q)) v.2.2 = _ := hcomp.fderiv
    rw [hfd]; rfl
  have hq : ∀ s : Fin 2, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => v.2.2 s) (ε₀, x₀, q₀) := fun s =>
    AnalyticAt.comp (g := fun q : K5Dir => q s) (f := fun v : ℂ × MPt × K5Dir => v.2.2)
      ((ContinuousLinearMap.proj s : K5Dir →L[ℂ] ℂ).analyticAt q₀)
      (analyticAt_snd.comp analyticAt_snd)
  fin_cases m
  · exact hG.fun_sub ((hq 0).fun_mul (hpd 0))
  · exact hpd 0
  · exact hq 0
  · exact (hpd 1).fun_neg
  · exact hq 1

private theorem s5o_flat_k5Jet1 (j : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar j x) q =
      ![x (p1Hat j.2, p1Hat j.1) + q 1 * x (p1Hat j.2, p1Other j.1),
        x (p1Other j.2, p1Hat j.1) + q 1 * x (p1Other j.2, p1Other j.1),
        q 0,
        -(x (p1Hat j.2, p1Other j.1) + q 0 * x (p1Other j.2, p1Other j.1)),
        q 1] := by
  let π₀ := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) : K5Dir →L[ℂ] ℂ)
  let π₁ := (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2) : K5Dir →L[ℂ] ℂ)
  have hda := (((hasFDerivAt_const (𝕜 := ℂ) (x (p1Hat j.2, p1Hat j.1)) q).fun_add
    (π₀.hasFDerivAt.mul_const (x (p1Other j.2, p1Hat j.1)))).fun_add
    (π₁.hasFDerivAt.mul_const (x (p1Hat j.2, p1Other j.1)))).fun_add
    ((π₀.hasFDerivAt.fun_mul π₁.hasFDerivAt).mul_const (x (p1Other j.2, p1Other j.1)))
  have heq : fderiv ℂ (ft2FlatScalar j x) q = _ := hda.fderiv
  funext m; unfold k5Jet1; rw [heq]; fin_cases m <;> simp [ft2FlatScalar, π₀, π₁] <;> ring

private def s5oOtherThree (j : K5Chart) : Fin 3 → Index :=
  ![(p1Hat j.2, p1Hat j.1), (p1Other j.2, p1Hat j.1), (p1Hat j.2, p1Other j.1)]

private theorem s5o_index_cases (j : K5Chart) (a : Index) :
    a = (p1Other j.2, p1Other j.1) ∨
    a = s5oOtherThree j 0 ∨ a = s5oOtherThree j 1 ∨ a = s5oOtherThree j 2 := by
  rcases j with ⟨_ | _, _ | _⟩ <;> rcases a with ⟨a1, a2⟩ <;> fin_cases a1 <;> fin_cases a2 <;>
    simp [s5oOtherThree, p1Hat, p1Other]

private theorem s5o_mat3_det_ne_zero (q1 : ℂ) :
    (Matrix.of ![![(1 : ℂ), 0, q1], ![(0 : ℂ), 1, 0], ![(0 : ℂ), 0, -1]]).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  norm_num

private theorem s5o_jetTrunc_mat_mul [FT14S5OptCtx] {n : Type} [Fintype n] [DecidableEq n] (M : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0) :
    Matrix.of (fun i j => jetTrunc M (fun ε => (A ε * B ε) i j)) =
      Matrix.of (fun i j => jetTrunc M (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc M (fun ε => B ε i j)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [ft14j_jetTrunc_sum M Finset.univ (fun k ε => A ε i k * B ε k j)
    fun k _ => (hA i k).fun_mul (hB k j)]
  exact Finset.sum_congr rfl fun k _ => ft14j_jetTrunc_mul M (hA i k) (hB k j)

private theorem s5o_jetTrunc_mat_inv_mul_left [FT14S5OptCtx] {n : Type} [Fintype n] [DecidableEq n] (M : ℕ)
    (A : ℂ → Matrix n n ℂ) (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hdet : (A 0).det ≠ 0) :
    Matrix.of (fun i j => jetTrunc M (fun ε => (A ε)⁻¹ i j)) *
      Matrix.of (fun i j => jetTrunc M (fun ε => A ε i j)) = 1 := by
  have hAi : ∀ i j, AnalyticAt ℂ (fun ε => (A ε)⁻¹ i j) 0 :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet i j
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hdet
  rw [← s5o_jetTrunc_mat_mul M (fun ε => (A ε)⁻¹) A hAi hA]
  ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
  have heq : (fun ε => ((A ε)⁻¹ * A ε) i j) =ᶠ[𝓝 (0 : ℂ)] fun _ => if i = j then (1 : ℂ) else 0 :=
    hdet_ev.mono fun ε hε => by
      have hmul : (A ε)⁻¹ * A ε = 1 := Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.2 hε)
      exact (congrFun (congrFun hmul i) j).trans Matrix.one_apply
  rw [ft14j_jetTrunc_congr M heq, ft14j_jetTrunc_const]
  by_cases hij : i = j <;> simp [hij]

/-! ## Section 3: Modular S-5 optical core helpers -/

private def s5oVelI {N : ℕ} (next : GenerationStage (N + 1)) (K_base : SourceStageReadout) :
    ℂ → K5Chart → K5Chart → P9Pt → MPt := fun ε i j z a =>
  let y := K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0
  ∑ b : Index, (K_base.lift.auxMetric ε y)⁻¹ a b *
    fderiv ℂ (fun u => K_base.lift.graph ε i u ![z 2, z 4]) y (Pi.single b 1)

private def s5oVelJ {N : ℕ} (next : GenerationStage (N + 1)) (K_base : SourceStageReadout) :
    ℂ → K5Chart → K5Chart → P9Pt → MPt := fun ε i j z a =>
  let w := ft4PolyTransition next.point ε i j z
  let y := K_base.lift.rayPoint ε j w 0
  ∑ b : Index, (K_base.lift.auxMetric ε y)⁻¹ a b *
    fderiv ℂ (fun u => K_base.lift.graph ε j u ![w 2, w 4]) y (Pi.single b 1)

private def s5oMultC {N : ℕ} (next : GenerationStage (N + 1)) (K_base : SourceStageReadout) :
    ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε i j z =>
  let a₀ : Index := (p1Other j.2, p1Other j.1)
  s5oVelJ next K_base ε i j z a₀ / s5oVelI next K_base ε i j z a₀

private def s5oIdxM : Fin 3 → Fin 5 := ![0, 1, 3]

private def s5oPhiJ (K_base : SourceStageReadout) (j : K5Chart) :
    ℂ × MPt × K5Dir → Fin 3 → ℂ := fun p m =>
  k5Jet1 (K_base.lift.graph p.1 j p.2.1) p.2.2 (s5oIdxM m)

private def s5oDPhi {N : ℕ} (next : GenerationStage (N + 1)) (K_base : SourceStageReadout)
    (i j : K5Chart) (z : P9Pt) : ℂ → Fin 3 → Index → ℂ := fun ε m a =>
  fderiv ℂ (fun y => s5oPhiJ K_base j (ε, y, ![(ft4PolyTransition next.point ε i j z) 2,
    (ft4PolyTransition next.point ε i j z) 4]) m)
    (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) (Pi.single a 1)

private theorem s5o_geom_vel_c_spec [FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base) :
    let before0 : GenerationStage (N + 1) := { next with density := den_pre }
    let φ := ft4PolyTransition next.point
    (∀ (i j : K5Chart) (z : P9Pt), z ∈ next.overlap i j →
      z ∈ next.chart i ∧ z ∈ k5Overlap i j ∧ φ 0 i j z = k5Transition i j z ∧
      k5Transition i j z ∈ next.chart j ∧
      φ 0 i j z ∈ readoutRayBase before0 K_base j ∧
      K_base.lift.rayPoint 0 j (φ 0 i j z) 0 = ft2RayBase j (k5Transition i j z) ∧
      K_base.lift.rayPoint 0 j (φ 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n ∧
      K_base.lift.hitTime 0 i j z = ft2HitTime i j z ∧
      K_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀_n ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p.1 i j p.2) (0, z) ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0) (0, z)) ∧
    (∀ (i j : K5Chart) (z : P9Pt), z ∈ next.overlap i j →
      (∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => s5oVelI next K_base p.1 i j p.2 a) (0, z)) ∧
      (∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => s5oVelJ next K_base p.1 i j p.2 a) (0, z)) ∧
      s5oVelI next K_base 0 i j z = ft2RayDir i z ∧
      s5oVelJ next K_base 0 i j z = ft2RayDir j (k5Transition i j z)) ∧
    (∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => s5oMultC next K_base v.1 i j v.2) (0, z) ∧
      s5oMultC next K_base 0 i j z = k5Multiplier i j z) := by
  intro before0 φ
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀_n := hfit.1
  have hrdir : 1 < r_dir_n := hGraph.2.2.2.1
  have hres_pt := ft14_stage_point_residue next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1
    hGraph.2.2.2.2.2.1
  let V_i := s5oVelI next K_base
  let V_j := s5oVelJ next K_base
  let c_pre := s5oMultC next K_base
  have hgeom : ∀ (i j : K5Chart) (z : P9Pt) (hz : z ∈ next.overlap i j),
      z ∈ next.chart i ∧ z ∈ k5Overlap i j ∧ φ 0 i j z = k5Transition i j z ∧
      k5Transition i j z ∈ next.chart j ∧
      φ 0 i j z ∈ readoutRayBase before0 K_base j ∧
      K_base.lift.rayPoint 0 j (φ 0 i j z) 0 = ft2RayBase j (k5Transition i j z) ∧
      K_base.lift.rayPoint 0 j (φ 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n ∧
      K_base.lift.hitTime 0 i j z = ft2HitTime i j z ∧
      K_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀_n ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p.1 i j p.2) (0, z) ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0) (0, z) := by
    intro i j z hz
    have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
    have hz_k5 : z ∈ k5Overlap i j := hres_pt.1 i j z hz
    have hφ0 : φ 0 i j z = k5Transition i j z := hres_pt.2 i j z hz
    have hw_ch : k5Transition i j z ∈ next.chart j := by
      have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
        rw [← hφ0]; funext m; exact (ft14j_jetLift_zero (N + 1) _).symm
      exact (hGraph.1.2.1 j i).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 i j z hz).1)
    have hw_base : φ 0 i j z ∈ readoutRayBase before0 K_base j := by
      right; rw [Set.mem_iUnion]; refine ⟨i, z, hz, ?_⟩
      simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
    have hy0_eq : K_base.lift.rayPoint 0 j (φ 0 i j z) 0 = ft2RayBase j (k5Transition i j z) := by
      rw [hφ0]; exact hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j _ hw_ch
    have hy0_in : K_base.lift.rayPoint 0 j (φ 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n := by
      rw [hφ0]
      exact (ft14_flat_ray_eq before0 d_pre ft14LightConstBundle K_base hGraph hCan hw_ch
        (mem_ball_self hρ₀)).2
    have hτ0 : K_base.lift.hitTime 0 i j z = ft2HitTime i j z :=
      hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
    have hτ0_in : K_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀_n := by
      rw [hτ0, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
    have hφA : AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p.1 i j p.2) (0, z) :=
      AnalyticAt.pi fun m => by
        have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hz m
        rw [hCan.2.2.2.2.2.2.2.1] at hpt
        exact hpt.1
    have hyA : AnalyticAt ℂ (fun p : ℂ × P9Pt => K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0) (0, z) :=
      AnalyticAt.pi fun a =>
        AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => K_base.lift.rayPoint v.1 j v.2.1 v.2.2 a)
          (f := fun p : ℂ × P9Pt => (p.1, φ p.1 i j p.2, (0 : ℂ)))
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
          (analyticAt_fst.prod (hφA.prod analyticAt_const))
    exact ⟨hz_ch, hz_k5, hφ0, hw_ch, hw_base, hy0_eq, hy0_in, hτ0, hτ0_in, hφA, hyA⟩
  -- Analyticity and `ε = 0` values of `V_i`, `V_j`, and `c_pre`
  have hV_spec : ∀ (i j : K5Chart) (z : P9Pt) (hz : z ∈ next.overlap i j),
      (∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => V_i p.1 i j p.2 a) (0, z)) ∧
      (∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => V_j p.1 i j p.2 a) (0, z)) ∧
      V_i 0 i j z = ft2RayDir i z ∧
      V_j 0 i j z = ft2RayDir j (k5Transition i j z) := by
    intro i j z hz
    obtain ⟨hz_ch, hz_k5, hφ0, hw_ch, _, hy0_eq, hy0_in, _, _, hφA, hyA⟩ := hgeom i j z hz
    have hq_i_in : ‖(![z 2, z 4] : K5Dir)‖ < r_dir_n :=
      (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
        fin_cases s <;> [exact (hfit.2.1 i z hz_ch).1; exact (hfit.2.1 i z hz_ch).2.1]
    have hq_j_in : ‖(![(k5Transition i j z) 2, (k5Transition i j z) 4] : K5Dir)‖ < r_dir_n :=
      (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
        fin_cases s <;> [exact (hfit.2.1 j _ hw_ch).1; exact (hfit.2.1 j _ hw_ch).2.1]
    have hAuxA : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt =>
        K_base.lift.auxMetric p.1 (K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0) a b) (0, z) :=
      fun a b => AnalyticAt.comp (g := fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 a b)
        (f := fun p : ℂ × P9Pt => (p.1, K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0))
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hy0_in) a b)
        (analyticAt_fst.prod hyA)
    have hAuxDet : (K_base.lift.auxMetric 0 (K_base.lift.rayPoint 0 j (φ 0 i j z) 0)).det ≠ 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hy0_in)).1
    have hAuxInvA : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt =>
        (K_base.lift.auxMetric p.1 (K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0))⁻¹ a b) (0, z) :=
      fun a b => AnalyticMatrixInverse.analyticAt_inverse_component _ hAuxA hAuxDet a b
    have hfd_comp : ∀ (l : K5Chart) (qmap : ℂ × P9Pt → K5Dir),
        AnalyticAt ℂ qmap (0, z) → ‖qmap (0, z)‖ < r_dir_n →
        ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt =>
          fderiv ℂ (fun u => K_base.lift.graph p.1 l u (qmap p))
            (K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0) (Pi.single b 1)) (0, z) := by
      intro l qmap hqA hqnorm b
      have hG3 := hCan.2.2.2.2.2.2.2.2.2.2.1.1 l _ (by rw [hCan.1]; exact hy0_in) (qmap (0, z))
        (by rw [hCan.2.1]; exact hqnorm)
      let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))
      let m3 : ℂ × P9Pt → ℂ × MPt × K5Dir :=
        fun p => (p.1, K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0, qmap p)
      have hm3A : AnalyticAt ℂ m3 (0, z) := analyticAt_fst.prod (hyA.prod hqA)
      have hlin : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
          fderiv ℂ (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 l v.2.1 v.2.2) (m3 p)
            ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))) (0, z) :=
        AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
          fderiv ℂ (fun w : ℂ × MPt × K5Dir => K_base.lift.graph w.1 l w.2.1 w.2.2) v
            ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))) (f := m3)
          (AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) hG3.fderiv) hm3A
      refine hlin.congr ?_
      exact (hm3A.continuousAt.eventually hG3.eventually_analyticAt).mono fun p hp => by
        let y := K_base.lift.rayPoint p.1 j (φ p.1 i j p.2) 0
        have hp' : HasFDerivAt (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 l v.2.1 v.2.2) _
            (p.1, y, qmap p) := hp.differentiableAt.hasFDerivAt
        have hcomp := hp'.comp y
          ((hasFDerivAt_const (𝕜 := ℂ) p.1 y).prodMk
            ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℂ) (qmap p) y)))
        have hfd : fderiv ℂ (fun u => K_base.lift.graph p.1 l u (qmap p)) y = _ := hcomp.fderiv
        exact (congrArg (fun L => L (Pi.single b 1)) hfd).symm
    have hqiA : AnalyticAt ℂ (fun p : ℂ × P9Pt => (![p.2 2, p.2 4] : K5Dir)) (0, z) :=
      AnalyticAt.pi fun s => by
        fin_cases s
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := Prod.snd)
            ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z) analyticAt_snd
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := Prod.snd)
            ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z) analyticAt_snd
    have hqjA : AnalyticAt ℂ (fun p : ℂ × P9Pt => (![(φ p.1 i j p.2) 2, (φ p.1 i j p.2) 4] : K5Dir)) (0, z) :=
      AnalyticAt.pi fun s => by
        fin_cases s
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun p : ℂ × P9Pt => φ p.1 i j p.2)
            ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφA
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun p : ℂ × P9Pt => φ p.1 i j p.2)
            ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφA
    have hViA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => V_i p.1 i j p.2 a) (0, z) := fun a =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (hAuxInvA a b).fun_mul (hfd_comp i _ hqiA hq_i_in b)
    have hVjA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => V_j p.1 i j p.2 a) (0, z) := fun a =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (hAuxInvA a b).fun_mul (hfd_comp j _ hqjA (by rw [hφ0]; exact hq_j_in) b)
    have hAux0 : K_base.lift.auxMetric 0 (K_base.lift.rayPoint 0 j (φ 0 i j z) 0) = FixedTangent.metric :=
      ft14_auxMetric_zero_eq_flat before0 d_pre ft14LightConstBundle K_base hGraph hCan hy0_in
    have hG0_ev : ∀ (l : K5Chart) (q : K5Dir),
        (fun u => K_base.lift.graph 0 l u q) =ᶠ[𝓝 (K_base.lift.rayPoint 0 j (φ 0 i j z) 0)]
          fun u => ft2FlatScalar l u q := fun l q =>
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy0_in) fun u hu => by
        rw [hCan.2.2.2.1]
        show jetLift (N + 1) (next.graph l u q) 0 = ft2FlatScalar l u q
        rw [ft14j_jetLift_zero]
        exact hGraph.2.2.2.2.2.2.2.1 l u hu q
    have hfd_flat : ∀ (l : K5Chart) (q : K5Dir) (b : Index),
        fderiv ℂ (fun u => K_base.lift.graph 0 l u q) (K_base.lift.rayPoint 0 j (φ 0 i j z) 0)
          (Pi.single b 1) = fderiv ℂ (fun u => ft2FlatScalar l u q) 0 (Pi.single b 1) := by
      intro l q b
      rw [(hG0_ev l q).fderiv_eq (𝕜 := ℂ)]
      have hclm : (fun u => ft2FlatScalar l u q) = ⇑(ft2ScalarCLM l q) :=
        funext fun u => by simp [ft2ScalarCLM, ft2FlatScalar]
      rw [hclm, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    have hVi0 : V_i 0 i j z = ft2RayDir i z := by
      funext a; dsimp only [V_i, s5oVelI]; rw [hAux0]
      refine (Finset.sum_congr rfl fun b _ =>
        congrArg ((FixedTangent.metric)⁻¹ a b * ·) (hfd_flat i ![z 2, z 4] b)).trans ?_
      exact (s5o_metric_inv_grad_flat i ![z 2, z 4] a).trans (congrFun (s5o_rayDir_of_q i z) a)
    have hVj0 : V_j 0 i j z = ft2RayDir j (k5Transition i j z) := by
      funext a; dsimp only [V_j, s5oVelJ]; rw [hAux0]
      refine (Finset.sum_congr rfl fun b _ =>
        congrArg ((FixedTangent.metric)⁻¹ a b * ·) (hfd_flat j ![(φ 0 i j z) 2, (φ 0 i j z) 4] b)).trans ?_
      rw [hφ0]
      exact (s5o_metric_inv_grad_flat j ![(k5Transition i j z) 2, (k5Transition i j z) 4] a).trans
        (congrFun (s5o_rayDir_of_q j (k5Transition i j z)) a)
    exact ⟨hViA, hVjA, hVi0, hVj0⟩
  have hc_spec : ∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧
      c_pre 0 i j z = k5Multiplier i j z := by
    intro i j z hz
    obtain ⟨_, hz_k5, _, _, _, _, _, _, _, _, _⟩ := hgeom i j z hz
    obtain ⟨hViA, hVjA, hVi0, hVj0⟩ := hV_spec i j z hz
    let a₀ : Index := (p1Other j.2, p1Other j.1)
    have hmul : ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z :=
      ft14_flat_rayDir_mul i j z hz_k5
    have hVi0_a0 : V_i 0 i j z a₀ = ft2Sign j / k5Multiplier i j z := by
      have h1 := congrFun hmul a₀
      rw [s5o_rayDir_other j (k5Transition i j z), Pi.smul_apply, smul_eq_mul] at h1
      rw [hVi0]
      have hm0 := s5o_k5Multiplier_ne_zero hz_k5
      field_simp [hm0]; linear_combination h1.symm
    have hVi0_ne : V_i 0 i j z a₀ ≠ 0 := by
      rw [hVi0_a0]; exact div_ne_zero (s5o_ft2Sign_ne_zero j) (s5o_k5Multiplier_ne_zero hz_k5)
    have hVj0_a0 : V_j 0 i j z a₀ = ft2Sign j := by
      rw [hVj0]; exact s5o_rayDir_other j (k5Transition i j z)
    refine ⟨(hVjA a₀).fun_div (hViA a₀) hVi0_ne, ?_⟩
    change V_j 0 i j z a₀ / V_i 0 i j z a₀ = k5Multiplier i j z
    rw [hVj0_a0, hVi0_a0]
    have hs0 := s5o_ft2Sign_ne_zero j
    have hm0 := s5o_k5Multiplier_ne_zero hz_k5
    field_simp [hs0, hm0]
  exact ⟨hgeom, hV_spec, hc_spec⟩

private theorem s5o_vel_i_eq [FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ next.overlap i j)
    (hz_ch : z ∈ next.chart i)
    (hy0_in : K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n)
    (hτ0_in : K_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀_n)
    (hτA : AnalyticAt ℂ (fun ε => K_base.lift.hitTime ε i j z) 0)
    (hxi_A : ∀ t ∈ ball (0 : ℂ) ρ₀_n, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => K_base.lift.rayPoint v.1 i z v.2 a) (0, t))
    (hland : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => K_base.lift.rayPoint ε i z (K_base.lift.hitTime ε i j z) a) =
        jetTrunc (N + 1) (fun ε => K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0 a))
    (hxiτ_0 : K_base.lift.rayPoint 0 i z (K_base.lift.hitTime 0 i j z) =
      K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0)
    (hxiτ_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => K_base.lift.rayPoint ε i z (K_base.lift.hitTime ε i j z) a) 0)
    (hxj0_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0 a) 0)
    (hvi_coord : ∀ a : Index,
      (fun ε => deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (fun t => K_base.lift.rayPoint ε i z t a) (K_base.lift.hitTime ε i j z))
    (hvi_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) 0) :
    ∀ a : Index,
      jetTrunc (N + 1) (fun ε => deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) =
        jetTrunc (N + 1) (fun ε => s5oVelI next K_base ε i j z a) := by
  let before0 : GenerationStage (N + 1) := { next with density := den_pre }
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hrdir : 1 < r_dir_n := hGraph.2.2.2.1
  let x_i : ℂ → ℂ → MPt := fun ε t => K_base.lift.rayPoint ε i z t
  let x_j : ℂ → ℂ → MPt := fun ε s => K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) s
  let τ : ℂ → ℂ := fun ε => K_base.lift.hitTime ε i j z
  let v_i : ℂ → MPt := fun ε => deriv (x_i ε) (τ ε)
  have hxiτ_0' : x_i 0 (τ 0) = x_j 0 0 := hxiτ_0
  have hq_i_in : ‖(![z 2, z 4] : K5Dir)‖ < r_dir_n :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
      fin_cases s <;> [exact (hfit.2.1 i z hz_ch).1; exact (hfit.2.1 i z hz_ch).2.1]
  let Gi_fd : ℂ × MPt → Index → ℂ := fun p b =>
    fderiv ℂ (fun u => K_base.lift.graph p.1 i u ![z 2, z 4]) p.2 (Pi.single b 1)
  have hGi_fdA : ∀ y ∈ ball (0 : MPt) r_pt_n, ∀ b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => Gi_fd p b) (0, y) := fun y hy b => by
    have hG3 := hCan.2.2.2.2.2.2.2.2.2.2.1.1 i y (by rw [hCan.1]; exact hy) ![z 2, z 4]
      (by rw [hCan.2.1]; exact hq_i_in)
    let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))
    let m3 : ℂ × MPt → ℂ × MPt × K5Dir := fun p => (p.1, p.2, ![z 2, z 4])
    have hm3A : AnalyticAt ℂ m3 (0, y) := analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
    have hlin : AnalyticAt ℂ (fun p : ℂ × MPt =>
        fderiv ℂ (fun w : ℂ × MPt × K5Dir => K_base.lift.graph w.1 i w.2.1 w.2.2) (m3 p)
          ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))) (0, y) :=
      AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
        fderiv ℂ (fun w : ℂ × MPt × K5Dir => K_base.lift.graph w.1 i w.2.1 w.2.2) v
          ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))) (f := m3)
        (AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) hG3.fderiv) hm3A
    refine hlin.congr ?_
    exact (hm3A.continuousAt.eventually hG3.eventually_analyticAt).mono fun p hp => by
      have hp' : HasFDerivAt (fun w : ℂ × MPt × K5Dir => K_base.lift.graph w.1 i w.2.1 w.2.2) _
          (p.1, p.2, ![z 2, z 4]) := hp.differentiableAt.hasFDerivAt
      have hcomp := hp'.comp p.2
        ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk
          ((hasFDerivAt_id p.2).prodMk (hasFDerivAt_const (𝕜 := ℂ) (![z 2, z 4] : K5Dir) p.2)))
      have hfd : fderiv ℂ (fun u => K_base.lift.graph p.1 i u ![z 2, z 4]) p.2 = _ := hcomp.fderiv
      dsimp only [Gi_fd]; rw [hfd]; rfl
  let V_i_pt : ℂ × MPt → MPt := fun p a =>
    ∑ b : Index, (K_base.lift.auxMetric p.1 p.2)⁻¹ a b * Gi_fd p b
  have hViptA : ∀ y ∈ ball (0 : MPt) r_pt_n, ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => V_i_pt p a) (0, y) := fun y hy a => by
    have hAA := fun p q => hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 y (by rw [hCan.1]; exact hy) p q
    have hDet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
    exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component _ hAA hDet a b).fun_mul (hGi_fdA y hy b)
  intro a
  have hvel_t : ∀ t ∈ ball (0 : ℂ) ρ₀_n,
      jetTrunc (N + 1) (fun ε => deriv (fun s => x_i ε s a) t - V_i_pt (ε, x_i ε t) a) = 0 := by
    intro t ht
    have hxt_in : x_i 0 t ∈ ball (0 : MPt) r_pt_n :=
      (ft14_flat_ray_eq before0 d_pre ft14LightConstBundle K_base hGraph hCan hz_ch ht).2
    have hx_eps : ∀ c : Index, AnalyticAt ℂ (fun ε => x_i ε t c) 0 := fun c =>
      AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2 c) (f := fun ε => (ε, t))
        (hxi_A t ht c) (analyticAt_id.prod analyticAt_const)
    have hdeq : (fun ε => deriv (fun s => x_i ε s a) t) =ᶠ[𝓝 (0 : ℂ)] fun ε => deriv (x_i ε) t a := by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun s => x_i ε s c) t := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          (hxi_A t ht c).eventually_analyticAt).mono fun ε hε =>
            AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2 c) (f := fun s => (ε, s)) hε
              (analyticAt_const.prod analyticAt_id)
      exact hev.mono fun ε hε =>
        (congrFun (ft14j_hasDerivAt_pi fun c => (hε c).differentiableAt.hasDerivAt).deriv a).symm
    have hxd_eps : ∀ c : Index, AnalyticAt ℂ (fun ε => deriv (x_i ε) t c) 0 := fun c => by
      have h1 : AnalyticAt ℂ (fun ε => deriv (fun s => x_i ε s c) t) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s => x_i v.1 s c) v.2)
          (f := fun ε => (ε, t)) (ft14j_analyticAt_deriv_snd (hxi_A t ht c))
          (analyticAt_id.prod analyticAt_const)
      refine h1.congr ?_
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ d : Index, AnalyticAt ℂ (fun s => x_i ε s d) t := by
        rw [Filter.eventually_all]; intro d
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          (hxi_A t ht d).eventually_analyticAt).mono fun ε hε =>
            AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2 d) (f := fun s => (ε, s)) hε
              (analyticAt_const.prod analyticAt_id)
      exact hev.mono fun ε hε =>
        (congrFun (ft14j_hasDerivAt_pi fun d => (hε d).differentiableAt.hasDerivAt).deriv c).symm
    have hAx_eps : ∀ p q : Index, AnalyticAt ℂ (fun ε => K_base.lift.auxMetric ε (x_i ε t) p q) 0 :=
      fun p q => AnalyticAt.comp (g := fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 p q)
        (f := fun ε => (ε, x_i ε t))
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hxt_in) p q)
        (analyticAt_id.prod (AnalyticAt.pi hx_eps))
    have hAdet : (K_base.lift.auxMetric 0 (x_i 0 t)).det ≠ 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hxt_in)).1
    have hAix_eps : ∀ p q : Index, AnalyticAt ℂ (fun ε => (K_base.lift.auxMetric ε (x_i ε t))⁻¹ p q) 0 :=
      fun p q => AnalyticMatrixInverse.analyticAt_inverse_component _ hAx_eps hAdet p q
    have hGifd_eps : ∀ b : Index, AnalyticAt ℂ (fun ε => Gi_fd (ε, x_i ε t) b) 0 := fun b =>
      AnalyticAt.comp (g := fun p : ℂ × MPt => Gi_fd p b) (f := fun ε => (ε, x_i ε t))
        (hGi_fdA _ hxt_in b) (analyticAt_id.prod (AnalyticAt.pi hx_eps))
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (K_base.lift.auxMetric ε (x_i ε t)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det _ hAx_eps).continuousAt.eventually_ne hAdet
    have h1 : (fun ε => deriv (x_i ε) t a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ b : Index, (K_base.lift.auxMetric ε (x_i ε t))⁻¹ a b *
          metricPair (K_base.lift.auxMetric ε (x_i ε t)) (deriv (x_i ε) t) (Pi.single b 1) := by
      refine hdet_ev.mono fun ε hε => ?_
      have hmp : ∀ b : Index, metricPair (K_base.lift.auxMetric ε (x_i ε t))
          (deriv (x_i ε) t) (Pi.single b 1) =
          ∑ c : Index, K_base.lift.auxMetric ε (x_i ε t) b c * deriv (x_i ε) t c := fun b => by
        simp only [metricPair, dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [Pi.single_eq_same, mul_one]
          rw [hCan.2.2.2.2.2.1, ft14_trialMetricOfGraph_symm _ ε _ c b, mul_comm]
        · intro e _ heb; simp [Pi.single_eq_of_ne heb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      simp_rw [hmp]
      calc deriv (x_i ε) t a
          = ∑ c : Index, (if a = c then (1 : ℂ) else 0) * deriv (x_i ε) t c := by simp
        _ = ∑ c : Index, (∑ b : Index, (K_base.lift.auxMetric ε (x_i ε t))⁻¹ a b *
              K_base.lift.auxMetric ε (x_i ε t) b c) * deriv (x_i ε) t c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have hm : (∑ b : Index, (K_base.lift.auxMetric ε (x_i ε t))⁻¹ a b *
                  K_base.lift.auxMetric ε (x_i ε t) b c) =
                  ((K_base.lift.auxMetric ε (x_i ε t))⁻¹ * K_base.lift.auxMetric ε (x_i ε t)) a c := rfl
              have hmul := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hε)
              rw [hm.trans ((congrFun (congrFun hmul a) c).trans Matrix.one_apply)]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hmpA : ∀ b : Index, AnalyticAt ℂ (fun ε =>
        metricPair (K_base.lift.auxMetric ε (x_i ε t)) (deriv (x_i ε) t) (Pi.single b 1)) 0 := fun b => by
      have e : (fun ε => metricPair (K_base.lift.auxMetric ε (x_i ε t)) (deriv (x_i ε) t) (Pi.single b 1)) =
          fun ε => ∑ c : Index, deriv (x_i ε) t c * K_base.lift.auxMetric ε (x_i ε t) c b := funext fun ε => by
        simp only [metricPair, dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro e _ heb; simp [Pi.single_eq_of_ne heb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      rw [e]; exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hxd_eps c).fun_mul (hAx_eps c b)
    have hV_eps : AnalyticAt ℂ (fun ε => V_i_pt (ε, x_i ε t) a) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAix_eps a b).fun_mul (hGifd_eps b)
    have hdt_eps : AnalyticAt ℂ (fun ε => deriv (fun s => x_i ε s a) t) 0 :=
      (hxd_eps a).congr hdeq.symm
    rw [ft14j_jetTrunc_sub (N + 1) hdt_eps hV_eps, ft14j_jetTrunc_congr (N + 1) (hdeq.trans h1),
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun b _ => (hAix_eps a b).fun_mul (hmpA b)),
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun b _ => (hAix_eps a b).fun_mul (hGifd_eps b))]
    refine sub_eq_zero.2 (Finset.sum_congr rfl fun b _ => ?_)
    rw [ft14j_jetTrunc_mul (N + 1) (hAix_eps a b) (hmpA b),
      ft14j_jetTrunc_mul (N + 1) (hAix_eps a b) (hGifd_eps b)]
    have hray := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.1 t
      (by rw [hCan.2.2.1]; exact ht) (Pi.single b 1)
    rw [hCan.2.2.2.2.2.2.2.2.1] at hray
    rw [hray]
  have hAt : AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (fun s => x_i v.1 s a) v.2 - V_i_pt (v.1, x_i v.1 v.2) a)
      (0, τ 0) :=
    (ft14j_analyticAt_deriv_snd (hxi_A (τ 0) hτ0_in a)).fun_sub
      (AnalyticAt.comp (g := fun p : ℂ × MPt => V_i_pt p a) (f := fun v : ℂ × ℂ => (v.1, x_i v.1 v.2))
        (hViptA _ (by dsimp only; rw [hxiτ_0']; exact hy0_in) a) (analyticAt_fst.prod (AnalyticAt.pi (hxi_A (τ 0) hτ0_in))))
  have hcomp0 := s5o_jetTrunc_comp_zero_of_nhds_1d (N + 1) _ τ hAt hτA
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) hvel_t)
  have hV_τ_A : AnalyticAt ℂ (fun ε => V_i_pt (ε, x_i ε (τ ε)) a) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => V_i_pt p a) (f := fun ε => (ε, x_i ε (τ ε)))
      (hViptA _ (by rw [hxiτ_0']; exact hy0_in) a) (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
  have h1 : jetTrunc (N + 1) (fun ε => v_i ε a) = jetTrunc (N + 1) (fun ε => V_i_pt (ε, x_i ε (τ ε)) a) := by
    rw [ft14j_jetTrunc_sub (N + 1) ((hvi_A a).congr (hvi_coord a)) hV_τ_A] at hcomp0
    rw [ft14j_jetTrunc_congr (N + 1) (hvi_coord a)]
    exact sub_eq_zero.1 hcomp0
  rw [h1]
  exact C_6_jet_multivariate_comp_inner Index (N + 1) (fun p => V_i_pt p a)
    (fun ε => x_i ε (τ ε)) (fun ε => x_j ε 0) (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hxj0_A)
    (hViptA _ (by rw [hxiτ_0']; exact hy0_in) a) (funext hland)

private def s5oVelJW (K_base : SourceStageReadout) (j : K5Chart) : ℂ × P9Pt → MPt := fun p a =>
  let y := K_base.lift.rayPoint p.1 j p.2 0
  ∑ b : Index, (K_base.lift.auxMetric p.1 y)⁻¹ a b *
    fderiv ℂ (fun u => K_base.lift.graph p.1 j u ![p.2 2, p.2 4]) y (Pi.single b 1)

private theorem s5o_vel_j_w_analytic {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base)
    {i j : K5Chart} {z : P9Pt}
    (hφ0 : ft4PolyTransition next.point 0 i j z = k5Transition i j z)
    (hw_ch : k5Transition i j z ∈ next.chart j)
    (hw_base : ft4PolyTransition next.point 0 i j z ∈ readoutRayBase { next with density := den_pre } K_base j)
    (hy0_in : K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n) :
    ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => s5oVelJW K_base j p a)
      (0, ft4PolyTransition next.point 0 i j z) := by
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hrdir : 1 < r_dir_n := hGraph.2.2.2.1
  let φ := ft4PolyTransition next.point
  have hφ0' : φ 0 i j z = k5Transition i j z := hφ0
  have hq_j_in : ‖(![(k5Transition i j z) 2, (k5Transition i j z) 4] : K5Dir)‖ < r_dir_n :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
      fin_cases s <;> [exact (hfit.2.1 j _ hw_ch).1; exact (hfit.2.1 j _ hw_ch).2.1]
  have hywA : AnalyticAt ℂ (fun p : ℂ × P9Pt => K_base.lift.rayPoint p.1 j p.2 0) (0, φ 0 i j z) :=
    AnalyticAt.pi fun c =>
      AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => K_base.lift.rayPoint v.1 j v.2.1 v.2.2 c)
        (f := fun p : ℂ × P9Pt => (p.1, p.2, (0 : ℂ)))
        ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 c)
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hAuxwA : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt =>
      K_base.lift.auxMetric p.1 (K_base.lift.rayPoint p.1 j p.2 0) a b) (0, φ 0 i j z) := fun a b =>
    AnalyticAt.comp (g := fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 a b)
      (f := fun p : ℂ × P9Pt => (p.1, K_base.lift.rayPoint p.1 j p.2 0))
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hy0_in) a b)
      (analyticAt_fst.prod hywA)
  have hDet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hy0_in)).1
  have hqwA : AnalyticAt ℂ (fun p : ℂ × P9Pt => (![p.2 2, p.2 4] : K5Dir)) (0, φ 0 i j z) :=
    AnalyticAt.pi fun s => by
      fin_cases s
      · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := Prod.snd)
          ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) analyticAt_snd
      · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := Prod.snd)
          ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) analyticAt_snd
  have hG3 := hCan.2.2.2.2.2.2.2.2.2.2.1.1 j _ (by rw [hCan.1]; exact hy0_in)
    ![(φ 0 i j z) 2, (φ 0 i j z) 4] (by rw [hCan.2.1, hφ0']; exact hq_j_in)
  have hfdwA : ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt =>
      fderiv ℂ (fun u => K_base.lift.graph p.1 j u ![p.2 2, p.2 4])
        (K_base.lift.rayPoint p.1 j p.2 0) (Pi.single b 1)) (0, φ 0 i j z) := fun b => by
    let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))
    let m3 : ℂ × P9Pt → ℂ × MPt × K5Dir := fun p => (p.1, K_base.lift.rayPoint p.1 j p.2 0, ![p.2 2, p.2 4])
    have hm3A : AnalyticAt ℂ m3 (0, φ 0 i j z) := analyticAt_fst.prod (hywA.prod hqwA)
    have hlin : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
        fderiv ℂ (fun w : ℂ × MPt × K5Dir => K_base.lift.graph w.1 j w.2.1 w.2.2) (m3 p)
          ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))) (0, φ 0 i j z) :=
      AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
        fderiv ℂ (fun w : ℂ × MPt × K5Dir => K_base.lift.graph w.1 j w.2.1 w.2.2) v
          ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))) (f := m3)
        (AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) hG3.fderiv) hm3A
    refine hlin.congr ?_
    exact (hm3A.continuousAt.eventually hG3.eventually_analyticAt).mono fun p hp => by
      let y := K_base.lift.rayPoint p.1 j p.2 0
      have hp' : HasFDerivAt (fun w : ℂ × MPt × K5Dir => K_base.lift.graph w.1 j w.2.1 w.2.2) _
          (p.1, y, ![p.2 2, p.2 4]) := hp.differentiableAt.hasFDerivAt
      have hcomp := hp'.comp y
        ((hasFDerivAt_const (𝕜 := ℂ) p.1 y).prodMk
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℂ) (![p.2 2, p.2 4] : K5Dir) y)))
      have hfd : fderiv ℂ (fun u => K_base.lift.graph p.1 j u ![p.2 2, p.2 4]) y = _ := hcomp.fderiv
      exact (congrArg (fun L => L (Pi.single b 1)) hfd).symm
  exact fun a => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component _ hAuxwA hDet a b).fun_mul (hfdwA b)

private theorem s5o_vel_j_eq [FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base)
    {i j : K5Chart} {z : P9Pt}
    (hφ0 : ft4PolyTransition next.point 0 i j z = k5Transition i j z)
    (hw_ch : k5Transition i j z ∈ next.chart j)
    (hw_base : ft4PolyTransition next.point 0 i j z ∈ readoutRayBase { next with density := den_pre } K_base j)
    (hy0_in : K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n)
    (hφ_eps : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j z) 0)
    (hVjA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => s5oVelJ next K_base p.1 i j p.2 a) (0, z))
    (hvj_coord : ∀ a : Index,
      (fun ε => deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (fun s => K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) s a) 0)
    (hvj_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) 0) :
    ∀ a : Index,
      jetTrunc (N + 1) (fun ε => deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) =
        jetTrunc (N + 1) (fun ε => s5oVelJ next K_base ε i j z a) := by
  let before0 : GenerationStage (N + 1) := { next with density := den_pre }
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀_n := hfit.1
  have hrdir : 1 < r_dir_n := hGraph.2.2.2.1
  let φ := ft4PolyTransition next.point
  let V_j := s5oVelJ next K_base
  let x_j : ℂ → ℂ → MPt := fun ε s => K_base.lift.rayPoint ε j (φ ε i j z) s
  let v_j : ℂ → MPt := fun ε => deriv (x_j ε) 0
  have hφ0' : φ 0 i j z = k5Transition i j z := hφ0
  have hchart_j_open : IsOpen (next.chart j) := by
    rw [← (hGraph.1.2.2.1 j).1]; exact (hGraph.1.2.1 j j).1
  let V_j_w : ℂ × P9Pt → MPt := s5oVelJW K_base j
  have hVjwA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => V_j_w p a) (0, φ 0 i j z) :=
    s5o_vel_j_w_analytic next den_pre d_pre hGraph K_base hCan hφ0 hw_ch hw_base hy0_in
  intro a
  have hvel_w : ∀ w ∈ next.chart j,
      jetTrunc (N + 1) (fun ε => deriv (fun s => K_base.lift.rayPoint ε j w s a) 0 - V_j_w (ε, w) a) = 0 := by
    intro w hw
    have hw_ov : w ∈ next.overlap j j := by rw [(hGraph.1.2.2.1 j).1]; exact hw
    have hxw_in : K_base.lift.rayPoint 0 j w 0 ∈ ball (0 : MPt) r_pt_n :=
      (ft14_flat_ray_eq before0 d_pre ft14LightConstBundle K_base hGraph hCan hw (mem_ball_self hρ₀)).2
    have hxw_A : ∀ c : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => K_base.lift.rayPoint v.1 j w v.2 c) (0, 0) :=
      fun c => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 j w (Or.inl hw) 0
        (by rw [hCan.2.2.1]; exact mem_ball_self hρ₀)).1 c
    have hxw_eps : ∀ c : Index, AnalyticAt ℂ (fun ε => K_base.lift.rayPoint ε j w 0 c) 0 := fun c =>
      AnalyticAt.comp (g := fun v : ℂ × ℂ => K_base.lift.rayPoint v.1 j w v.2 c)
        (f := fun ε => (ε, (0 : ℂ))) (hxw_A c) (analyticAt_id.prod analyticAt_const)
    have hdeq : (fun ε => deriv (fun s => K_base.lift.rayPoint ε j w s a) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (K_base.lift.rayPoint ε j w) 0 a := by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun s => K_base.lift.rayPoint ε j w s c) 0 := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
          (hxw_A c).eventually_analyticAt).mono fun ε hε =>
            AnalyticAt.comp (g := fun v : ℂ × ℂ => K_base.lift.rayPoint v.1 j w v.2 c)
              (f := fun s => (ε, s)) hε (analyticAt_const.prod analyticAt_id)
      exact hev.mono fun ε hε =>
        (congrFun (ft14j_hasDerivAt_pi fun c => (hε c).differentiableAt.hasDerivAt).deriv a).symm
    have hxd_eps : ∀ c : Index, AnalyticAt ℂ (fun ε => deriv (K_base.lift.rayPoint ε j w) 0 c) 0 := fun c => by
      have h1 : AnalyticAt ℂ (fun ε => deriv (fun s => K_base.lift.rayPoint ε j w s c) 0) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s => K_base.lift.rayPoint v.1 j w s c) v.2)
          (f := fun ε => (ε, (0 : ℂ))) (ft14j_analyticAt_deriv_snd (hxw_A c))
          (analyticAt_id.prod analyticAt_const)
      refine h1.congr ?_
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ d : Index, AnalyticAt ℂ (fun s => K_base.lift.rayPoint ε j w s d) 0 := by
        rw [Filter.eventually_all]; intro d
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
          (hxw_A d).eventually_analyticAt).mono fun ε hε =>
            AnalyticAt.comp (g := fun v : ℂ × ℂ => K_base.lift.rayPoint v.1 j w v.2 d)
              (f := fun s => (ε, s)) hε (analyticAt_const.prod analyticAt_id)
      exact hev.mono fun ε hε =>
        (congrFun (ft14j_hasDerivAt_pi fun d => (hε d).differentiableAt.hasDerivAt).deriv c).symm
    have hAx_eps : ∀ p q : Index, AnalyticAt ℂ (fun ε => K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0) p q) 0 :=
      fun p q => AnalyticAt.comp (g := fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 p q)
        (f := fun ε => (ε, K_base.lift.rayPoint ε j w 0))
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hxw_in) p q)
        (analyticAt_id.prod (AnalyticAt.pi hxw_eps))
    have hAdet : (K_base.lift.auxMetric 0 (K_base.lift.rayPoint 0 j w 0)).det ≠ 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hxw_in)).1
    have hAix_eps : ∀ p q : Index, AnalyticAt ℂ (fun ε => (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))⁻¹ p q) 0 :=
      fun p q => AnalyticMatrixInverse.analyticAt_inverse_component _ hAx_eps hAdet p q
    have hqw_in : ‖(![w 2, w 4] : K5Dir)‖ < r_dir_n :=
      (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
        fin_cases s <;> [exact (hfit.2.1 j w hw).1; exact (hfit.2.1 j w hw).2.1]
    have hfd_eps : ∀ b : Index, AnalyticAt ℂ (fun ε =>
        fderiv ℂ (fun u => K_base.lift.graph ε j u ![w 2, w 4]) (K_base.lift.rayPoint ε j w 0) (Pi.single b 1)) 0 :=
      fun b => by
        have hG3 := hCan.2.2.2.2.2.2.2.2.2.2.1.1 j _ (by rw [hCan.1]; exact hxw_in) ![w 2, w 4]
          (by rw [hCan.2.1]; exact hqw_in)
        let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))
        let m3 : ℂ → ℂ × MPt × K5Dir := fun ε => (ε, K_base.lift.rayPoint ε j w 0, ![w 2, w 4])
        have hm3A : AnalyticAt ℂ m3 0 := analyticAt_id.prod ((AnalyticAt.pi hxw_eps).prod analyticAt_const)
        have hlin : AnalyticAt ℂ (fun ε => fderiv ℂ (fun v : ℂ × MPt × K5Dir =>
            K_base.lift.graph v.1 j v.2.1 v.2.2) (m3 ε)
            ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))) 0 :=
          AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
            fderiv ℂ (fun u : ℂ × MPt × K5Dir => K_base.lift.graph u.1 j u.2.1 u.2.2) v
              ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))) (f := m3)
            (AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) hG3.fderiv) hm3A
        refine hlin.congr ?_
        exact (hm3A.continuousAt.eventually hG3.eventually_analyticAt).mono fun ε hε => by
          let y := K_base.lift.rayPoint ε j w 0
          have hε' : HasFDerivAt (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 j v.2.1 v.2.2) _
              (ε, y, ![w 2, w 4]) := hε.differentiableAt.hasFDerivAt
          have hcomp := hε'.comp y
            ((hasFDerivAt_const (𝕜 := ℂ) ε y).prodMk
              ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℂ) (![w 2, w 4] : K5Dir) y)))
          have hfd : fderiv ℂ (fun u => K_base.lift.graph ε j u ![w 2, w 4]) y = _ := hcomp.fderiv
          exact (congrArg (fun L => L (Pi.single b 1)) hfd).symm
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det _ hAx_eps).continuousAt.eventually_ne hAdet
    have h1 : (fun ε => deriv (K_base.lift.rayPoint ε j w) 0 a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ b : Index, (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))⁻¹ a b *
          metricPair (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))
            (deriv (K_base.lift.rayPoint ε j w) 0) (Pi.single b 1) := by
      refine hdet_ev.mono fun ε hε => ?_
      have hmp : ∀ b : Index, metricPair (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))
          (deriv (K_base.lift.rayPoint ε j w) 0) (Pi.single b 1) =
          ∑ c : Index, K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0) b c *
            deriv (K_base.lift.rayPoint ε j w) 0 c := fun b => by
        simp only [metricPair, dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [Pi.single_eq_same, mul_one]
          rw [hCan.2.2.2.2.2.1, ft14_trialMetricOfGraph_symm _ ε _ c b, mul_comm]
        · intro e _ heb; simp [Pi.single_eq_of_ne heb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      simp_rw [hmp]
      calc deriv (K_base.lift.rayPoint ε j w) 0 a
          = ∑ c : Index, (if a = c then (1 : ℂ) else 0) * deriv (K_base.lift.rayPoint ε j w) 0 c := by simp
        _ = ∑ c : Index, (∑ b : Index, (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))⁻¹ a b *
              K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0) b c) *
              deriv (K_base.lift.rayPoint ε j w) 0 c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have hm : (∑ b : Index, (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))⁻¹ a b *
                  K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0) b c) =
                  ((K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))⁻¹ *
                    K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0)) a c := rfl
              have hmul := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hε)
              rw [hm.trans ((congrFun (congrFun hmul a) c).trans Matrix.one_apply)]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hmpA : ∀ b : Index, AnalyticAt ℂ (fun ε =>
        metricPair (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))
          (deriv (K_base.lift.rayPoint ε j w) 0) (Pi.single b 1)) 0 := fun b => by
      have e : (fun ε => metricPair (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))
          (deriv (K_base.lift.rayPoint ε j w) 0) (Pi.single b 1)) =
          fun ε => ∑ c : Index, deriv (K_base.lift.rayPoint ε j w) 0 c *
            K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0) c b := funext fun ε => by
        simp only [metricPair, dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro e _ heb; simp [Pi.single_eq_of_ne heb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      rw [e]; exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hxd_eps c).fun_mul (hAx_eps c b)
    have hVw_eps : AnalyticAt ℂ (fun ε => V_j_w (ε, w) a) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAix_eps a b).fun_mul (hfd_eps b)
    have hLsum : jetTrunc (N + 1) (fun ε => deriv (fun s => K_base.lift.rayPoint ε j w s a) 0) =
        ∑ b : Index, jetTrunc (N + 1) (fun ε =>
          (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))⁻¹ a b *
            metricPair (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))
              (deriv (K_base.lift.rayPoint ε j w) 0) (Pi.single b 1)) :=
      (ft14j_jetTrunc_congr (N + 1) (hdeq.trans h1)).trans
        (ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun b _ => (hAix_eps a b).fun_mul (hmpA b)))
    have hVsum : jetTrunc (N + 1) (fun ε => V_j_w (ε, w) a) =
        ∑ b : Index, jetTrunc (N + 1) (fun ε =>
          (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))⁻¹ a b *
            fderiv ℂ (fun u => K_base.lift.graph ε j u ![w 2, w 4]) (K_base.lift.rayPoint ε j w 0) (Pi.single b 1)) :=
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun b _ => (hAix_eps a b).fun_mul (hfd_eps b))
    rw [ft14j_jetTrunc_sub (N + 1) ((hxd_eps a).congr hdeq.symm) hVw_eps, hLsum, hVsum]
    refine sub_eq_zero.2 (Finset.sum_congr rfl fun b _ => ?_)
    rw [ft14j_jetTrunc_mul (N + 1) (hAix_eps a b) (hmpA b),
      ft14j_jetTrunc_mul (N + 1) (hAix_eps a b) (hfd_eps b)]
    have hray := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 j j w hw_ov).2.2.2.1 0
      (by rw [hCan.2.2.1]; exact mem_ball_self hρ₀) (Pi.single b 1)
    rw [hCan.2.2.2.2.2.2.2.2.1] at hray
    rw [hray]
  have hAw : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
      deriv (fun s => K_base.lift.rayPoint p.1 j p.2 s a) 0 - V_j_w p a) (0, φ 0 i j z) := by
    have hR3 := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a
    have hR3' : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => K_base.lift.rayPoint p.1.1 j p.1.2 p.2 a)
        ((0, φ 0 i j z), 0) :=
      AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => K_base.lift.rayPoint v.1 j v.2.1 v.2.2 a)
        (f := fun p : (ℂ × P9Pt) × ℂ => (p.1.1, p.1.2, p.2)) hR3
        ((analyticAt_fst.comp analyticAt_fst).prod
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
    have hdA : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
        deriv (fun s => K_base.lift.rayPoint p.1 j p.2 s a) 0) (0, φ 0 i j z) :=
      AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ =>
          deriv (fun s => K_base.lift.rayPoint p.1.1 j p.1.2 s a) p.2)
        (f := fun p : ℂ × P9Pt => (p, (0 : ℂ))) (ft14j_analyticAt_deriv_snd hR3')
        (analyticAt_id.prod analyticAt_const)
    exact hdA.fun_sub (hVjwA a)
  have hcomp0_raw := s5o_jetTrunc_comp_zero_of_nhds (N + 1)
    (fun p : ℂ × P9Pt => deriv (fun s => K_base.lift.rayPoint p.1 j p.2 s a) 0 - V_j_w p a)
    (fun ε => φ ε i j z) hAw
    (fun m => AnalyticAt.comp (g := fun w : P9Pt => w m) (f := fun ε => φ ε i j z)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps)
    (Filter.eventually_of_mem (hchart_j_open.mem_nhds (hφ0'.symm ▸ hw_ch)) hvel_w)
  have hcomp0 : jetTrunc (N + 1) (fun ε => deriv (fun s => x_j ε s a) 0 - V_j ε i j z a) = 0 := hcomp0_raw
  have hVj_eps : AnalyticAt ℂ (fun ε => V_j ε i j z a) 0 := s5o_slice_eps (hVjA a)
  rw [ft14j_jetTrunc_sub (N + 1) ((hvj_A a).congr (hvj_coord a)) hVj_eps] at hcomp0
  rw [ft14j_jetTrunc_congr (N + 1) (hvj_coord a)]
  exact sub_eq_zero.1 hcomp0

private theorem s5o_dPhi_spec [FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base)
    {i j : K5Chart} {z : P9Pt}
    (hφ0 : ft4PolyTransition next.point 0 i j z = k5Transition i j z)
    (hw_ch : k5Transition i j z ∈ next.chart j)
    (hy0_in : K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n)
    (hφ_eps : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j z) 0)
    (hxj0_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0 a) 0) :
    let φ := ft4PolyTransition next.point
    let x_j : ℂ → ℂ → MPt := fun ε s => K_base.lift.rayPoint ε j (φ ε i j z) s
    AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 j v.2.1 v.2.2)
      (0, x_j 0 0, ![(φ 0 i j z) 2, (φ 0 i j z) 4]) ∧
    (∀ m : Fin 3, AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => s5oPhiJ K_base j p m)
      (0, x_j 0 0, ![(φ 0 i j z) 2, (φ 0 i j z) 4])) ∧
    (∀ (m : Fin 3) (a : Index), AnalyticAt ℂ (fun ε => s5oDPhi next K_base i j z ε m a) 0) ∧
    (∀ (m k : Fin 3), s5oDPhi next K_base i j z 0 m (s5oOtherThree j k) =
      (Matrix.of ![![(1 : ℂ), 0, (k5Transition i j z) 4], ![(0 : ℂ), 1, 0], ![(0 : ℂ), 0, -1]]) m k) := by
  intro φ x_j
  have hφ0' : φ 0 i j z = k5Transition i j z := hφ0
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hrdir : 1 < r_dir_n := hGraph.2.2.2.1
  have hq_j_in : ‖(![(k5Transition i j z) 2, (k5Transition i j z) 4] : K5Dir)‖ < r_dir_n :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
      fin_cases s <;> [exact (hfit.2.1 j _ hw_ch).1; exact (hfit.2.1 j _ hw_ch).2.1]
  have hGj3 : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 j v.2.1 v.2.2)
      (0, x_j 0 0, ![(φ 0 i j z) 2, (φ 0 i j z) 4]) :=
    hCan.2.2.2.2.2.2.2.2.2.2.1.1 j _ (by rw [hCan.1]; exact hy0_in) _ (by rw [hCan.2.1, hφ0']; exact hq_j_in)
  have hΦ_A : ∀ m : Fin 3, AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => s5oPhiJ K_base j p m)
      (0, x_j 0 0, ![(φ 0 i j z) 2, (φ 0 i j z) 4]) := fun m => s5o_k5Jet1_analyticAt hGj3 (s5oIdxM m)
  -- Partial derivative `D_x s5oPhiJ K_base j(ε, y(ε), q_j(ε), m, a)`
  have hdΦ_A : ∀ m : Fin 3, ∀ a : Index, AnalyticAt ℂ (fun ε => s5oDPhi next K_base i j z ε m a) 0 := fun m a => by
    let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single a (1 : ℂ) : MPt), (0 : K5Dir)))
    let m3 : ℂ → ℂ × MPt × K5Dir := fun ε => (ε, x_j ε 0, ![(φ ε i j z) 2, (φ ε i j z) 4])
    have hm3A : AnalyticAt ℂ m3 0 :=
      analyticAt_id.prod ((AnalyticAt.pi hxj0_A).prod (AnalyticAt.pi fun s => by
        fin_cases s
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun ε => φ ε i j z)
            ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun ε => φ ε i j z)
            ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps))
    have hlin : AnalyticAt ℂ (fun ε => fderiv ℂ (fun p => s5oPhiJ K_base j p m) (m3 ε)
        ((0 : ℂ), ((Pi.single a (1 : ℂ) : MPt), (0 : K5Dir)))) 0 :=
      AnalyticAt.comp (g := fun v => fderiv ℂ (fun p => s5oPhiJ K_base j p m) v
        ((0 : ℂ), ((Pi.single a (1 : ℂ) : MPt), (0 : K5Dir)))) (f := m3)
        (AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) (hΦ_A m).fderiv) hm3A
    refine hlin.congr ?_
    exact (hm3A.continuousAt.eventually (hΦ_A m).eventually_analyticAt).mono fun ε hε => by
      let y := x_j ε 0
      have hε' : HasFDerivAt (fun p => s5oPhiJ K_base j p m) _ (ε, y, ![(φ ε i j z) 2, (φ ε i j z) 4]) :=
        hε.differentiableAt.hasFDerivAt
      have hcomp := hε'.comp y
        ((hasFDerivAt_const (𝕜 := ℂ) ε y).prodMk
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℂ) (![(φ ε i j z) 2, (φ ε i j z) 4] : K5Dir) y)))
      have hfd : fderiv ℂ (fun u => s5oPhiJ K_base j (ε, u, ![(φ ε i j z) 2, (φ ε i j z) 4]) m) y = _ :=
        hcomp.fderiv
      exact (congrArg (fun L => L (Pi.single a 1)) hfd).symm
  -- Flat value of `s5oDPhi next K_base i j z 0 m (s5oOtherThree j k)` has determinant `-1 ≠ 0`
  have hdΦ_flat : ∀ (m k : Fin 3),
      s5oDPhi next K_base i j z 0 m (s5oOtherThree j k) =
        (Matrix.of ![![(1 : ℂ), 0, (k5Transition i j z) 4], ![(0 : ℂ), 1, 0], ![(0 : ℂ), 0, -1]]) m k := by
    intro m k
    have hG0_ev : (fun y => s5oPhiJ K_base j (0, y, ![(φ 0 i j z) 2, (φ 0 i j z) 4]) m) =ᶠ[𝓝 (x_j 0 0)]
        fun y => k5Jet1 (ft2FlatScalar j y) ![(k5Transition i j z) 2, (k5Transition i j z) 4] (s5oIdxM m) := by
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hy0_in) fun y hy => ?_
      have hq_eq : K_base.lift.graph 0 j y = ft2FlatScalar j y := funext fun q => by
        rw [hCan.2.2.2.1]
        show jetLift (N + 1) (next.graph j y q) 0 = ft2FlatScalar j y q
        rw [ft14j_jetLift_zero]
        exact hGraph.2.2.2.2.2.2.2.1 j y hy q
      dsimp only [s5oPhiJ]
      rw [hq_eq, hφ0']
    have hlin_f : (fun y : MPt => k5Jet1 (ft2FlatScalar j y)
        ![(k5Transition i j z) 2, (k5Transition i j z) 4] (s5oIdxM m)) =
        match m with
        | 0 => fun y => y (p1Hat j.2, p1Hat j.1) + (k5Transition i j z) 4 * y (p1Hat j.2, p1Other j.1)
        | 1 => fun y => y (p1Other j.2, p1Hat j.1) + (k5Transition i j z) 4 * y (p1Other j.2, p1Other j.1)
        | 2 => fun y => -(y (p1Hat j.2, p1Other j.1) + (k5Transition i j z) 2 * y (p1Other j.2, p1Other j.1)) := by
      funext y; rw [s5o_flat_k5Jet1]; fin_cases m <;> rfl
    dsimp only [s5oDPhi]
    rw [hG0_ev.fderiv_eq (𝕜 := ℂ), hlin_f]
    fin_cases m
    · have hclm : (fun y : MPt => y (p1Hat j.2, p1Hat j.1) + (k5Transition i j z) 4 * y (p1Hat j.2, p1Other j.1)) =
          ⇑((ContinuousLinearMap.proj (p1Hat j.2, p1Hat j.1) : MPt →L[ℂ] ℂ) +
            (k5Transition i j z) 4 • (ContinuousLinearMap.proj (p1Hat j.2, p1Other j.1) : MPt →L[ℂ] ℂ)) := rfl
      rw [hclm, ContinuousLinearMap.fderiv]
      rcases j with ⟨_ | _, _ | _⟩ <;> fin_cases k <;> simp [s5oOtherThree, p1Hat, p1Other]
    · have hclm : (fun y : MPt => y (p1Other j.2, p1Hat j.1) + (k5Transition i j z) 4 * y (p1Other j.2, p1Other j.1)) =
          ⇑((ContinuousLinearMap.proj (p1Other j.2, p1Hat j.1) : MPt →L[ℂ] ℂ) +
            (k5Transition i j z) 4 • (ContinuousLinearMap.proj (p1Other j.2, p1Other j.1) : MPt →L[ℂ] ℂ)) := rfl
      rw [hclm, ContinuousLinearMap.fderiv]
      rcases j with ⟨_ | _, _ | _⟩ <;> fin_cases k <;> simp [s5oOtherThree, p1Hat, p1Other]
    · have hclm : (fun y : MPt => -(y (p1Hat j.2, p1Other j.1) + (k5Transition i j z) 2 * y (p1Other j.2, p1Other j.1))) =
          ⇑(-((ContinuousLinearMap.proj (p1Hat j.2, p1Other j.1) : MPt →L[ℂ] ℂ) +
            (k5Transition i j z) 2 • (ContinuousLinearMap.proj (p1Other j.2, p1Other j.1) : MPt →L[ℂ] ℂ))) := rfl
      rw [hclm, ContinuousLinearMap.fderiv]
      rcases j with ⟨_ | _, _ | _⟩ <;> fin_cases k <;> simp [s5oOtherThree, p1Hat, p1Other]
  exact ⟨hGj3, hΦ_A, hdΦ_A, hdΦ_flat⟩

private theorem s5o_ker_j [FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base)
    {i j : K5Chart} {z : P9Pt}
    (hφ0 : ft4PolyTransition next.point 0 i j z = k5Transition i j z)
    (hw_ch : k5Transition i j z ∈ next.chart j)
    (hw_base : ft4PolyTransition next.point 0 i j z ∈ readoutRayBase { next with density := den_pre } K_base j)
    (hφ_eps : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j z) 0)
    (hxj_A : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ =>
      K_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2 a) (0, 0))
    (hxj0_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0 a) 0)
    (hΦ_A : ∀ m : Fin 3, AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => s5oPhiJ K_base j p m)
      (0, K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0,
        ![(ft4PolyTransition next.point 0 i j z) 2, (ft4PolyTransition next.point 0 i j z) 4])) :
    ∀ m : Fin 3,
      jetTrunc (N + 1) (fun ε => ∑ a : Index,
        s5oDPhi next K_base i j z ε m a *
          deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) = 0 := by
  have hρ₀ : 0 < ρ₀_n := hGraph.2.2.2.2.2.2.2.2.2.1
  let φ := ft4PolyTransition next.point
  let x_j : ℂ → ℂ → MPt := fun ε s => K_base.lift.rayPoint ε j (φ ε i j z) s
  let v_j : ℂ → MPt := fun ε => deriv (x_j ε) 0
  have hφ0' : φ 0 i j z = k5Transition i j z := hφ0
  intro m
  have hchart_j_open : IsOpen (next.chart j) := by
    rw [← (hGraph.1.2.2.1 j).1]; exact (hGraph.1.2.1 j j).1
  have hR3 := fun a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a
  have hS_A : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
      s5oPhiJ K_base j (v.1, K_base.lift.rayPoint v.1 j v.2.1 v.2.2, ![v.2.1 2, v.2.1 4]) m - v.2.1 (s5oIdxM m))
      (0, φ 0 i j z, 0) := by
    have hptA : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => K_base.lift.rayPoint v.1 j v.2.1 v.2.2)
        (0, φ 0 i j z, 0) := AnalyticAt.pi hR3
    have hqA : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => (![v.2.1 2, v.2.1 4] : K5Dir)) (0, φ 0 i j z, 0) :=
      AnalyticAt.pi fun s => by
        fin_cases s
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun v : ℂ × P9Pt × ℂ => v.2.1)
            ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _)
            (analyticAt_fst.comp analyticAt_snd)
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun v : ℂ × P9Pt × ℂ => v.2.1)
            ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _)
            (analyticAt_fst.comp analyticAt_snd)
    have hwmA : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => v.2.1 (s5oIdxM m)) (0, φ 0 i j z, 0) :=
      AnalyticAt.comp (g := fun w : P9Pt => w (s5oIdxM m)) (f := fun v : ℂ × P9Pt × ℂ => v.2.1)
        ((ContinuousLinearMap.proj (s5oIdxM m) : P9Pt →L[ℂ] ℂ).analyticAt _)
        (analyticAt_fst.comp analyticAt_snd)
    exact (AnalyticAt.comp (g := fun p => s5oPhiJ K_base j p m)
      (f := fun v : ℂ × P9Pt × ℂ => (v.1, K_base.lift.rayPoint v.1 j v.2.1 v.2.2, ![v.2.1 2, v.2.1 4]))
      (hΦ_A m) (analyticAt_fst.prod (hptA.prod hqA))).fun_sub hwmA
  obtain ⟨δ, hδ, hballS⟩ := Metric.mem_nhds_iff.1 hS_A.eventually_analyticAt
  have hU_open : IsOpen (next.chart j ∩ ball (φ 0 i j z) δ) := hchart_j_open.inter isOpen_ball
  have hU_mem : φ 0 i j z ∈ next.chart j ∩ ball (φ 0 i j z) δ :=
    ⟨hφ0'.symm ▸ hw_ch, mem_ball_self hδ⟩
  have h_for_s : ∀ s ∈ ball (0 : ℂ) (min δ ρ₀_n),
      jetTrunc (N + 1) (fun ε => s5oPhiJ K_base j (ε, x_j ε s, ![(φ ε i j z) 2, (φ ε i j z) 4]) m -
        φ ε i j z (s5oIdxM m)) = 0 := by
    intro s hs
    have hs_δ : s ∈ ball (0 : ℂ) δ := ball_subset_ball (min_le_left _ _) hs
    have hs_ρ : s ∈ ball (0 : ℂ) ρ₀_n := ball_subset_ball (min_le_right _ _) hs
    have hHsA : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
        s5oPhiJ K_base j (p.1, K_base.lift.rayPoint p.1 j p.2 s, ![p.2 2, p.2 4]) m - p.2 (s5oIdxM m))
        (0, φ 0 i j z) :=
      AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ =>
          s5oPhiJ K_base j (v.1, K_base.lift.rayPoint v.1 j v.2.1 v.2.2, ![v.2.1 2, v.2.1 4]) m - v.2.1 (s5oIdxM m))
        (f := fun p : ℂ × P9Pt => (p.1, p.2, s))
        (hballS (by
          rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
          exact max_lt (by simpa using hδ) (max_lt (by simpa using hδ) (by simpa using hs_δ))))
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    refine s5o_jetTrunc_comp_zero_of_nhds (N + 1)
      (fun p : ℂ × P9Pt => s5oPhiJ K_base j (p.1, K_base.lift.rayPoint p.1 j p.2 s, ![p.2 2, p.2 4]) m - p.2 (s5oIdxM m))
      (fun ε => φ ε i j z) hHsA
      (fun d => AnalyticAt.comp (g := fun w : P9Pt => w d) (f := fun ε => φ ε i j z)
        ((ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps) ?_
    refine Filter.eventually_of_mem (hU_open.mem_nhds hU_mem) fun w hw => ?_
    have hw_ov : w ∈ next.overlap j j := by rw [(hGraph.1.2.2.1 j).1]; exact hw.1
    have hinc := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 j j w hw_ov).2.2.1 s
      (by rw [hCan.2.2.1]; exact hs_ρ) (s5oIdxM m)
    rw [hCan.2.2.2.2.2.2.2.2.1] at hinc
    have hinc' : jetTrunc (N + 1) (fun ε => s5oPhiJ K_base j (ε, K_base.lift.rayPoint ε j w s, ![w 2, w 4]) m) =
        jetTrunc (N + 1) (fun _ : ℂ => w (s5oIdxM m)) := hinc
    have h1A : AnalyticAt ℂ (fun ε => s5oPhiJ K_base j (ε, K_base.lift.rayPoint ε j w s, ![w 2, w 4]) m) 0 := by
      have hmem : ((0 : ℂ), w, s) ∈ ball ((0 : ℂ), φ 0 i j z, (0 : ℂ)) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        exact max_lt (by simpa using hδ) (max_lt hw.2 (by simpa using hs_δ))
      have hAt := AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ =>
          s5oPhiJ K_base j (v.1, K_base.lift.rayPoint v.1 j v.2.1 v.2.2, ![v.2.1 2, v.2.1 4]) m - v.2.1 (s5oIdxM m))
        (f := fun ε : ℂ => (ε, w, s)) (hballS hmem)
        (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
      simpa using hAt.fun_add (analyticAt_const (v := w (s5oIdxM m)))
    rw [ft14j_jetTrunc_sub (N + 1) h1A analyticAt_const, hinc', sub_self]
  have hF2A : AnalyticAt ℂ (fun v : ℂ × ℂ =>
      s5oPhiJ K_base j (v.1, x_j v.1 v.2, ![(φ v.1 i j z) 2, (φ v.1 i j z) 4]) m - φ v.1 i j z (s5oIdxM m)) (0, 0) :=
    AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ =>
        s5oPhiJ K_base j (v.1, K_base.lift.rayPoint v.1 j v.2.1 v.2.2, ![v.2.1 2, v.2.1 4]) m - v.2.1 (s5oIdxM m))
      (f := fun v : ℂ × ℂ => (v.1, φ v.1 i j z, v.2)) hS_A
      (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst) hφ_eps
        analyticAt_fst).prod analyticAt_snd))
  have hd0 := ft14j_jetTrunc_deriv_snd_congr (N + 1) hF2A analyticAt_const
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (lt_min hδ hρ₀))) fun s hs => by
      rw [h_for_s s hs, ft14j_jetTrunc_zero])
  rw [show deriv (fun _ : ℂ => (0 : ℂ)) 0 = 0 from deriv_const 0 0, ft14j_jetTrunc_zero] at hd0
  rw [← hd0]
  refine ft14j_jetTrunc_congr (N + 1) ?_
  have hev1 := ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
    ((AnalyticAt.pi hxj_A).eventually_analyticAt))
  have hmap3 : AnalyticAt ℂ (fun ε => (ε, x_j ε 0, ![(φ ε i j z) 2, (φ ε i j z) 4])) 0 :=
    analyticAt_id.prod ((AnalyticAt.pi hxj0_A).prod (AnalyticAt.pi fun s => by
      fin_cases s
      · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun ε => φ ε i j z)
          ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps
      · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun ε => φ ε i j z)
          ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps))
  have hev2 := hmap3.continuousAt.eventually (hΦ_A m).eventually_analyticAt
  filter_upwards [hev1, hev2] with ε h1ε h2ε
  have hxj_diff : DifferentiableAt ℂ (x_j ε) 0 :=
    (AnalyticAt.comp (g := fun v : ℂ × ℂ => x_j v.1 v.2) (f := fun s : ℂ => (ε, s)) h1ε
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hΦ_diff : DifferentiableAt ℂ (fun y => s5oPhiJ K_base j (ε, y, ![(φ ε i j z) 2, (φ ε i j z) 4]) m) (x_j ε 0) :=
    (AnalyticAt.comp (g := fun p => s5oPhiJ K_base j p m)
      (f := fun y : MPt => (ε, y, ![(φ ε i j z) 2, (φ ε i j z) 4])) h2ε
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))).differentiableAt
  have hcomp : HasDerivAt (fun s => s5oPhiJ K_base j (ε, x_j ε s, ![(φ ε i j z) 2, (φ ε i j z) 4]) m -
      φ ε i j z (s5oIdxM m)) _ 0 :=
    (hΦ_diff.hasFDerivAt.comp_hasDerivAt 0 hxj_diff.hasDerivAt).sub
      (hasDerivAt_const (0 : ℂ) (φ ε i j z (s5oIdxM m)))
  rw [sub_zero] at hcomp
  rw [hcomp.deriv]
  have hdecomp : v_j ε = ∑ a : Index, v_j ε a • (Pi.single a (1 : ℂ) : MPt) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [show deriv (x_j ε) 0 = v_j ε from rfl, hdecomp, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

private theorem s5o_ker_i [FT14S5OptCtx] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ next.overlap i j)
    (hz_ch : z ∈ next.chart i)
    (hy0_in : K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n)
    (hτ0_in : K_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀_n)
    (hφA : AnalyticAt ℂ (fun p : ℂ × P9Pt => ft4PolyTransition next.point p.1 i j p.2) (0, z))
    (hτA : AnalyticAt ℂ (fun ε => K_base.lift.hitTime ε i j z) 0)
    (hφ_eps : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j z) 0)
    (hxi_A : ∀ t ∈ ball (0 : ℂ) ρ₀_n, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => K_base.lift.rayPoint v.1 i z v.2 a) (0, t))
    (hland : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => K_base.lift.rayPoint ε i z (K_base.lift.hitTime ε i j z) a) =
        jetTrunc (N + 1) (fun ε => K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0 a))
    (hxiτ_0 : K_base.lift.rayPoint 0 i z (K_base.lift.hitTime 0 i j z) =
      K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0)
    (hxiτ_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => K_base.lift.rayPoint ε i z (K_base.lift.hitTime ε i j z) a) 0)
    (hxj0_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0 a) 0)
    (hvi_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) 0)
    (hGj3 : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 j v.2.1 v.2.2)
      (0, K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0,
        ![(ft4PolyTransition next.point 0 i j z) 2, (ft4PolyTransition next.point 0 i j z) 4]))
    (hΦ_A : ∀ m : Fin 3, AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => s5oPhiJ K_base j p m)
      (0, K_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0,
        ![(ft4PolyTransition next.point 0 i j z) 2, (ft4PolyTransition next.point 0 i j z) 4]))
    (hdΦ_A : ∀ (m : Fin 3) (a : Index), AnalyticAt ℂ (fun ε => s5oDPhi next K_base i j z ε m a) 0) :
    ∀ m : Fin 3,
      jetTrunc (N + 1) (fun ε => ∑ a : Index,
        s5oDPhi next K_base i j z ε m a *
          deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) = 0 := by
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hrdir : 1 < r_dir_n := hGraph.2.2.2.1
  have hq_i_in : ‖(![z 2, z 4] : K5Dir)‖ < r_dir_n :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
      fin_cases s <;> [exact (hfit.2.1 i z hz_ch).1; exact (hfit.2.1 i z hz_ch).2.1]
  let φ := ft4PolyTransition next.point
  let x_i : ℂ → ℂ → MPt := fun ε t => K_base.lift.rayPoint ε i z t
  let x_j : ℂ → ℂ → MPt := fun ε s => K_base.lift.rayPoint ε j (φ ε i j z) s
  let τ : ℂ → ℂ := fun ε => K_base.lift.hitTime ε i j z
  let v_i : ℂ → MPt := fun ε => deriv (x_i ε) (τ ε)
  have hxiτ_0' : x_i 0 (τ 0) = x_j 0 0 := hxiτ_0
  have hy0_in_i : x_i 0 (τ 0) ∈ ball (0 : MPt) r_pt_n := by rw [hxiτ_0']; exact hy0_in
  have hGj3_i : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 j v.2.1 v.2.2)
      (0, x_i 0 (τ 0), ![(φ 0 i j z) 2, (φ 0 i j z) 4]) := by rw [hxiτ_0']; exact hGj3
  intro m
  have hΦ_A_i : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => s5oPhiJ K_base j p m)
      (0, x_i 0 (τ 0), ![(φ 0 i j z) 2, (φ 0 i j z) 4]) := by rw [hxiτ_0']; exact hΦ_A m
  -- For every `y` near `x_i 0 (τ 0)` (where `k5Jet1 (G_i 0 y) q_i ∈ next.overlap i j`),
  -- the 5-coordinate graph action holds mod `ε^(N + 2)`.
  let q_i : K5Dir := ![z 2, z 4]
  let J_i : ℂ × MPt → P9Pt := fun p => k5Jet1 (K_base.lift.graph p.1 i p.2) q_i
  let q_j_of : ℂ × MPt → K5Dir := fun p =>
    k5DirProj (φ p.1 i j) (K_base.lift.graph p.1 i p.2) q_i
  have hGi3 : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 i v.2.1 v.2.2)
      (0, x_i 0 (τ 0), q_i) :=
    hCan.2.2.2.2.2.2.2.2.2.2.1.1 i _ (by rw [hCan.1, hxiτ_0']; exact hy0_in) q_i
      (by rw [hCan.2.1]; exact hq_i_in)
  have hJiA : AnalyticAt ℂ J_i (0, x_i 0 (τ 0)) :=
    AnalyticAt.pi fun d => AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
        k5Jet1 (fun q => K_base.lift.graph v.1 i v.2.1 q) v.2.2 d)
      (f := fun p : ℂ × MPt => (p.1, p.2, q_i))
      (s5o_k5Jet1_analyticAt hGi3 d) (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hJi0 : J_i (0, x_i 0 (τ 0)) = z := by
    funext d
    have hinc := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.1 (τ 0)
      (by rw [hCan.2.2.1]; exact hτ0_in) d
    rw [hCan.2.2.2.2.2.2.2.2.1] at hinc
    have hr := congrArg (residue (N + 1)) hinc
    rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
  have hφJiA : AnalyticAt ℂ (fun p : ℂ × MPt => φ p.1 i j (J_i p)) (0, x_i 0 (τ 0)) :=
    AnalyticAt.comp (g := fun u : ℂ × P9Pt => φ u.1 i j u.2) (f := fun p : ℂ × MPt => (p.1, J_i p))
      (hJi0.symm ▸ hφA) (analyticAt_fst.prod hJiA)
  have hqjofA : AnalyticAt ℂ q_j_of (0, x_i 0 (τ 0)) :=
    AnalyticAt.pi fun s => by
      fin_cases s
      · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun p : ℂ × MPt => φ p.1 i j (J_i p))
          ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφJiA
      · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun p : ℂ × MPt => φ p.1 i j (J_i p))
          ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφJiA
  have hqjof0 : q_j_of (0, x_i 0 (τ 0)) = ![(φ 0 i j z) 2, (φ 0 i j z) 4] := by
    change ![φ 0 i j (J_i (0, x_i 0 (τ 0))) 2, φ 0 i j (J_i (0, x_i 0 (τ 0))) 4] = _
    rw [hJi0]
  have hActA : ∀ d : Fin 5, AnalyticAt ℂ (fun p : ℂ × MPt =>
      φ p.1 i j (J_i p) d - k5Jet1 (K_base.lift.graph p.1 j p.2) (q_j_of p) d) (0, x_i 0 (τ 0)) := by
    intro d
    have h1 : AnalyticAt ℂ (fun p : ℂ × MPt => φ p.1 i j (J_i p) d) (0, x_i 0 (τ 0)) :=
      AnalyticAt.comp (g := fun w : P9Pt => w d) (f := fun p : ℂ × MPt => φ p.1 i j (J_i p))
        ((ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).analyticAt _) hφJiA
    have h2 : AnalyticAt ℂ (fun p : ℂ × MPt => k5Jet1 (K_base.lift.graph p.1 j p.2) (q_j_of p) d)
        (0, x_i 0 (τ 0)) :=
      AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
          k5Jet1 (fun q => K_base.lift.graph v.1 j v.2.1 q) v.2.2 d)
        (f := fun p : ℂ × MPt => (p.1, p.2, q_j_of p))
        (by dsimp only; rw [hqjof0, hxiτ_0']; exact s5o_k5Jet1_analyticAt hGj3 d)
        (analyticAt_fst.prod (analyticAt_snd.prod hqjofA))
    exact h1.fun_sub h2
  have hAct_ev : ∀ d : Fin 5, ∀ᶠ y in 𝓝 (x_i 0 (τ 0)),
      jetTrunc (N + 1) (fun ε => φ ε i j (J_i (ε, y)) d -
        k5Jet1 (K_base.lift.graph ε j y) (q_j_of (ε, y)) d) = 0 := by
    intro d
    have hJ0_cont : ContinuousAt (fun y : MPt => J_i (0, y)) (x_i 0 (τ 0)) :=
      (AnalyticAt.comp (g := J_i) (f := fun y : MPt => ((0 : ℂ), y)) hJiA
        (analyticAt_const.prod analyticAt_id)).continuousAt
    have hJ0_ov : ∀ᶠ y in 𝓝 (x_i 0 (τ 0)), J_i (0, y) ∈ next.overlap i j :=
      hJ0_cont.eventually ((hGraph.1.2.1 i j).1.mem_nhds (by dsimp only; rw [hJi0]; exact hz))
    have hA1_ev : ∀ᶠ y in 𝓝 (x_i 0 (τ 0)), AnalyticAt ℂ (fun ε => φ ε i j (J_i (ε, y)) d) 0 :=
      ((continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) _).eventually
        (AnalyticAt.comp (g := fun w : P9Pt => w d) (f := fun p : ℂ × MPt => φ p.1 i j (J_i p))
          ((ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).analyticAt _) hφJiA).eventually_analyticAt).mono
        fun y hy => s5o_slice_eps hy
    have hA2_ev : ∀ᶠ y in 𝓝 (x_i 0 (τ 0)),
        AnalyticAt ℂ (fun ε => k5Jet1 (K_base.lift.graph ε j y) (q_j_of (ε, y)) d) 0 :=
      ((continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) _).eventually
        (AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
            k5Jet1 (fun q => K_base.lift.graph v.1 j v.2.1 q) v.2.2 d)
          (f := fun p : ℂ × MPt => (p.1, p.2, q_j_of p))
          (by dsimp only; rw [hqjof0, hxiτ_0']; exact s5o_k5Jet1_analyticAt hGj3 d)
          (analyticAt_fst.prod (analyticAt_snd.prod hqjofA))).eventually_analyticAt).mono
        fun y hy => s5o_slice_eps hy
    filter_upwards [isOpen_ball.mem_nhds hy0_in_i, hJ0_ov, hA1_ev, hA2_ev] with y hy hov h1 h2
    have hga := hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.1 i j y (by rw [hCan.1]; exact hy) q_i
      (by rw [hCan.2.1]; exact hq_i_in) hov d
    rw [hCan.2.2.2.2.2.2.2.1] at hga
    have hga' : jetTrunc (N + 1) (fun ε => φ ε i j (J_i (ε, y)) d) =
        jetTrunc (N + 1) (fun ε => k5Jet1 (K_base.lift.graph ε j y) (q_j_of (ε, y)) d) := hga
    rw [ft14j_jetTrunc_sub (N + 1) h1 h2, hga', sub_self]
  -- For every `t` near `τ 0`, `s5oPhiJ K_base j(ε, x_i ε t, ![φ ε i j z 2, φ ε i j z 4], m) ≡ φ ε i j z (s5oIdxM m)`
  have hΦ_t_ev : ∀ᶠ t in 𝓝 (τ 0),
      jetTrunc (N + 1) (fun ε => s5oPhiJ K_base j (ε, x_i ε t, ![(φ ε i j z) 2, (φ ε i j z) 4]) m -
        φ ε i j z (s5oIdxM m)) = 0 := by
    have hxi0_cont : ContinuousAt (fun t : ℂ => x_i 0 t) (τ 0) :=
      (AnalyticAt.pi fun c => AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2 c)
        (f := fun t : ℂ => ((0 : ℂ), t)) (hxi_A (τ 0) hτ0_in c)
        (analyticAt_const.prod analyticAt_id)).continuousAt
    have hAct_loc : ∀ d : Fin 5, ∀ᶠ y in 𝓝 (x_i 0 (τ 0)),
        AnalyticAt ℂ (fun p : ℂ × MPt => φ p.1 i j (J_i p) d -
          k5Jet1 (K_base.lift.graph p.1 j p.2) (q_j_of p) d) (0, y) := fun d =>
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) _).eventually
        (hActA d).eventually_analyticAt
    have hJi_loc : ∀ᶠ y in 𝓝 (x_i 0 (τ 0)), AnalyticAt ℂ J_i (0, y) :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) _).eventually
        hJiA.eventually_analyticAt
    have hqj_loc : ∀ᶠ y in 𝓝 (x_i 0 (τ 0)), AnalyticAt ℂ q_j_of (0, y) :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) _).eventually
        hqjofA.eventually_analyticAt
    have hGj_loc : ∀ᶠ y in 𝓝 (x_i 0 (τ 0)),
        AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 j v.2.1 v.2.2)
          (0, y, ![(φ 0 i j z) 2, (φ 0 i j z) 4]) :=
      ((continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun y : MPt => (y, ![(φ 0 i j z) 2, (φ 0 i j z) 4])) _)).eventually
        hGj3_i.eventually_analyticAt)
    have hAll : ∀ᶠ y in 𝓝 (x_i 0 (τ 0)),
        (∀ d : Fin 5, AnalyticAt ℂ (fun p : ℂ × MPt => φ p.1 i j (J_i p) d -
          k5Jet1 (K_base.lift.graph p.1 j p.2) (q_j_of p) d) (0, y) ∧
          ∀ᶠ u in 𝓝 y, jetTrunc (N + 1) (fun ε => φ ε i j (J_i (ε, u)) d -
            k5Jet1 (K_base.lift.graph ε j u) (q_j_of (ε, u)) d) = 0) ∧
        AnalyticAt ℂ J_i (0, y) ∧ AnalyticAt ℂ q_j_of (0, y) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => K_base.lift.graph v.1 j v.2.1 v.2.2)
          (0, y, ![(φ 0 i j z) 2, (φ 0 i j z) 4]) := by
      have hall5 : ∀ᶠ y in 𝓝 (x_i 0 (τ 0)), ∀ d : Fin 5,
          AnalyticAt ℂ (fun p : ℂ × MPt => φ p.1 i j (J_i p) d -
            k5Jet1 (K_base.lift.graph p.1 j p.2) (q_j_of p) d) (0, y) ∧
          ∀ᶠ u in 𝓝 y, jetTrunc (N + 1) (fun ε => φ ε i j (J_i (ε, u)) d -
            k5Jet1 (K_base.lift.graph ε j u) (q_j_of (ε, u)) d) = 0 := by
        rw [Filter.eventually_all]; intro d
        exact (hAct_loc d).and (eventually_eventually_nhds.2 (hAct_ev d))
      exact hall5.and (hJi_loc.and (hqj_loc.and hGj_loc))
    filter_upwards [isOpen_ball.mem_nhds hτ0_in, hxi0_cont.eventually hAll] with t ht ⟨htAct, htJi, htqj, htGj⟩
    have hx_eps : ∀ c : Index, AnalyticAt ℂ (fun ε => x_i ε t c) 0 := fun c =>
      AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2 c) (f := fun ε => (ε, t))
        (hxi_A t ht c) (analyticAt_id.prod analyticAt_const)
    have hJi_t_A : AnalyticAt ℂ (fun ε => J_i (ε, x_i ε t)) 0 :=
      AnalyticAt.comp (g := J_i) (f := fun ε => (ε, x_i ε t)) htJi (analyticAt_id.prod (AnalyticAt.pi hx_eps))
    have hJi_t_eq : jetTruncVec (N + 1) (fun ε => J_i (ε, x_i ε t)) = jetTruncVec (N + 1) (fun _ => z) := by
      funext d
      have hinc := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.1 t
        (by rw [hCan.2.2.1]; exact ht) d
      rwa [hCan.2.2.2.2.2.2.2.2.1] at hinc
    have hJi_t0 : J_i (0, x_i 0 t) = z := by
      funext d
      have hr := congrArg (residue (N + 1)) (congrFun hJi_t_eq d)
      dsimp only [jetTruncVec] at hr
      rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    have hφ_eq : ∀ d : Fin 5,
        jetTrunc (N + 1) (fun ε => φ ε i j (J_i (ε, x_i ε t)) d) =
          jetTrunc (N + 1) (fun ε => φ ε i j z d) := fun d =>
      C_6_jet_multivariate_comp_inner (Fin 5) (N + 1) (fun u => φ u.1 i j u.2 d)
        (fun ε => J_i (ε, x_i ε t)) (fun _ => z) hJi_t_A analyticAt_const
        (AnalyticAt.comp (g := fun w : P9Pt => w d) (f := fun u : ℂ × P9Pt => φ u.1 i j u.2)
          ((ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).analyticAt _) (hJi_t0.symm ▸ hφA))
        hJi_t_eq
    have hAct_t : ∀ d : Fin 5,
        jetTrunc (N + 1) (fun ε => φ ε i j (J_i (ε, x_i ε t)) d) =
          jetTrunc (N + 1) (fun ε => k5Jet1 (K_base.lift.graph ε j (x_i ε t)) (q_j_of (ε, x_i ε t)) d) := by
      intro d
      have h0 := s5o_jetTrunc_comp_zero_of_nhds (N + 1)
        (fun p : ℂ × MPt => φ p.1 i j (J_i p) d - k5Jet1 (K_base.lift.graph p.1 j p.2) (q_j_of p) d)
        (fun ε => x_i ε t) (htAct d).1 hx_eps (htAct d).2
      have h1A : AnalyticAt ℂ (fun ε => φ ε i j (J_i (ε, x_i ε t)) d) 0 :=
        AnalyticAt.comp (g := fun u : ℂ × P9Pt => φ u.1 i j u.2 d)
          (f := fun ε => (ε, J_i (ε, x_i ε t)))
          (AnalyticAt.comp (g := fun w : P9Pt => w d) (f := fun u : ℂ × P9Pt => φ u.1 i j u.2)
            ((ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).analyticAt _) (hJi_t0.symm ▸ hφA))
          (analyticAt_id.prod hJi_t_A)
      have h2A : AnalyticAt ℂ (fun ε => k5Jet1 (K_base.lift.graph ε j (x_i ε t)) (q_j_of (ε, x_i ε t)) d) 0 := by
        have htot := AnalyticAt.comp (g := fun p : ℂ × MPt => φ p.1 i j (J_i p) d -
            k5Jet1 (K_base.lift.graph p.1 j p.2) (q_j_of p) d)
          (f := fun ε => (ε, x_i ε t)) (htAct d).1 (analyticAt_id.prod (AnalyticAt.pi hx_eps))
        simpa using h1A.fun_sub htot
      rw [ft14j_jetTrunc_sub (N + 1) h1A h2A] at h0
      exact sub_eq_zero.1 h0
    have hqj_eq : jetTruncVec (N + 1) (fun ε => q_j_of (ε, x_i ε t)) =
        jetTruncVec (N + 1) (fun ε => ![(φ ε i j z) 2, (φ ε i j z) 4]) := by
      funext s
      fin_cases s
      · exact (hAct_t 2).symm.trans (hφ_eq 2)
      · exact (hAct_t 4).symm.trans (hφ_eq 4)
    have hqj_tA : AnalyticAt ℂ (fun ε => q_j_of (ε, x_i ε t)) 0 :=
      AnalyticAt.comp (g := q_j_of) (f := fun ε => (ε, x_i ε t)) htqj
        (analyticAt_id.prod (AnalyticAt.pi hx_eps))
    have hqj_t0 : q_j_of (0, x_i 0 t) = ![(φ 0 i j z) 2, (φ 0 i j z) 4] := by
      funext s
      have hr := congrArg (residue (N + 1)) (congrFun hqj_eq s)
      dsimp only [jetTruncVec] at hr
      rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    have hΦ_subst : jetTrunc (N + 1) (fun ε => k5Jet1 (K_base.lift.graph ε j (x_i ε t)) (q_j_of (ε, x_i ε t)) (s5oIdxM m)) =
        jetTrunc (N + 1) (fun ε => s5oPhiJ K_base j (ε, x_i ε t, ![(φ ε i j z) 2, (φ ε i j z) 4]) m) :=
      C_6_jet_multivariate_comp_inner (Fin 2) (N + 1)
        (fun u : ℂ × K5Dir => k5Jet1 (K_base.lift.graph u.1 j (x_i u.1 t)) u.2 (s5oIdxM m))
        (fun ε => q_j_of (ε, x_i ε t)) (fun ε => ![(φ ε i j z) 2, (φ ε i j z) 4])
        hqj_tA (AnalyticAt.pi fun s => by
          fin_cases s
          · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun ε => φ ε i j z)
              ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps
          · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun ε => φ ε i j z)
              ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps)
        (AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir =>
            k5Jet1 (fun q => K_base.lift.graph v.1 j v.2.1 q) v.2.2 (s5oIdxM m))
          (f := fun u : ℂ × K5Dir => (u.1, x_i u.1 t, u.2))
          (by rw [hqj_t0]; exact s5o_k5Jet1_analyticAt htGj (s5oIdxM m))
          (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε => x_i ε t) (f := Prod.fst)
            (AnalyticAt.pi hx_eps) analyticAt_fst).prod analyticAt_snd)))
        hqj_eq
    have hLHS_A : AnalyticAt ℂ (fun ε => s5oPhiJ K_base j (ε, x_i ε t, ![(φ ε i j z) 2, (φ ε i j z) 4]) m) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => k5Jet1 (fun q => K_base.lift.graph v.1 j v.2.1 q) v.2.2 (s5oIdxM m))
        (f := fun ε => (ε, x_i ε t, ![(φ ε i j z) 2, (φ ε i j z) 4]))
        (s5o_k5Jet1_analyticAt htGj (s5oIdxM m))
        (analyticAt_id.prod ((AnalyticAt.pi hx_eps).prod (AnalyticAt.pi fun s => by
          fin_cases s
          · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun ε => φ ε i j z)
              ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps
          · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun ε => φ ε i j z)
              ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps)))
    have hRHS_A : AnalyticAt ℂ (fun ε => φ ε i j z (s5oIdxM m)) 0 :=
      AnalyticAt.comp (g := fun w : P9Pt => w (s5oIdxM m)) (f := fun ε => φ ε i j z)
        ((ContinuousLinearMap.proj (s5oIdxM m) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps
    rw [ft14j_jetTrunc_sub (N + 1) hLHS_A hRHS_A, ← hΦ_subst, ← hAct_t (s5oIdxM m), hφ_eq (s5oIdxM m), sub_self]
  -- Differentiate `t ↦ s5oPhiJ K_base j(ε, x_i ε t, ![φ ε i j z 2, φ ε i j z 4], m) - φ ε i j z (s5oIdxM m)` and evaluate at `t = τ ε`
  let Fi : ℂ × ℂ → ℂ := fun v =>
    s5oPhiJ K_base j (v.1, x_i v.1 v.2, ![(φ v.1 i j z) 2, (φ v.1 i j z) 4]) m - φ v.1 i j z (s5oIdxM m)
  have hFiA : AnalyticAt ℂ Fi (0, τ 0) := by
    have hqA : AnalyticAt ℂ (fun v : ℂ × ℂ => (![(φ v.1 i j z) 2, (φ v.1 i j z) 4] : K5Dir)) (0, τ 0) :=
      AnalyticAt.pi fun s => by
        fin_cases s
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun v : ℂ × ℂ => φ v.1 i j z)
            ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _)
            (AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst) hφ_eps analyticAt_fst)
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun v : ℂ × ℂ => φ v.1 i j z)
            ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _)
            (AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst) hφ_eps analyticAt_fst)
    have hwmA : AnalyticAt ℂ (fun v : ℂ × ℂ => φ v.1 i j z (s5oIdxM m)) (0, τ 0) :=
      AnalyticAt.comp (g := fun w : P9Pt => w (s5oIdxM m)) (f := fun v : ℂ × ℂ => φ v.1 i j z)
        ((ContinuousLinearMap.proj (s5oIdxM m) : P9Pt →L[ℂ] ℂ).analyticAt _)
        (AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst) hφ_eps analyticAt_fst)
    exact (AnalyticAt.comp (g := fun p => s5oPhiJ K_base j p m)
      (f := fun v : ℂ × ℂ => (v.1, x_i v.1 v.2, ![(φ v.1 i j z) 2, (φ v.1 i j z) 4]))
      (by dsimp only; rw [hxiτ_0']; exact hΦ_A m)
      (analyticAt_fst.prod ((AnalyticAt.pi (hxi_A (τ 0) hτ0_in)).prod hqA))).fun_sub hwmA
  have hFi_der_ev : ∀ᶠ t in 𝓝 (τ 0), jetTrunc (N + 1) (fun ε => deriv (fun s => Fi (ε, s)) t) = 0 := by
    have hlocA : ∀ᶠ t in 𝓝 (τ 0), AnalyticAt ℂ Fi (0, t) :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0)).eventually
        hFiA.eventually_analyticAt
    filter_upwards [hlocA, eventually_eventually_nhds.2 hΦ_t_ev] with t htA ht0
    have hd := ft14j_jetTrunc_deriv_snd_congr (N + 1) htA analyticAt_const
      (ht0.mono fun s hs => by rw [hs, ft14j_jetTrunc_zero])
    simpa [deriv_const, ft14j_jetTrunc_zero] using hd
  have hFi_der_τ := s5o_jetTrunc_comp_zero_of_nhds_1d (N + 1)
    (fun v : ℂ × ℂ => deriv (fun s => Fi (v.1, s)) v.2) τ
    (ft14j_analyticAt_deriv_snd hFiA) hτA hFi_der_ev
  -- Chain rule for `deriv (fun s => Fi (ε, s)) (τ ε)` and substitute `x_i ε (τ ε) ≡ x_j ε 0`
  let dΦ_at : ℂ × MPt → Index → ℂ := fun p a =>
    fderiv ℂ (fun y => s5oPhiJ K_base j (p.1, y, ![(φ p.1 i j z) 2, (φ p.1 i j z) 4]) m) p.2 (Pi.single a 1)
  have hdΦ_atA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × MPt => dΦ_at p a) (0, x_i 0 (τ 0)) := fun a => by
    let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single a (1 : ℂ) : MPt), (0 : K5Dir)))
    let m3 : ℂ × MPt → ℂ × MPt × K5Dir := fun p => (p.1, p.2, ![(φ p.1 i j z) 2, (φ p.1 i j z) 4])
    have hm3A : AnalyticAt ℂ m3 (0, x_i 0 (τ 0)) :=
      analyticAt_fst.prod (analyticAt_snd.prod (AnalyticAt.pi fun s => by
        fin_cases s
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun p : ℂ × MPt => φ p.1 i j z)
            ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _)
            (AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst) hφ_eps analyticAt_fst)
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun p : ℂ × MPt => φ p.1 i j z)
            ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _)
            (AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst) hφ_eps analyticAt_fst)))
    have hlin : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun q => s5oPhiJ K_base j q m) (m3 p)
        ((0 : ℂ), ((Pi.single a (1 : ℂ) : MPt), (0 : K5Dir)))) (0, x_i 0 (τ 0)) :=
      AnalyticAt.comp (g := fun v => fderiv ℂ (fun q => s5oPhiJ K_base j q m) v
        ((0 : ℂ), ((Pi.single a (1 : ℂ) : MPt), (0 : K5Dir)))) (f := m3)
        (AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) hΦ_A_i.fderiv) hm3A
    refine hlin.congr ?_
    exact (hm3A.continuousAt.eventually hΦ_A_i.eventually_analyticAt).mono fun p hp => by
      have hp' : HasFDerivAt (fun q => s5oPhiJ K_base j q m) _ (p.1, p.2, ![(φ p.1 i j z) 2, (φ p.1 i j z) 4]) :=
        hp.differentiableAt.hasFDerivAt
      have hcomp := hp'.comp p.2
        ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk
          ((hasFDerivAt_id p.2).prodMk (hasFDerivAt_const (𝕜 := ℂ) (![(φ p.1 i j z) 2, (φ p.1 i j z) 4] : K5Dir) p.2)))
      have hfd : fderiv ℂ (fun y => s5oPhiJ K_base j (p.1, y, ![(φ p.1 i j z) 2, (φ p.1 i j z) 4]) m) p.2 = _ :=
        hcomp.fderiv
      exact (congrArg (fun L => L (Pi.single a 1)) hfd).symm
  have hchain_i : (fun ε => deriv (fun s => Fi (ε, s)) (τ ε)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ a : Index, dΦ_at (ε, x_i ε (τ ε)) a * v_i ε a := by
    have hev1 := (continuousAt_id.prodMk hτA.continuousAt).eventually
      (AnalyticAt.pi (hxi_A (τ 0) hτ0_in)).eventually_analyticAt
    have hmap3 : AnalyticAt ℂ (fun ε => (ε, x_i ε (τ ε), ![(φ ε i j z) 2, (φ ε i j z) 4])) 0 :=
      analyticAt_id.prod ((AnalyticAt.pi hxiτ_A).prod (AnalyticAt.pi fun s => by
        fin_cases s
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun ε => φ ε i j z)
            ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun ε => φ ε i j z)
            ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps))
    have hev2 := hmap3.continuousAt.eventually hΦ_A_i.eventually_analyticAt
    filter_upwards [hev1, hev2] with ε h1ε h2ε
    have hxi_diff : DifferentiableAt ℂ (x_i ε) (τ ε) :=
      (AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2) (f := fun s : ℂ => (ε, s)) h1ε
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hΦ_diff : DifferentiableAt ℂ (fun y => s5oPhiJ K_base j (ε, y, ![(φ ε i j z) 2, (φ ε i j z) 4]) m)
        (x_i ε (τ ε)) :=
      (AnalyticAt.comp (g := fun p => s5oPhiJ K_base j p m)
        (f := fun y : MPt => (ε, y, ![(φ ε i j z) 2, (φ ε i j z) 4])) h2ε
        (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))).differentiableAt
    have hcomp : HasDerivAt (fun s => Fi (ε, s)) _ (τ ε) :=
      (hΦ_diff.hasFDerivAt.comp_hasDerivAt (τ ε) hxi_diff.hasDerivAt).sub
        (hasDerivAt_const (τ ε) (φ ε i j z (s5oIdxM m)))
    rw [sub_zero] at hcomp
    rw [hcomp.deriv]
    have hdecomp : v_i ε = ∑ a : Index, v_i ε a • (Pi.single a (1 : ℂ) : MPt) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [show deriv (x_i ε) (τ ε) = v_i ε from rfl, hdecomp, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [ft14j_jetTrunc_congr (N + 1) hchain_i] at hFi_der_τ
  rw [← hFi_der_τ]
  have hdΦ_xiA : ∀ a : Index, AnalyticAt ℂ (fun ε => dΦ_at (ε, x_i ε (τ ε)) a) 0 := fun a =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => dΦ_at p a) (f := fun ε => (ε, x_i ε (τ ε)))
      (hdΦ_atA a) (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
  rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun a _ => (hdΦ_A m a).fun_mul (hvi_A a)),
    ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun a _ => (hdΦ_xiA a).fun_mul (hvi_A a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ft14j_jetTrunc_mul (N + 1) (hdΦ_A m a) (hvi_A a),
    ft14j_jetTrunc_mul (N + 1) (hdΦ_xiA a) (hvi_A a)]
  have heq_a := C_6_jet_multivariate_comp_inner Index (N + 1) (fun p => dΦ_at p a)
    (fun ε => x_i ε (τ ε)) (fun ε => x_j ε 0) (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hxj0_A)
    (hdΦ_atA a) (funext hland)
  rw [heq_a]; rfl

private theorem s5o_collinear [FT14S5OptCtx] {N : ℕ}
    (next : GenerationStage (N + 1)) (K_base : SourceStageReadout)
    {i j : K5Chart} {z : P9Pt}
    (hz_k5 : z ∈ k5Overlap i j)
    (hViA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt => s5oVelI next K_base p.1 i j p.2 a) (0, z))
    (hVi0 : s5oVelI next K_base 0 i j z = ft2RayDir i z)
    (hcA : AnalyticAt ℂ (fun v : ℂ × P9Pt => s5oMultC next K_base v.1 i j v.2) (0, z))
    (hvi_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) 0)
    (hvj_A : ∀ a : Index,
      AnalyticAt ℂ (fun ε => deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) 0)
    (hvi_eq_Vi : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) =
        jetTrunc (N + 1) (fun ε => s5oVelI next K_base ε i j z a))
    (hvj_eq_Vj : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) =
        jetTrunc (N + 1) (fun ε => s5oVelJ next K_base ε i j z a))
    (hdΦ_A : ∀ (m : Fin 3) (a : Index), AnalyticAt ℂ (fun ε => s5oDPhi next K_base i j z ε m a) 0)
    (hdΦ_flat : ∀ (m k : Fin 3), s5oDPhi next K_base i j z 0 m (s5oOtherThree j k) =
      (Matrix.of ![![(1 : ℂ), 0, (k5Transition i j z) 4], ![(0 : ℂ), 1, 0], ![(0 : ℂ), 0, -1]]) m k)
    (hker_j : ∀ m : Fin 3,
      jetTrunc (N + 1) (fun ε => ∑ a : Index,
        s5oDPhi next K_base i j z ε m a *
          deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) = 0)
    (hker_i : ∀ m : Fin 3,
      jetTrunc (N + 1) (fun ε => ∑ a : Index,
        s5oDPhi next K_base i j z ε m a *
          deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) = 0) :
    ∀ a : Index,
      jetTrunc (N + 1) (fun ε => deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) =
        jetTrunc (N + 1) (fun ε => s5oMultC next K_base ε i j z *
          deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) := by
  let V_i := s5oVelI next K_base
  let V_j := s5oVelJ next K_base
  let c_pre := s5oMultC next K_base
  let v_i : ℂ → MPt := fun ε => deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z)
  let v_j : ℂ → MPt := fun ε => deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0
  let a₀ : Index := (p1Other j.2, p1Other j.1)
  let Δv : ℂ → MPt := fun ε a => v_j ε a - c_pre ε i j z * v_i ε a
  have hc_eps : AnalyticAt ℂ (fun ε => c_pre ε i j z) 0 := s5o_slice_eps hcA
  have hΔv_A : ∀ a : Index, AnalyticAt ℂ (fun ε => Δv ε a) 0 := fun a =>
    (hvj_A a).fun_sub (hc_eps.fun_mul (hvi_A a))
  have hΔv_a0 : jetTrunc (N + 1) (fun ε => Δv ε a₀) = 0 := by
    have hVi0_ne : V_i 0 i j z a₀ ≠ 0 := by
      have hmul := congrFun (ft14_flat_rayDir_mul i j z hz_k5) a₀
      rw [s5o_rayDir_other j (k5Transition i j z), Pi.smul_apply, smul_eq_mul] at hmul
      dsimp only [V_i]; rw [hVi0]
      intro h0; rw [h0, mul_zero] at hmul; exact s5o_ft2Sign_ne_zero j hmul
    have hV_a0_eq : jetTrunc (N + 1) (fun ε => V_j ε i j z a₀) =
        jetTrunc (N + 1) (fun ε => c_pre ε i j z * V_i ε i j z a₀) := by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), V_i ε i j z a₀ ≠ 0 :=
        (s5o_slice_eps (hViA a₀)).continuousAt.eventually_ne hVi0_ne
      exact ft14j_jetTrunc_congr (N + 1) (hev.mono fun ε hε => by
        dsimp only [c_pre, s5oMultC]; exact (div_mul_cancel₀ _ hε).symm)
    rw [ft14j_jetTrunc_sub (N + 1) (hvj_A a₀) (hc_eps.fun_mul (hvi_A a₀)),
      ft14j_jetTrunc_mul (N + 1) hc_eps (hvi_A a₀),
      hvj_eq_Vj a₀, hvi_eq_Vi a₀,
      ← ft14j_jetTrunc_mul (N + 1) hc_eps (s5o_slice_eps (hViA a₀)),
      ← hV_a0_eq, sub_self]
  let B : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun ε m k => s5oDPhi next K_base i j z ε m (s5oOtherThree j k)
  have hBA : ∀ m k : Fin 3, AnalyticAt ℂ (fun ε => B ε m k) 0 := fun m k => hdΦ_A m (s5oOtherThree j k)
  have hB0_det : (B 0).det ≠ 0 := by
    have hBeq : B 0 = Matrix.of ![![(1 : ℂ), 0, (k5Transition i j z) 4], ![(0 : ℂ), 1, 0], ![(0 : ℂ), 0, -1]] :=
      Matrix.ext hdΦ_flat
    rw [hBeq]; exact s5o_mat3_det_ne_zero _
  have hB_mul_Δv : ∀ m : Fin 3,
      ∑ k : Fin 3, jetTrunc (N + 1) (fun ε => B ε m k) *
        jetTrunc (N + 1) (fun ε => Δv ε (s5oOtherThree j k)) = 0 := by
    intro m
    have hsum_all : ∑ a : Index, jetTrunc (N + 1) (fun ε => s5oDPhi next K_base i j z ε m a) *
        jetTrunc (N + 1) (fun ε => Δv ε a) = 0 := by
      have hker_Δ : jetTrunc (N + 1) (fun ε => ∑ a : Index, s5oDPhi next K_base i j z ε m a * Δv ε a) = 0 := by
        have heq : (fun ε => ∑ a : Index, s5oDPhi next K_base i j z ε m a * Δv ε a) =
            fun ε => (∑ a : Index, s5oDPhi next K_base i j z ε m a * v_j ε a) -
              c_pre ε i j z * (∑ a : Index, s5oDPhi next K_base i j z ε m a * v_i ε a) := funext fun ε => by
          dsimp only [Δv]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [heq, ft14j_jetTrunc_sub (N + 1)
            (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hdΦ_A m a).fun_mul (hvj_A a))
            (hc_eps.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hdΦ_A m a).fun_mul (hvi_A a))),
          ft14j_jetTrunc_mul (N + 1) hc_eps
            (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hdΦ_A m a).fun_mul (hvi_A a)),
          hker_j m, hker_i m, mul_zero, sub_self]
      rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun a _ => (hdΦ_A m a).fun_mul (hΔv_A a))] at hker_Δ
      rw [← hker_Δ]
      exact Finset.sum_congr rfl fun a _ => (ft14j_jetTrunc_mul (N + 1) (hdΦ_A m a) (hΔv_A a)).symm
    rw [← hsum_all]
    have hsplit : (∑ a : Index, jetTrunc (N + 1) (fun ε => s5oDPhi next K_base i j z ε m a) *
          jetTrunc (N + 1) (fun ε => Δv ε a)) =
        jetTrunc (N + 1) (fun ε => s5oDPhi next K_base i j z ε m a₀) * jetTrunc (N + 1) (fun ε => Δv ε a₀) +
        ∑ k : Fin 3, jetTrunc (N + 1) (fun ε => B ε m k) *
          jetTrunc (N + 1) (fun ε => Δv ε (s5oOtherThree j k)) := by
      rcases j with ⟨_ | _, _ | _⟩ <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_three,
          a₀, B, s5oOtherThree, p1Hat, p1Other] <;> ring
    rw [hsplit, hΔv_a0, mul_zero, zero_add]
  have hΔv_3 : ∀ k : Fin 3, jetTrunc (N + 1) (fun ε => Δv ε (s5oOtherThree j k)) = 0 := by
    have hvec : (Matrix.of (fun m k => jetTrunc (N + 1) (fun ε => B ε m k))).mulVec
        (fun k => jetTrunc (N + 1) (fun ε => Δv ε (s5oOtherThree j k))) = 0 :=
      funext hB_mul_Δv
    have hinv := s5o_jetTrunc_mat_inv_mul_left (N + 1) B hBA hB0_det
    intro k
    have hleft := congrArg (fun v => (Matrix.of (fun r c =>
        jetTrunc (N + 1) (fun ε => (B ε)⁻¹ r c))).mulVec v k) hvec
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at hleft
    exact hleft
  intro a
  have hΔ0 : jetTrunc (N + 1) (fun ε => Δv ε a) = 0 := by
    rcases s5o_index_cases j a with rfl | rfl | rfl | rfl
    · exact hΔv_a0
    · exact hΔv_3 0
    · exact hΔv_3 1
    · exact hΔv_3 2
  rw [ft14j_jetTrunc_sub (N + 1) (hvj_A a) (hc_eps.fun_mul (hvi_A a))] at hΔ0
  exact sub_eq_zero.1 hΔ0

/-! ## Section 4: Main theorem `ft14_stepS5OpticalCore` -/

/-- **Complete S-5 optical defect cancellation core (`FT14StepS5OpticalSpec`)**:
constructs `c_pre` explicitly from the hit-point velocity ratio and discharges both `q = 0`
and `q = 1` of `finiteSourceOpticalDefect` modulo `ε^(N + 2)`. -/
private theorem ft14_stepS5OpticalCore [FT14S5OptCtx] : FT14StepS5OpticalSpec := by
  intro N P next r_pt_n r_dir_n ρ₀_n den_pre d_pre hP hGraph before0 g_pre hDen hP0 K_base hCan
  have hρ₀ : 0 < ρ₀_n := hGraph.2.2.2.2.2.2.2.2.2.1
  let φ := ft4PolyTransition next.point
  let c_pre := s5oMultC next K_base
  obtain ⟨hgeom, hV_spec, hc_spec⟩ := s5o_geom_vel_c_spec next den_pre d_pre hP hGraph K_base hCan
  refine ⟨c_pre, hc_spec, ?_⟩
  intro B_pre K i j z hz q
  obtain ⟨hz_ch, hz_k5, hφ0, hw_ch, hw_base, _, hy0_in, _, hτ0_in, hφA, _⟩ := hgeom i j z hz
  obtain ⟨hViA, hVjA, hVi0, _⟩ := hV_spec i j z hz
  let x_i : ℂ → ℂ → MPt := fun ε t => K_base.lift.rayPoint ε i z t
  let x_j : ℂ → ℂ → MPt := fun ε s => K_base.lift.rayPoint ε j (φ ε i j z) s
  let τ : ℂ → ℂ := fun ε => K_base.lift.hitTime ε i j z
  have hτA : AnalyticAt ℂ τ 0 := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
  have hφ_eps : AnalyticAt ℂ (fun ε => φ ε i j z) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => φ p.1 i j p.2) (f := fun ε : ℂ => (ε, z)) hφA
      (analyticAt_id.prod analyticAt_const)
  have hxi_A : ∀ t ∈ ball (0 : ℂ) ρ₀_n, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => x_i v.1 v.2 a) (0, t) := fun t ht a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t (by rw [hCan.2.2.1]; exact ht)).1 a
  have hxj_A : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x_j v.1 v.2 a) (0, 0) := fun a =>
    AnalyticAt.comp (g := fun u : ℂ × P9Pt × ℂ => K_base.lift.rayPoint u.1 j u.2.1 u.2.2 a)
      (f := fun v : ℂ × ℂ => (v.1, φ v.1 i j z, v.2))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
      (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst) hφ_eps
        analyticAt_fst).prod analyticAt_snd))
  have hland : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => x_i ε (τ ε) a) = jetTrunc (N + 1) (fun ε => x_j ε 0 a) := by
    intro a
    have hl := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 a
    rw [hCan.2.2.2.2.2.2.2.1] at hl
    exact hl
  have hxiτ_0 : x_i 0 (τ 0) = x_j 0 0 := by
    funext a
    have hr := congrArg (residue (N + 1)) (hland a)
    rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
  have hxiτ_A : ∀ a : Index, AnalyticAt ℂ (fun ε => x_i ε (τ ε) a) 0 := fun a =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2 a) (f := fun ε => (ε, τ ε))
      (hxi_A (τ 0) hτ0_in a) (analyticAt_id.prod hτA)
  have hxj0_A : ∀ a : Index, AnalyticAt ℂ (fun ε => x_j ε 0 a) 0 := fun a =>
    s5o_slice_eps (hxj_A a)
  let v_i : ℂ → MPt := fun ε => deriv (x_i ε) (τ ε)
  let v_j : ℂ → MPt := fun ε => deriv (x_j ε) 0
  have hvi_coord : ∀ a : Index, (fun ε => v_i ε a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun t => x_i ε t a) (τ ε) := by
    intro a
    have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b : Index, AnalyticAt ℂ (fun t => x_i ε t b) (τ ε) := by
      rw [Filter.eventually_all]; intro b
      have hxb := hxi_A (τ 0) hτ0_in b
      exact ((continuousAt_id.prodMk hτA.continuousAt).eventually hxb.eventually_analyticAt).mono
        fun ε hε => AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2 b)
          (f := fun t => (ε, t)) hε (analyticAt_const.prod analyticAt_id)
    exact hev.mono fun ε hε =>
      congrFun (ft14j_hasDerivAt_pi fun b => (hε b).differentiableAt.hasDerivAt).deriv a
  have hvj_coord : ∀ a : Index, (fun ε => v_j ε a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun s => x_j ε s a) 0 := by
    intro a
    have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b : Index, AnalyticAt ℂ (fun s => x_j ε s b) 0 := by
      rw [Filter.eventually_all]; intro b
      have hxb := hxj_A b
      exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        hxb.eventually_analyticAt).mono fun ε hε =>
          AnalyticAt.comp (g := fun v : ℂ × ℂ => x_j v.1 v.2 b)
            (f := fun s => (ε, s)) hε (analyticAt_const.prod analyticAt_id)
    exact hev.mono fun ε hε =>
      congrFun (ft14j_hasDerivAt_pi fun b => (hε b).differentiableAt.hasDerivAt).deriv a
  have hvi_A : ∀ a : Index, AnalyticAt ℂ (fun ε => v_i ε a) 0 := fun a =>
    (AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun t => x_i v.1 t a) v.2)
      (f := fun ε => (ε, τ ε)) (ft14j_analyticAt_deriv_snd (hxi_A (τ 0) hτ0_in a))
      (analyticAt_id.prod hτA)).congr (hvi_coord a).symm
  have hvj_A : ∀ a : Index, AnalyticAt ℂ (fun ε => v_j ε a) 0 := fun a =>
    (AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s => x_j v.1 s a) v.2)
      (f := fun ε => (ε, (0 : ℂ))) (ft14j_analyticAt_deriv_snd (hxj_A a))
      (analyticAt_id.prod analyticAt_const)).congr (hvj_coord a).symm
  have hvi_eq_Vi := s5o_vel_i_eq next den_pre d_pre hGraph K_base hCan hz hz_ch hy0_in hτ0_in
    hτA hxi_A hland hxiτ_0 hxiτ_A hxj0_A hvi_coord hvi_A
  have hvj_eq_Vj := s5o_vel_j_eq next den_pre d_pre hGraph K_base hCan hφ0 hw_ch hw_base hy0_in
    hφ_eps hVjA hvj_coord hvj_A
  obtain ⟨hGj3, hΦ_A, hdΦ_A, hdΦ_flat⟩ :=
    s5o_dPhi_spec next den_pre d_pre hGraph K_base hCan hφ0 hw_ch hy0_in hφ_eps hxj0_A
  have hker_j := s5o_ker_j next den_pre d_pre hGraph K_base hCan hφ0 hw_ch hw_base
    hφ_eps hxj_A hxj0_A hΦ_A
  have hker_i := s5o_ker_i next den_pre d_pre hGraph K_base hCan hz hz_ch hy0_in hτ0_in
    hφA hτA hφ_eps hxi_A hland hxiτ_0 hxiτ_A hxj0_A hvi_A hGj3 hΦ_A hdΦ_A
  have hcollinear := s5o_collinear next K_base hz_k5 hViA hVi0 (hc_spec i j z hz).1
    hvi_A hvj_A hvi_eq_Vi hvj_eq_Vj hdΦ_A hdΦ_flat hker_j hker_i
  -- Step 3: Cancel `finiteSourceOpticalDefect K.lift ε i j z q` for `q = 0` and `q = 1`
  have hEv := ft14_fundamental_evolution_of_schouten_zero before0 d_pre ft14LightConstBundle K_base
    hGraph hDen hCan (fun x hx b c => by rw [hCan.2.2.2.2.2.2.1]; exact hP0 x hx b c) hz_ch
  -- Evaluate `ft14_fundamental_evolution_of_schouten_zero` at `t = τ ε` via `s5o_jetTrunc_comp_zero_of_nhds_1d`
  have hEv_τ : ∀ q' : Fin 2,
      jetTrunc (N + 1) (fun ε => ((K_base.lift.fundamental ε i (τ ε) z).mulVec
          (finiteSourceState K_base.lift ε i z)) q') =
        jetTrunc (N + 1) (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) (τ ε) q') := by
    intro q'
    have hF_A : ∀ r s : Fin 2, AnalyticAt ℂ (fun v : ℂ × ℂ => K_base.lift.fundamental v.1 i v.2 z r s) (0, τ 0) :=
      fun r s => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) (τ 0)
        (by rw [hCan.2.2.1]; exact hτ0_in)).2.2.1 r s
    have hsi_A : ∀ s : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState K_base.lift ε i z s) 0 := fun s => by
      have hσ0 := (hEv 0 (mem_ball_self hρ₀)).1
      fin_cases s
      · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity K_base.lift v.1 i z v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hσ0 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun t => sourceRayDensity K_base.lift v.1 i z t) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (ft14j_analyticAt_deriv_snd hσ0) (analyticAt_id.prod analyticAt_const)
    have hσ_τ := (hEv (τ 0) hτ0_in).1
    have hLHS_A : AnalyticAt ℂ (fun v : ℂ × ℂ =>
        ((K_base.lift.fundamental v.1 i v.2 z).mulVec (finiteSourceState K_base.lift v.1 i z)) q') (0, τ 0) :=
      Finset.analyticAt_fun_sum Finset.univ fun s _ =>
        (hF_A q' s).fun_mul (AnalyticAt.comp (g := fun ε => finiteSourceState K_base.lift ε i z s)
          (f := Prod.fst) (hsi_A s) analyticAt_fst)
    have hRHS_A : AnalyticAt ℂ (fun v : ℂ × ℂ =>
        opticalCauchyJet (sourceRayDensity K_base.lift v.1 i z) v.2 q') (0, τ 0) := by
      fin_cases q'
      · exact hσ_τ
      · exact ft14j_analyticAt_deriv_snd hσ_τ
    have h0 := s5o_jetTrunc_comp_zero_of_nhds_1d (N + 1)
      (fun v : ℂ × ℂ => ((K_base.lift.fundamental v.1 i v.2 z).mulVec (finiteSourceState K_base.lift v.1 i z)) q' -
        opticalCauchyJet (sourceRayDensity K_base.lift v.1 i z) v.2 q') τ
      (hLHS_A.fun_sub hRHS_A) hτA
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht => by
        have hF_t : ∀ r s : Fin 2, AnalyticAt ℂ (fun ε => K_base.lift.fundamental ε i t z r s) 0 := fun r s =>
          AnalyticAt.comp (g := fun v : ℂ × ℂ => K_base.lift.fundamental v.1 i v.2 z r s)
            (f := fun ε => (ε, t))
            ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t
              (by rw [hCan.2.2.1]; exact ht)).2.2.1 r s) (analyticAt_id.prod analyticAt_const)
        have hL_t : AnalyticAt ℂ (fun ε =>
            ((K_base.lift.fundamental ε i t z).mulVec (finiteSourceState K_base.lift ε i z)) q') 0 :=
          Finset.analyticAt_fun_sum Finset.univ fun s _ => (hF_t q' s).fun_mul (hsi_A s)
        have hR_t : AnalyticAt ℂ (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) t q') 0 := by
          have hσt := (hEv t ht).1
          fin_cases q'
          · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity K_base.lift v.1 i z v.2)
              (f := fun ε => (ε, t)) hσt (analyticAt_id.prod analyticAt_const)
          · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s => sourceRayDensity K_base.lift v.1 i z s) v.2)
              (f := fun ε => (ε, t)) (ft14j_analyticAt_deriv_snd hσt) (analyticAt_id.prod analyticAt_const)
        rw [ft14j_jetTrunc_sub (N + 1) hL_t hR_t, (hEv t ht).2.2.2.1 q', sub_self])
    have hL_τ : AnalyticAt ℂ (fun ε =>
        ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) q') 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ =>
        ((K_base.lift.fundamental v.1 i v.2 z).mulVec (finiteSourceState K_base.lift v.1 i z)) q')
        (f := fun ε => (ε, τ ε)) hLHS_A (analyticAt_id.prod hτA)
    have hR_τ : AnalyticAt ℂ (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) (τ ε) q') 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => opticalCauchyJet (sourceRayDensity K_base.lift v.1 i z) v.2 q')
        (f := fun ε => (ε, τ ε)) hRHS_A (analyticAt_id.prod hτA)
    rw [ft14j_jetTrunc_sub (N + 1) hL_τ hR_τ] at h0
    exact sub_eq_zero.1 h0
  -- Compare `finiteSourceState K_base.lift ε j (φ ε i j z) q` with `M_pre * finiteSourceState ... i z`
  have hd_A : AnalyticAt ℂ (fun p : ℂ × MPt => d_pre p.1 p.2) (0, x_j 0 0) := (hDen _ hy0_in).1
  have hdi_A : AnalyticAt ℂ (fun ε => d_pre ε (x_i ε (τ ε))) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun ε => (ε, x_i ε (τ ε)))
      (hxiτ_0.symm ▸ hd_A) (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
  have hdj_A : AnalyticAt ℂ (fun ε => d_pre ε (x_j ε 0)) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun ε => (ε, x_j ε 0))
      hd_A (analyticAt_id.prod (AnalyticAt.pi hxj0_A))
  have hF_τ_A : ∀ r s : Fin 2, AnalyticAt ℂ (fun ε => K_base.lift.fundamental ε i (τ ε) z r s) 0 := fun r s =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => K_base.lift.fundamental v.1 i v.2 z r s)
      (f := fun ε => (ε, τ ε))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) (τ 0)
        (by rw [hCan.2.2.1]; exact hτ0_in)).2.2.1 r s) (analyticAt_id.prod hτA)
  have hsi_A : ∀ s : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState K_base.lift ε i z s) 0 := fun s => by
    have hσ0 := (hEv 0 (mem_ball_self hρ₀)).1
    fin_cases s
    · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => sourceRayDensity K_base.lift v.1 i z v.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) hσ0 (analyticAt_id.prod analyticAt_const)
    · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun t => sourceRayDensity K_base.lift v.1 i z t) v.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (ft14j_analyticAt_deriv_snd hσ0) (analyticAt_id.prod analyticAt_const)
  have hFv_A : ∀ q' : Fin 2, AnalyticAt ℂ (fun ε =>
      ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) q') 0 :=
    fun q' => Finset.analyticAt_fun_sum Finset.univ fun s _ => (hF_τ_A q' s).fun_mul (hsi_A s)
  have hc_eps : AnalyticAt ℂ (fun ε => c_pre ε i j z) 0 := s5o_slice_eps (hc_spec i j z hz).1
  -- Rewrite `finiteSourceOpticalDefect K.lift`
  have hdef_rw : ∀ ε : ℂ,
      finiteSourceOpticalDefect K.lift ε i j z q =
        finiteSourceState K_base.lift ε j (φ ε i j z) q -
          (if q = 0 then ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) 0
           else c_pre ε i j z * ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) 1) := by
    intro ε
    change finiteSourceState K_base.lift ε j (φ ε i j z) q -
      ((!![1, 0; 0, c_pre ε i j z] * K_base.lift.fundamental ε i (τ ε) z).mulVec
        (finiteSourceState K_base.lift ε i z)) q = _
    fin_cases q
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [show (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = _ from funext hdef_rw]
  fin_cases q
  · -- `q = 0`: `d_pre ε (x_j ε 0) - (F(τ) * state_i) 0 ≡ 0`
    change jetTrunc (N + 1) (fun ε => finiteSourceState K_base.lift ε j (φ ε i j z) 0 -
      ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) 0) = 0
    have hst0_eq : ∀ ε, finiteSourceState K_base.lift ε j (φ ε i j z) 0 =
        d_pre ε (x_j ε 0) := fun ε => by
      change K_base.lift.density ε (x_j ε 0) = _; rw [hCan.2.2.2.2.1]
    simp_rw [hst0_eq]
    rw [ft14j_jetTrunc_sub (N + 1) hdj_A (hFv_A 0), hEv_τ 0]
    have hopt0 : (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) (τ ε) 0) =
        fun ε => d_pre ε (x_i ε (τ ε)) := funext fun ε => by
      change K_base.lift.density ε (x_i ε (τ ε)) = _; rw [hCan.2.2.2.2.1]
    rw [hopt0, C_6_jet_multivariate_comp_inner Index (N + 1) (fun p => d_pre p.1 p.2)
      (fun ε => x_i ε (τ ε)) (fun ε => x_j ε 0) (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hxj0_A)
      (hxiτ_0.symm ▸ hd_A) (funext hland), sub_self]
  · -- `q = 1`: `deriv (d_pre ∘ x_j) 0 - c_pre * (F(τ) * state_i) 1 ≡ 0`
    change jetTrunc (N + 1) (fun ε => finiteSourceState K_base.lift ε j (φ ε i j z) 1 -
      c_pre ε i j z * ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) 1) = 0
    let dpd : ℂ × MPt → Index → ℂ := fun p a => fderiv ℂ (fun y => d_pre p.1 y) p.2 (Pi.single a 1)
    have hdpdA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × MPt => dpd p a) (0, x_j 0 0) := fun a => by
      let ev : (ℂ × MPt →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : MPt))
      have hlin : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun q : ℂ × MPt => d_pre q.1 q.2) p
          ((0 : ℂ), Pi.single a (1 : ℂ))) (0, x_j 0 0) :=
        AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) hd_A.fderiv
      refine hlin.congr ?_
      filter_upwards [hd_A.eventually_analyticAt] with p hp
      have hcomp := hp.differentiableAt.hasFDerivAt.comp p.2
        ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
      have hfd : fderiv ℂ (fun y => d_pre p.1 y) p.2 = _ := hcomp.fderiv
      exact (congrArg (fun L => L (Pi.single a 1)) hfd).symm
    have hdpd_jA : ∀ a : Index, AnalyticAt ℂ (fun ε => dpd (ε, x_j ε 0) a) 0 := fun a =>
      AnalyticAt.comp (g := fun p => dpd p a) (f := fun ε => (ε, x_j ε 0))
        (hdpdA a) (analyticAt_id.prod (AnalyticAt.pi hxj0_A))
    have hdpd_iA : ∀ a : Index, AnalyticAt ℂ (fun ε => dpd (ε, x_i ε (τ ε)) a) 0 := fun a =>
      AnalyticAt.comp (g := fun p => dpd p a) (f := fun ε => (ε, x_i ε (τ ε)))
        (hxiτ_0.symm ▸ hdpdA a) (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
    have hst1_ev : (fun ε => finiteSourceState K_base.lift ε j (φ ε i j z) 1) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, dpd (ε, x_j ε 0) a * v_j ε a := by
      have hev1 := ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (AnalyticAt.pi hxj_A).eventually_analyticAt)
      have hev2 := (continuousAt_id.prodMk (AnalyticAt.pi hxj0_A).continuousAt).eventually hd_A.eventually_analyticAt
      filter_upwards [hev1, hev2] with ε h1ε h2ε
      have hx_diff : DifferentiableAt ℂ (x_j ε) 0 :=
        (AnalyticAt.comp (g := fun v : ℂ × ℂ => x_j v.1 v.2) (f := fun s : ℂ => (ε, s)) h1ε
          (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hd_diff : DifferentiableAt ℂ (d_pre ε) (x_j ε 0) :=
        (AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun y : MPt => (ε, y)) h2ε
          (analyticAt_const.prod analyticAt_id)).differentiableAt
      change deriv (fun s => K_base.lift.density ε (x_j ε s)) 0 = _
      have hcomp : HasDerivAt (fun s => d_pre ε (x_j ε s)) _ 0 :=
        hd_diff.hasFDerivAt.comp_hasDerivAt 0 hx_diff.hasDerivAt
      rw [hCan.2.2.2.2.1, hcomp.deriv]
      have hdecomp : v_j ε = ∑ a : Index, v_j ε a • (Pi.single a (1 : ℂ) : MPt) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [show deriv (x_j ε) 0 = v_j ε from rfl, hdecomp, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hopt1_ev : (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) (τ ε) 1) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, dpd (ε, x_i ε (τ ε)) a * v_i ε a := by
      have hev1 := (continuousAt_id.prodMk hτA.continuousAt).eventually
        (AnalyticAt.pi (hxi_A (τ 0) hτ0_in)).eventually_analyticAt
      have hev2 := (continuousAt_id.prodMk (AnalyticAt.pi hxiτ_A).continuousAt).eventually
        (hxiτ_0.symm ▸ hd_A).eventually_analyticAt
      filter_upwards [hev1, hev2] with ε h1ε h2ε
      have hx_diff : DifferentiableAt ℂ (x_i ε) (τ ε) :=
        (AnalyticAt.comp (g := fun v : ℂ × ℂ => x_i v.1 v.2) (f := fun s : ℂ => (ε, s)) h1ε
          (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hd_diff : DifferentiableAt ℂ (d_pre ε) (x_i ε (τ ε)) :=
        (AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun y : MPt => (ε, y)) h2ε
          (analyticAt_const.prod analyticAt_id)).differentiableAt
      change deriv (fun s => K_base.lift.density ε (x_i ε s)) (τ ε) = _
      have hcomp : HasDerivAt (fun s => d_pre ε (x_i ε s)) _ (τ ε) :=
        hd_diff.hasFDerivAt.comp_hasDerivAt (τ ε) hx_diff.hasDerivAt
      rw [hCan.2.2.2.2.1, hcomp.deriv]
      have hdecomp : v_i ε = ∑ a : Index, v_i ε a • (Pi.single a (1 : ℂ) : MPt) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [show deriv (x_i ε) (τ ε) = v_i ε from rfl, hdecomp, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hst1_A : AnalyticAt ℂ (fun ε => finiteSourceState K_base.lift ε j (φ ε i j z) 1) 0 :=
      (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hdpd_jA a).fun_mul (hvj_A a)).congr hst1_ev.symm
    rw [ft14j_jetTrunc_sub (N + 1) hst1_A (hc_eps.fun_mul (hFv_A 1)),
      ft14j_jetTrunc_mul (N + 1) hc_eps (hFv_A 1), hEv_τ 1,
      ft14j_jetTrunc_congr (N + 1) hst1_ev, ft14j_jetTrunc_congr (N + 1) hopt1_ev,
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun a _ => (hdpd_jA a).fun_mul (hvj_A a)),
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ (fun a _ => (hdpd_iA a).fun_mul (hvi_A a)),
      Finset.mul_sum]
    refine sub_eq_zero.2 (Finset.sum_congr rfl fun a _ => ?_)
    rw [ft14j_jetTrunc_mul (N + 1) (hdpd_jA a) (hvj_A a),
      ft14j_jetTrunc_mul (N + 1) (hdpd_iA a) (hvi_A a),
      hcollinear a, ft14j_jetTrunc_mul (N + 1) hc_eps (hvi_A a)]
    have hdpd_eq := C_6_jet_multivariate_comp_inner Index (N + 1) (fun p => dpd p a)
      (fun ε => x_i ε (τ ε)) (fun ε => x_j ε 0) (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hxj0_A)
      (hxiτ_0.symm ▸ hdpdA a) (funext hland)
    rw [hdpd_eq]
    ring


@[expose] public section

theorem S_5_ft14_step_s5_optical_v1_v1
    (h1 : T_6_jet_multivariate_comp_inner)
    (h2 : T_6_jet_trunc_residue)
    (h3 : T_6_jet_trunc_truncate)
    (h4 : T_5_ft14_step_jet_calculus_v1)
    (h5 : T_5_ft14_step_optical_ode_v1) :
    T_5_ft14_step_s5_optical_v1 := by
  have : FT14S5OptCtx := ⟨h1, h2, h3, h4, h5⟩
  intro N P
  exact ft14_stepS5OpticalCore (N := N) (P := P)

end

end ProjectiveTwistorEinsteinGerms.Cards

end
