module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_graph_normal_ideal
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped BigOperators Topology NNReal ENNReal

section Secant

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private noncomputable def d1_secantProjection {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    E × E →L[𝕜] E :=
  if i.succAbove j < i then ContinuousLinearMap.fst 𝕜 E E else ContinuousLinearMap.snd 𝕜 E E

private noncomputable def d1_secantTerm {n : ℕ} (p : E [×n + 1]→L[𝕜] F)
    (i : Fin (n + 1)) : (E × E) [×n]→L[𝕜] (E →L[𝕜] F) :=
  ((p.curryMid i).flipMultilinear).compContinuousLinearMap (d1_secantProjection i)

private theorem d1_secantTerm_norm {n : ℕ} (p : E [×n + 1]→L[𝕜] F)
    (i : Fin (n + 1)) : ‖d1_secantTerm p i‖ ≤ ‖p‖ := by
  have hproj : ∀ j : Fin n, ‖d1_secantProjection (𝕜 := 𝕜) (E := E) i j‖ ≤ 1 := by
    intro j
    unfold d1_secantProjection
    split
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa only [one_mul, ContinuousLinearMap.coe_fst'] using norm_fst_le z
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa only [one_mul, ContinuousLinearMap.coe_snd'] using norm_snd_le z
  have hflip : ‖(p.curryMid i).flipMultilinear‖ ≤ ‖p‖ := by
    rw [← p.norm_curryMid i]
    unfold ContinuousLinearMap.flipMultilinear
    exact MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  unfold d1_secantTerm
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hproj j)).trans hflip)

private theorem d1_secantTerm_sum {n : ℕ} (p : E [×n + 1]→L[𝕜] F) (a b : E) :
    (∑ i : Fin (n + 1), d1_secantTerm p i) (fun _ => (a, b)) (a - b) =
      p (fun _ => a) - p (fun _ => b) := by
  have h : p (fun _ => a) - p (fun _ => b) =
      ∑ i : Fin (n + 1), p (fun j => if j < i then a else if j = i then a - b else b) := by
    simpa only [Finset.piecewise_univ, Finset.mem_univ, ite_true,
      ContinuousMultilinearMap.coe_coe] using
      p.toMultilinearMap.map_piecewise_sub_map_piecewise
        (fun _ => a) (fun _ => b) (fun _ => b) Finset.univ
  rw [h]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d1_secantTerm
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.flipMultilinear_apply_apply, ContinuousMultilinearMap.curryMid_apply]
  congr 1
  refine Fin.insertNth_eq_iff.mpr ⟨by simp, funext fun j => ?_⟩
  simp only [Fin.removeNth]
  by_cases hj : i.succAbove j < i
  · simp [d1_secantProjection, hj]
  · simp [d1_secantProjection, hj, Fin.succAbove_ne]

private noncomputable def d1_secantSeries (p : FormalMultilinearSeries 𝕜 E F) :
    FormalMultilinearSeries 𝕜 (E × E) (E →L[𝕜] F) :=
  fun n => ∑ i : Fin (n + 1), d1_secantTerm (p (n + 1)) i

private theorem d1_secantSeries_radius_pos (p : FormalMultilinearSeries 𝕜 E F)
    (hp : 0 < p.radius) : 0 < (d1_secantSeries p).radius := by
  obtain ⟨r, hr, hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  let t : ℝ≥0 := r / 2
  have ht_eq : (t : ℝ) = (r : ℝ) / 2 := by simp [t]
  have ht0 : (0 : ℝ) < t := ht_eq ▸ div_pos hr0 (by norm_num)
  have ht : (0 : ℝ≥0∞) < t := by exact_mod_cast ht0
  have hcount : ∀ n : ℕ, n + 1 ≤ (2 : ℕ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  refine ht.trans_le ((d1_secantSeries p).le_radius_of_bound (r := t) (C / r) fun n => ?_)
  have hnorm : ‖d1_secantSeries p n‖ ≤ (2 : ℝ) ^ n * ‖p (n + 1)‖ := by
    calc
      ‖d1_secantSeries p n‖ ≤ ∑ i : Fin (n + 1), ‖d1_secantTerm (p (n + 1)) i‖ :=
        norm_sum_le Finset.univ (fun i : Fin (n + 1) => d1_secantTerm (p (n + 1)) i)
      _ ≤ ∑ _i : Fin (n + 1), ‖p (n + 1)‖ :=
        Finset.sum_le_sum fun i _ => d1_secantTerm_norm (p (n + 1)) i
      _ = (↑(n + 1) : ℝ) * ‖p (n + 1)‖ := by simp
      _ ≤ (2 : ℝ) ^ n * ‖p (n + 1)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact_mod_cast hcount n
  calc
    ‖d1_secantSeries p n‖ * (t : ℝ) ^ n ≤
        (2 : ℝ) ^ n * ‖p (n + 1)‖ * ((r : ℝ) / 2) ^ n := by
          rw [← ht_eq]
          exact mul_le_mul_of_nonneg_right hnorm (pow_nonneg ht0.le n)
    _ = ‖p (n + 1)‖ * (r : ℝ) ^ n := by
      rw [mul_right_comm, ← mul_pow, show (2 : ℝ) * ((r : ℝ) / 2) = r by ring, mul_comm]
    _ = (‖p (n + 1)‖ * (r : ℝ) ^ (n + 1)) / r := by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne']
    _ ≤ C / r := div_le_div_of_nonneg_right (hC (n + 1)) hr0.le

/-- An analytic function has an analytic linear factor for its two-point difference near the
diagonal. The coefficient of degree `n` uses the `n + 1` slots of the next coefficient of `f`.
All the variables of `f`, including chart parameters, vary in this identity. -/
private theorem d1_analytic_secant [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) :
    ∃ L : E × E → (E →L[𝕜] F), AnalyticAt 𝕜 L (x, x) ∧
      ∀ᶠ y in 𝓝 (x, x), f y.1 - f y.2 = L y (y.1 - y.2) := by
  obtain ⟨p, hp⟩ := hf
  let q := d1_secantSeries p
  have hq : 0 < q.radius := d1_secantSeries_radius_pos p hp.radius_pos
  let L := fun y : E × E => q.sum (y - (x, x))
  have hL : HasFPowerSeriesOnBall L q (x, x) q.radius := by
    simpa only [zero_add] using (q.hasFPowerSeriesOnBall hq).comp_sub (x, x)
  refine ⟨L, hL.analyticAt, ?_⟩
  filter_upwards [continuousAt_fst.tendsto.eventually hp.eventually_hasSum_sub,
    continuousAt_snd.tendsto.eventually hp.eventually_hasSum_sub,
    hL.eventually_hasSum_sub] with y h₁ h₂ h₃
  let a : E := y.1 - x
  let b : E := y.2 - x
  have hd : a - b = y.1 - y.2 := by dsimp [a, b]; abel
  have hs₁ : HasSum (fun n : ℕ => p (n + 1) (fun _ => a) - p (n + 1) (fun _ => b))
      (f y.1 - f y.2) := by
    have h₀ : p 0 (fun _ => y.1 - x) = p 0 (fun _ => y.2 - x) :=
      congrArg (p 0) (Subsingleton.elim _ _)
    simpa only [Finset.sum_range_one, h₀, sub_self, sub_zero] using
      (hasSum_nat_add_iff' 1).2 (h₁.sub h₂)
  have hs₂ : HasSum (fun n : ℕ => q n (fun _ => (a, b)) (y.1 - y.2))
      (L y (y.1 - y.2)) :=
    h₃.mapL (ContinuousLinearMap.apply 𝕜 F (y.1 - y.2))
  refine hs₁.unique ?_
  refine HasSum.congr_fun hs₂ fun n => ?_
  symm
  change q n (fun _ => (a, b)) (y.1 - y.2) = _
  calc
    q n (fun _ => (a, b)) (y.1 - y.2) = q n (fun _ => (a, b)) (a - b) := by rw [hd]
    _ = _ := d1_secantTerm_sum (p (n + 1)) a b

end Secant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem d1_analyticSecant_diagonal {f : E → ℂ} {q : E}
    {L : E × E → (E →L[ℂ] ℂ)} (hL : AnalyticAt ℂ L (q, q))
    (hsec : ∀ᶠ p in 𝓝 (q, q), f p.1 - f p.2 = L p (p.1 - p.2)) :
    ∀ᶠ x in 𝓝 q, L (x, x) = fderiv ℂ f x := by
  have hdiag : ContinuousAt (fun x : E => (x, x)) q := continuousAt_id.prodMk continuousAt_id
  filter_upwards [hdiag.tendsto.eventually hL.eventually_analyticAt,
    hdiag.tendsto.eventually hsec.eventually_nhds] with x hxL hxid
  have hslice : AnalyticAt ℂ (fun y => (y, x)) x := analyticAt_id.prod analyticAt_const
  have hdiff : DifferentiableAt ℂ (fun y => L (y, x)) x :=
    (hxL.fun_comp (f := fun y : E => (y, x)) hslice).differentiableAt
  have hprod : HasFDerivAt (fun y => L (y, x) (y - x)) (L (x, x)) x := by
    simpa only [sub_self, ContinuousLinearMap.comp_id, map_zero, add_zero] using
      hdiff.hasFDerivAt.clm_apply (hasFDerivAt_sub_const (𝕜 := ℂ) (x := x) x)
  have heq : (fun y => f y - f x) =ᶠ[𝓝 x] (fun y => L (y, x) (y - x)) :=
    hslice.continuousAt.tendsto.eventually hxid
  have hdf : HasFDerivAt f (L (x, x)) x := by
    simpa only [sub_add_cancel] using (hprod.congr_of_eventuallyEq heq).add_const (f x)
  exact hdf.fderiv.symm

private theorem d1_analyticGraph_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : E} {g : E → ι → ℂ} (hg : AnalyticAt ℂ g q)
    {f : E × (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f (q, g q)) :
    ∃ a : ι → E × (ι → ℂ) → ℂ,
      (∀ i, AnalyticAt ℂ (a i) (q, g q)) ∧
      (∀ᶠ p in 𝓝 (q, g q), f p - f (p.1, g p.1) =
        ∑ i, a i p * (p.2 i - g p.1 i)) ∧
      ∀ i, (fun t => a i (t, g t)) =ᶠ[𝓝 q]
        fun t => fderiv ℂ f (t, g t) (0, Pi.single i 1) := by
  obtain ⟨L, hL, hsec⟩ := d1_analytic_secant hf
  let graphProjection := fun p : E × (ι → ℂ) => (p.1, g p.1)
  let pair := fun p : E × (ι → ℂ) => (p, graphProjection p)
  let a := fun i p => L (pair p) (0, Pi.single i 1)
  have hproj : AnalyticAt ℂ graphProjection (q, g q) :=
    analyticAt_fst.prod (hg.fun_comp analyticAt_fst)
  have hpair : AnalyticAt ℂ pair (q, g q) := analyticAt_id.prod hproj
  have hLpair : AnalyticAt ℂ (fun p => L (pair p)) (q, g q) := hL.fun_comp (f := pair) hpair
  have ha (i : ι) : AnalyticAt ℂ (a i) (q, g q) :=
    ((ContinuousLinearMap.apply ℂ ℂ (0, Pi.single i 1)).analyticAt
      (L (pair (q, g q)))).fun_comp (f := fun p => L (pair p)) hLpair
  refine ⟨a, ha, ?_, ?_⟩
  · filter_upwards [hpair.continuousAt.tendsto.eventually hsec] with p hp
    change f p - f (graphProjection p) = _ at hp
    rw [hp]
    have hd : p - graphProjection p = (0, p.2 - g p.1) := by ext <;> simp [graphProjection]
    change L (pair p) (p - graphProjection p) = _
    rw [hd]
    let N := (L (pair p)).comp (ContinuousLinearMap.inr ℂ E (ι → ℂ))
    calc
      L (pair p) (0, p.2 - g p.1) = N (p.2 - g p.1) := by
        simp only [N, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      _ = ∑ i, N.comp (ContinuousLinearMap.single (R := ℂ) (φ := fun _ : ι => ℂ) i)
          (p.2 i - g p.1 i) :=
        (ContinuousLinearMap.sum_comp_single ℂ (fun _ : ι => ℂ) N (p.2 - g p.1)).symm
      _ = ∑ i, a i p * (p.2 i - g p.1 i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        let S := ContinuousLinearMap.single (R := ℂ) (φ := fun _ : ι => ℂ) i
        change N.comp S (p.2 i - g p.1 i) = _
        calc
          N.comp S (p.2 i - g p.1 i) = (p.2 i - g p.1 i) * N.comp S 1 := by
            simpa only [smul_eq_mul, mul_one] using (N.comp S).map_smul (p.2 i - g p.1 i) (1 : ℂ)
          _ = _ := by rw [mul_comm]; rfl
  · intro i
    have hgraph : AnalyticAt ℂ (fun t => (t, g t)) q := analyticAt_id.prod hg
    filter_upwards [hgraph.continuousAt.tendsto.eventually (d1_analyticSecant_diagonal hL hsec)]
      with t ht
    exact DFunLike.congr_fun ht (0, Pi.single i 1)

/-- Graph division in the analytic local ring, with its coefficient restrictions identified
with the actual vertical partial derivatives as germs along the graph. -/
private theorem d1_analyticGraph_coefficients {ι : Type*} [Fintype ι] [DecidableEq ι] {q : E}
    (g : E → ι → ℂ) (hg : AnalyticAt ℂ g q) (f : D1AnalyticGerm (q, g q)) :
    ∃ a : ι → D1AnalyticGerm (q, g q),
      f - d1_analyticGraph_parameters q (g q) (d1_analyticGraph_restrict g hg f) =
        ∑ i, a i * d1_analyticGraph_normal g hg i ∧
      ∀ i, d1_analyticGraph_restrict g hg (a i) =
        d1_analyticGraph_restrict g hg (d1_analyticGerm_directional f (0, Pi.single i 1)) := by
  obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep f
  obtain ⟨a, ha, hsum, hdiff⟩ := d1_analyticGraph_expansion hg hf
  refine ⟨fun i => d1_analyticGerm_mk (a i) (ha i), ?_, ?_⟩
  · let toGerm := Germ.coeRingHom (R := ℂ) (𝓝 (q, g q))
    let inc := (d1_analyticGermSubring (q, g q)).subtype
    have heq : toGerm (fun p => f p - f (p.1, g p.1)) =
        toGerm (∑ i, fun p => a i p * (p.2 i - g p.1 i)) := by
      rw [Finset.sum_fn]
      exact Germ.coe_eq.mpr hsum
    apply Subtype.ext
    change toGerm (fun p => f p - f (p.1, g p.1)) =
      inc (∑ i, d1_analyticGerm_mk (a i) (ha i) * d1_analyticGraph_normal g hg i)
    rw [heq, map_sum, map_sum]
    rfl
  · intro i
    exact Subtype.ext (Germ.coe_eq.mpr (hdiff i))

/-- The ideal of a holomorphic graph is generated by its finitely many normal coordinates. -/
private theorem d1_analyticGraph_ideal {ι : Type*} [Fintype ι] {q : E}
    (g : E → ι → ℂ) (hg : AnalyticAt ℂ g q) :
    RingHom.ker (d1_analyticGraph_restrict g hg).toRingHom =
      Ideal.span (Set.range (d1_analyticGraph_normal g hg)) := by
  classical
  apply le_antisymm
  · intro f hf
    change d1_analyticGraph_restrict g hg f = 0 at hf
    obtain ⟨a, ha, _⟩ := d1_analyticGraph_coefficients g hg f
    rw [hf, map_zero, sub_zero] at ha
    rw [ha]
    exact Submodule.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact d1_analyticGraph_restrict_normal g hg i

/-- The graph equation generates the analytic ideal, and differentiation kills the
quadratic part along the graph, giving the vertical derivative of each coefficient. -/
theorem S_d_1_analytic_graph_normal_ideal_v1 : T_d_1_analytic_graph_normal_ideal := by
  intro E ι _ _ _ _ q g hg
  exact ⟨d1_analyticGraph_ideal g hg, d1_analyticGraph_coefficients g hg⟩

end ProjectiveTwistorEinsteinGerms.Cards
