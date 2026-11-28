module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_marked_finite_physical_metric_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_nine_stored_inverse_at_mark
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter FixedTangent CoordinateFields

open scoped Topology

/-- Descent of analytic germs through the actual four-evaluation coordinate
change, retaining amplitude as the first coordinate. Its spatial derivative
at the mark is the identity; its amplitude derivative need not vanish. -/
private theorem storedEvaluationAnalyticDescent (χ : ℂ × MPt → MPt) (f : ℂ × MPt → ℂ)
    (a : AnalyticAt ℂ χ (0,0)) (mark : χ (0,0) = 0)
    (spatial : HasFDerivAt (fun x : MPt => χ (0,x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (pulled : AnalyticAt ℂ (fun z : ℂ × MPt => f (z.1, χ z)) (0,0)) :
    AnalyticAt ℂ f (0,0) := by
  let b : ℂ × MPt := (0,0)
  let Φ := fun z : ℂ × MPt => (z.1, χ z)
  let M := (ContinuousLinearMap.fst ℂ ℂ MPt).prod (fderiv ℂ χ b)
  have hχ : HasFDerivAt Φ M b := (hasFDerivAt_fst).prodMk a.differentiableAt.hasFDerivAt
  have directional := a.differentiableAt.hasFDerivAt.comp (0 : MPt)
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) (0 : MPt))
  have fixed (v : MPt) : fderiv ℂ χ b (0,v) = v :=
    congrArg (fun L : MPt →L[ℂ] MPt => L v) (directional.unique spatial)
  have inj : Function.Injective M := by
    intro u v h
    have hz : M (u-v) = 0 := by rw [map_sub,h,sub_self]
    have hfst : (u-v).1 = 0 := congrArg Prod.fst hz
    have eq : (0,(u-v).2) = u-v := Prod.ext hfst.symm rfl
    have hsnd : fderiv ℂ χ b (u-v) = 0 := congrArg Prod.snd hz
    rw [← eq, fixed] at hsnd
    exact sub_eq_zero.mp (Prod.ext hfst hsnd)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.toLinearMap) rfl).mp inj
  let iso := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have hd : HasFDerivAt Φ (iso : _ →L[ℂ] _) b := by
    rw [show (iso : _ →L[ℂ] _) = M from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hχ
  have ha : AnalyticAt ℂ Φ b := analyticAt_fst.prod a
  have strict : HasStrictFDerivAt Φ (iso : _ →L[ℂ] _) b := hd.fderiv ▸ ha.hasStrictFDerivAt
  let e := strict.toOpenPartialHomeomorph Φ
  have src : b ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have inv : AnalyticAt ℂ e.symm (e b) := e.analyticAt_symm' src ha hd.fderiv
  have base : e b = b := Prod.ext rfl mark
  have path : AnalyticAt ℂ (fun z => f (Φ z)) (e.symm (e b)) := by rwa [e.left_inv src]
  have comp := path.comp (f := e.symm) inv
  have target : e.target ∈ 𝓝 (e b) := e.open_target.mem_nhds (e.map_source src)
  have result : AnalyticAt ℂ f (e b) := by
    apply comp.congr
    filter_upwards [target] with z hz
    exact congrArg f (e.right_inv hz)
  rwa [base] at result

private theorem chartProductAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} (A B : E → Matrix Index Index ℂ)
    (a : ∀ i j, AnalyticAt ℂ (fun y => A y i j) z)
    (b : ∀ i j, AnalyticAt ℂ (fun y => B y i j) z) (i j : Index) :
    AnalyticAt ℂ (fun y => (A y * B y) i j) z := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun n _ => (a i n).mul (b n j)

/-- Transfer analyticity of the actual auxiliary metric back to the physical
metric. The spatial Jacobian is computed from the same stored evaluation map. -/
private theorem storedPhysicalMetricAnalytic (Y : ℂ → StoredRayTuple ℂ) (g : ℂ → MetricField)
    (χ : ℂ × MPt → MPt)
    (hχ : AnalyticAt ℂ χ (0,0))
    (χeq : ∀ z : ℂ × MPt, χ z = storedEval (Y z.1) true z.2)
    (mark : χ (0,0) = 0)
    (spatial : HasFDerivAt (fun x : MPt => χ (0,x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hs : AnalyticAt ℂ (fun z : ℂ × MPt => Y z.1 (.density false) z.2) (0,0))
    (hs0 : Y 0 (.density false) 0 ≠ 0)
    (ha : ∀ i j, AnalyticAt ℂ (fun z : ℂ × MPt => generationAuxMetric (Y z.1) (g z.1) z.2 i j) (0,0)) :
    ∀ i j, AnalyticAt ℂ (fun z : ℂ × MPt => g z.1 z.2 i j) (0,0) := by
  let b : ℂ × MPt := (0,0)
  let J := fun z : ℂ × MPt => ActualNonlinearMetricPullback.jacobian (storedEval (Y z.1) true) z.2
  let σ := fun z : ℂ × MPt => Y z.1 (.density false) z.2
  let A := fun z : ℂ × MPt => generationAuxMetric (Y z.1) (g z.1) z.2
  have ja (i j : Index) : AnalyticAt ℂ (fun z => J z i j) b := by
    let v : MPt := Pi.single j 1
    have d : AnalyticAt ℂ (fun z => fderiv ℂ χ z ((0 : ℂ),v) i) b :=
      ((ContinuousLinearMap.proj i : MPt →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.apply ℂ MPt ((0 : ℂ),v)).analyticAt _).comp (f := fderiv ℂ χ) hχ.fderiv)
    apply d.congr
    filter_upwards [hχ.eventually_analyticAt] with z hz
    have h := hz.differentiableAt.hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) z.1 z.2)
    have e : (fun x => χ (z.1,x)) = storedEval (Y z.1) true := funext fun x => χeq _
    dsimp only [J]
    rw [ActualNonlinearMetricPullback.jacobian_apply, ← e]
    exact congrArg (fun l : MPt →L[ℂ] MPt => l v i) h.fderiv.symm
  have atMark : J b = 1 := by
    have e : (fun x => χ (0,x)) = storedEval (Y 0) true := funext fun x => χeq _
    ext i j
    change fderiv ℂ (storedEval (Y 0) true) 0 (Pi.single j 1) i = _
    rw [← e, spatial.fderiv]
    simp [Matrix.one_apply, Pi.single_apply]
  have jd : (J b).det ≠ 0 := by rw [atMark, Matrix.det_one]; exact one_ne_zero
  have jn := (AnalyticMatrixInverse.analyticAt_det J ja).continuousAt.eventually_ne jd
  have sn := hs.continuousAt.eventually_ne hs0
  let K := fun z => (J z)⁻¹
  let B := fun z => ((σ z ^ 2)⁻¹) • A z
  have ka (i j : Index) := AnalyticMatrixInverse.analyticAt_inverse_component J ja jd i j
  have ba (i j : Index) : AnalyticAt ℂ (fun z => B z i j) b :=
    ((hs.pow 2).inv (pow_ne_zero _ hs0)).mul (ha i j)
  have transport : (fun z : ℂ × MPt => (K z).transpose * B z * K z) =ᶠ[𝓝 b]
      fun z => g z.1 (χ z) := by
    filter_upwards [jn,sn] with z hj hn
    have hb : B z = (J z).transpose * g z.1 (χ z) * J z := by
      change (σ z ^ 2)⁻¹ • ((σ z ^ 2) • _) = _
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hn), one_smul, χeq]
      rfl
    have ku : IsUnit (J z).det := isUnit_iff_ne_zero.mpr hj
    have tr : (K z).transpose * (J z).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ ku, Matrix.transpose_one]
    have rightInv : J z * K z = 1 := Matrix.mul_nonsing_inv _ ku
    rw [hb]
    simp only [Matrix.mul_assoc, rightInv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, tr, Matrix.one_mul]
  intro i j
  apply storedEvaluationAnalyticDescent χ _ hχ mark spatial
  have h := chartProductAnalytic (fun z => (K z).transpose * B z) K
    (chartProductAnalytic (fun z => (K z).transpose) B (fun i j => ka j i) ba) ka i j
  exact h.congr (transport.mono fun z e => congrArg (fun m : Matrix Index Index ℂ => m i j) e)

/-- Recover the actual auxiliary metric from its ten symmetric inverse
entries, using nondegeneracy at the points where the recovery is claimed. -/
private theorem nineRecoverMetricFromInverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → Matrix Index Index ℂ) (b : E)
    (nd : ∀ᶠ z in 𝓝 b, (A z).det ≠ 0)
    (symm : ∀ᶠ z in 𝓝 b, ((A z)⁻¹).IsSymm)
    (packed : ∀ k, AnalyticAt ℂ (fun z => nineInverseEntries (A z)⁻¹ k) b) :
    ∀ i j, AnalyticAt ℂ (fun z => A z i j) b := by
  let K := fun z => (A z)⁻¹
  have flip (i j : Index) (h : AnalyticAt ℂ (fun z => K z j i) b) :
      AnalyticAt ℂ (fun z => K z i j) b :=
    h.congr (symm.mono fun _ hs => hs.apply i j)
  have entries (i j : Index) : AnalyticAt ℂ (fun z => K z i j) b := by
    rcases i with ⟨a,c⟩
    rcases j with ⟨d,e⟩
    fin_cases a <;> fin_cases c <;> fin_cases d <;> fin_cases e
    · exact packed 0
    · exact packed 2
    · exact packed 1
    · exact packed 3
    · exact flip _ _ (packed 2)
    · exact packed 7
    · exact flip _ _ (packed 5)
    · exact packed 8
    · exact flip _ _ (packed 1)
    · exact packed 5
    · exact packed 4
    · exact packed 6
    · exact flip _ _ (packed 3)
    · exact flip _ _ (packed 8)
    · exact flip _ _ (packed 6)
    · exact packed 9
  have h : (K b).det ≠ 0 :=
    ((A b).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr nd.self_of_nhds)).ne_zero
  intro i j
  apply (AnalyticMatrixInverse.analyticAt_inverse_component K entries h i j).congr
  exact nd.mono fun z hz => congrArg (fun m : Matrix Index Index ℂ => m i j)
    ((A z).nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hz))

/-- With the nine prescribed central conormals and the stored marked coordinate
and density data, the very same finite physical metric is jointly analytic
at the mark. No prior joint regularity of that metric is an input. -/
private theorem finitePhysicalMetricAnalyticAtMark (nineStoredInverseAtMark : T_6_3_nine_stored_inverse_at_mark) (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ)
    (g : ℂ → MetricField) (dom : HasCommonSkyBuffer D)
    (graphs : StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D
      (fun _ => Y) (.graph (false,false)))
    (metric : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedAuxiliaryMetric D (Y ε) (g ε))
    (symmetric : ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), ((generationAuxMetric (Y z.1) (g z.1) z.2)⁻¹).IsSymm)
    (flat : ∀ j i, nineSpinEntries (nineGraphCovectors
      (fun x q => Y 0 (.graph (false,false)) (x,q)) 0 j) i = algebraMap ℚ ℂ (nineFlatCovectors j i))
    (evalAnalytic : AnalyticAt ℂ (fun z : ℂ × MPt => storedEval (Y z.1) true z.2) (0,0))
    (mark : storedEval (Y 0) true 0 = 0)
    (spatial : HasFDerivAt (storedEval (Y 0) true) (ContinuousLinearMap.id ℂ MPt) 0)
    (density : AnalyticAt ℂ (fun z : ℂ × MPt => Y z.1 (.density false) z.2) (0,0))
    (unitDensity : Y 0 (.density false) 0 ≠ 0) :
    ∀ i j, AnalyticAt ℂ (fun z : ℂ × MPt => g z.1 z.2 i j) (0,0) := by
  let A := fun z : ℂ × MPt => generationAuxMetric (Y z.1) (g z.1) z.2
  have nd : ∀ᶠ z in 𝓝 ((0,0) : ℂ × MPt), (A z).det ≠ 0 := by
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ dom.1),
      continuous_fst.continuousAt.tendsto.eventually metric] with z hz hm
    exact (hm z.2 hz).1
  have packed := nineStoredInverseAtMark D Y g dom graphs metric symmetric flat
  exact storedPhysicalMetricAnalytic Y g _ evalAnalytic (fun _ => rfl) mark spatial density
    unitDensity (nineRecoverMetricFromInverse A _ nd symmetric packed)

/-- The stored central marking, stored density normalization, and joint chart
regularity provide the coordinate hypotheses used in physical metric descent. -/
private theorem markedFinitePhysicalMetricAnalytic (nineStoredInverseAtMark : T_6_3_nine_stored_inverse_at_mark) (P : GenerationPresentation) (D : GenerationDomains)
    (Y : ℂ → StoredRayTuple ℂ) (g : ℂ → MetricField) (physical normalized : RayTuple K5Chart)
    (dom : HasCommonSkyBuffer D) (center : IsActualCentralStorage D (Y 0) normalized)
    (chart : IsLaunchChartNormalization P D (Y 0) physical normalized)
    (reg : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (metric : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedAuxiliaryMetric D (Y ε) (g ε))
    (F : ℂ → MPt → Matrix Index Index ℂ) (γ : ℂ → MPt → MPt → ℂ → MPt) (ρ R K T : ℝ)
    (flow : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T)
    (flat : ∀ j i, nineSpinEntries (nineGraphCovectors (fun x q => Y 0 (.graph (false,false)) (x,q)) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)) :
    ∀ i j, AnalyticAt ℂ (fun z : ℂ × MPt => g z.1 z.2 i j) (0,0) := by
  rcases dom with ⟨hr,hdir,ha,ho,ht,hc,hm,hx,buffer⟩
  have dom' : HasCommonSkyBuffer D := ⟨hr,hdir,ha,ho,ht,hc,hm,hx,buffer⟩
  obtain ⟨_,_,parents⟩ := buffer
  have hx0 := hx 0 (Metric.mem_ball_self hr)
  let ins := fun z : ℂ × MPt => ((0 : GenerationParam 0),z)
  have ai : AnalyticAt ℂ ins (0,0) := analyticAt_const.prod analyticAt_id
  have evalA : AnalyticAt ℂ (fun z : ℂ × MPt => storedEval (Y z.1) true z.2) (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro i
    have mem := (parents (.evaluation true i)).2.2.1 (hx0.1 true i)
    exact ((reg (.evaluation true i)) (ins (0,0)) ⟨Set.mem_univ _, by simp [ins], mem⟩).comp (f := ins) ai
  have denA : AnalyticAt ℂ (fun z : ℂ × MPt => Y z.1 (.density false) z.2) (0,0) := by
    have mem := (parents (.density false)).2.2.1 (hx0.2.1 false)
    exact ((reg (.density false)) (ins (0,0)) ⟨Set.mem_univ _, by simp [ins], mem⟩).comp (f := ins) ai
  rcases normalized with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases physical with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  have den0 := (chart.2.2 0 (Metric.mem_ball_self hr)).2.2.2.1 rfl

  have mark : storedEval (Y 0) true 0 = 0 := center.2.1
  have rpos : 0 < ρ := lt_trans flow.self_of_nhds.1 flow.self_of_nhds.2.2.1
  have atmark : Metric.ball (0 : MPt) ρ ∈ 𝓝 (storedEval (Y 0) true 0) := by
    rw [mark]
    exact Metric.ball_mem_nhds _ rpos
  have lands : ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), storedEval (Y z.1) true z.2 ∈ Metric.ball (0 : MPt) ρ :=
    evalA.continuousAt atmark
  have symmetric : ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), ((generationAuxMetric (Y z.1) (g z.1) z.2)⁻¹).IsSymm := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually flow, lands] with z hz inside
    have hs := (hz.2.2.2.2.1 _ (mem_ball_zero_iff.mp inside)).2.1
    have pull : (ActualNonlinearMetricPullback.pullback (storedEval (Y z.1) true) (g z.1) z.2).IsSymm := by
      ext i j
      exact ActualNonlinearMetricPullback.pullback_symmetric_at _ _ _ hs j i
    exact (pull.smul (Y z.1 (.density false) z.2 ^ 2)).inv
  exact (finitePhysicalMetricAnalyticAtMark nineStoredInverseAtMark) D Y g dom' (reg _) metric symmetric flat evalA
    center.2.1 center.2.2.2.1 denA (den0 ▸ one_ne_zero)

/-- The card `T_6_3_marked_finite_physical_metric_analytic`. -/
theorem S_6_3_marked_finite_physical_metric_analytic_v1
    (h1 : T_6_3_nine_stored_inverse_at_mark) :
    T_6_3_marked_finite_physical_metric_analytic := by
  unfold T_6_3_marked_finite_physical_metric_analytic
  intro P D Y g physical normalized dom center chart reg metric F γ ρ R K T flow flat
  exact @markedFinitePhysicalMetricAnalytic h1 P D Y g physical normalized dom center chart reg metric F γ ρ R K T flow flat

end ProjectiveTwistorEinsteinGerms.Cards
