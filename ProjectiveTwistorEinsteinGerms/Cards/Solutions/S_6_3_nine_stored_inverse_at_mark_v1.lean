module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_nine_stored_inverse_at_mark
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_direction_analytic_recovery
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Filter

open scoped Topology BigOperators

private theorem nineSystemSample {K : Type} [CommRing K] (ell : Fin 9 → Fin 4 → K) (j : Fin 9) :
    nineDirectionSystem ell j.castSucc = nineQuadRow (ell j) := by
  fin_cases j <;> rfl

/-- Checking the four marked covector entries at the nine central directions
supplies the flat system used in inversion. -/
private theorem nineSystemAtFlat (ell : Fin 9 → Fin 4 → ℂ)
    (h : ∀ k a, ell k a = algebraMap ℚ ℂ (nineFlatCovectors k a)) :
    nineDirectionSystem ell = (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) := by
  funext i j
  change nineDirectionSystem ell i j = algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors i j)
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change (![0,0,0,2,0,-2,0,0,0,0] : Fin 10 → ℂ) j =
      algebraMap ℚ ℂ ((![0,0,0,2,0,-2,0,0,0,0] : Fin 10 → ℚ) j)
    fin_cases j <;> norm_num
  · rw [nineSystemSample, nineSystemSample]
    fin_cases j <;> simp [nineQuadRow,h]

private theorem nineEvalActual (A : Matrix Index Index ℂ) (hs : A.IsSymm) (v : Index → ℂ) :
    dotProduct (nineQuadRow (nineSpinEntries v)) (nineInverseEntries A) =
      dotProduct v (A.mulVec v) := by
  have h01 := hs.apply (0,0) (1,0)
  have h02 := hs.apply (0,0) (0,1)
  have h03 := hs.apply (0,0) (1,1)
  have h12 := hs.apply (1,0) (0,1)
  have h13 := hs.apply (1,0) (1,1)
  have h23 := hs.apply (0,1) (1,1)
  simp [nineQuadRow,nineSpinEntries,nineInverseEntries,dotProduct,Matrix.mulVec,
    Fin.sum_univ_succ,Fintype.sum_prod_type,h01,h02,h03,h12,h13,h23]
  ring

private theorem nineTraceActual (A : Matrix Index Index ℂ) (hs : A.IsSymm) :
    dotProduct (![0,0,0,2,0,-2,0,0,0,0] : Fin 10 → ℂ) (nineInverseEntries A) =
      ∑ i : Index, ∑ j : Index, metric i j * A i j := by
  have h03 := hs.apply (0,0) (1,1)
  have h12 := hs.apply (1,0) (0,1)
  simp [nineInverseEntries,dotProduct,Fin.sum_univ_succ,Fintype.sum_prod_type,
    metric,epsilonLower,h03,h12]
  ring

/-- The displayed ten linear equations apply to the ten actual entries of
the symmetric inverse auxiliary metric, in the existing normalizer interface. -/
private theorem nineActualSystem (r : ℝ) (f : MPt → K5Dir → ℂ) (g : MetricField) (x : MPt)
    (hx : x ∈ Metric.ball (0 : MPt) r) (hg : IsNineDirectionMetric r f g)
    (hs : ((g x)⁻¹).IsSymm) :
    (nineDirectionSystem (fun j => nineSpinEntries (nineGraphCovectors f x j))).mulVec
      (nineInverseEntries ((g x)⁻¹)) = nineTraceRhs := by
  obtain ⟨_, trace, nulls⟩ := hg x hx
  funext n
  refine Fin.lastCases ?_ (fun j => ?_) n
  · change dotProduct _ _ = 4
    exact (nineTraceActual _ hs).trans trace
  · simp only [Matrix.mulVec, nineSystemSample, nineTraceRhs, Fin.lastCases_castSucc]
    rw [nineEvalActual _ hs]
    let u : ℂ × ℂ := nineDirectionGrid j
    have grid : u.1 ∈ ({-1,0,1} : Set ℂ) ∧ u.2 ∈ ({-1,0,1} : Set ℂ) := by
      fin_cases j <;> norm_num [u,nineDirectionGrid]
    exact nulls u.1 u.2 grid.1 grid.2

/-- Read joint regularity of the inverse metric from the actual sampled
scalar graphs. The metric field is not assumed regular in the parameter. -/
private theorem nineAnalyticActualInverse (nineDirectionAnalyticRecovery : T_5_2_nine_direction_analytic_recovery) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (z : E) (r : E → ℝ) (f : E → MPt → K5Dir → ℂ) (g : E → MetricField) (x : E → MPt)
    (valid : ∀ᶠ y in 𝓝 z, x y ∈ Metric.ball (0 : MPt) (r y) ∧
      IsNineDirectionMetric (r y) (f y) (g y) ∧ (((g y) (x y))⁻¹).IsSymm)
    (analytic : ∀ j i, AnalyticAt ℂ (fun y =>
      nineSpinEntries (nineGraphCovectors (f y) (x y) j) i) z)
    (flat : ∀ j i, nineSpinEntries (nineGraphCovectors (f z) (x z) j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)) :
    ∀ j, AnalyticAt ℂ (fun y => nineInverseEntries (((g y) (x y))⁻¹) j) z := by
  let ell := fun y j => nineSpinEntries (nineGraphCovectors (f y) (x y) j)
  let M := fun y => nineDirectionSystem (ell y)
  have hM (i j : Fin 10) : AnalyticAt ℂ (fun y => M y i j) z := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact analyticAt_const
    · change AnalyticAt ℂ (fun y => nineDirectionSystem (ell y) k.castSucc j) z
      simp_rw [nineSystemSample]
      fin_cases j <;> simp only [nineQuadRow] <;> first
      | exact (analytic k _).mul (analytic k _)
      | exact (analyticAt_const.mul (analytic k _)).mul (analytic k _)
  exact (nineDirectionAnalyticRecovery z M (fun y => nineInverseEntries (((g y) (x y))⁻¹)) hM
    (nineSystemAtFlat _ flat) nineTraceRhs (valid.mono fun y hy => nineActualSystem _ _ _ _ hy.1 hy.2.1 hy.2.2)).2

/-- Differentiate the stored scalar graph in the spatial direction while
keeping the amplitude fixed. Joint graph analyticity supplies joint
analyticity of the sampled null covector in these same coordinates. -/
private theorem nineStoredGradient (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ)
    (analytic : StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D
      (fun _ => Y) (.graph (false,false)))
    (q : K5Dir) (a : MPt) (mem : (a,q) ∈ D.parent (.graph (false,false))) (v : MPt) :
    AnalyticAt ℂ (fun z : ℂ × MPt => fderiv ℂ (fun x => Y z.1 (.graph (false,false)) (x,q)) z.2 v) (0,a) := by
  let H := fun z : ℂ × MPt => Y z.1 (.graph (false,false)) (z.2,q)
  let ins := fun z : ℂ × MPt => ((0 : GenerationParam 0),z.1,(z.2,q))
  have source : ins (0,a) ∈ (Set.univ : Set (GenerationParam 0)) ×ˢ
      (Metric.closedBall (0 : ℂ) 0 ×ˢ D.parent (.graph (false,false))) :=
    ⟨Set.mem_univ _, by simp [ins], mem⟩
  have put : AnalyticAt ℂ ins (0,a) :=
    analyticAt_const.prod (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hH : AnalyticAt ℂ H (0,a) :=
    (analytic (ins (0,a)) source).comp (f := ins) put
  have hd : AnalyticAt ℂ (fun z => fderiv ℂ H z ((0 : ℂ),v)) (0,a) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ),v)).analyticAt _).comp (f := fderiv ℂ H) hH.fderiv
  apply hd.congr
  filter_upwards [hH.eventually_analyticAt] with z hz
  have comp := hz.differentiableAt.hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) z.1 z.2)
  exact (congrArg (fun L : MPt →L[ℂ] ℂ => L v) comp.fderiv).symm

/-- In the finite normalizer, recover the inverse auxiliary metric near the
mark jointly in amplitude and point from the very same stored finite lift. -/
private theorem nineStoredInverseAtMark (nineDirectionAnalyticRecovery : T_5_2_nine_direction_analytic_recovery) (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ)
    (g : ℂ → MetricField) (dom : HasCommonSkyBuffer D)
    (hY : StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D
      (fun _ => Y) (.graph (false,false)))
    (metric : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedAuxiliaryMetric D (Y ε) (g ε))
    (symmetric : ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), ((generationAuxMetric (Y z.1) (g z.1) z.2)⁻¹).IsSymm)
    (flat : ∀ j i, nineSpinEntries (nineGraphCovectors
      (fun x q => Y 0 (.graph (false,false)) (x,q)) 0 j) i = algebraMap ℚ ℂ (nineFlatCovectors j i)) :
    ∀ j, AnalyticAt ℂ (fun z : ℂ × MPt => nineInverseEntries
      ((generationAuxMetric (Y z.1) (g z.1) z.2)⁻¹) j) (0,0) := by
  let graphs := fun z : ℂ × MPt => fun (x : MPt) (q : K5Dir) => Y z.1 (.graph (false,false)) (x,q)
  obtain ⟨hr, hdir, _, _, _, _, _, hcore, _, _, hparent⟩ := dom
  have valid : ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), z.2 ∈ Metric.ball (0 : MPt) D.pointRadius ∧
      IsNineDirectionMetric D.pointRadius (graphs z) (generationAuxMetric (Y z.1) (g z.1)) ∧
      ((generationAuxMetric (Y z.1) (g z.1) z.2)⁻¹).IsSymm := by
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hr),
      continuous_fst.continuousAt.tendsto.eventually metric, symmetric] with u hu hm hs
    exact ⟨hu,hm,hs⟩
  apply (nineAnalyticActualInverse nineDirectionAnalyticRecovery) (0,0) (fun _ => D.pointRadius) graphs
    (fun z => generationAuxMetric (Y z.1) (g z.1)) Prod.snd valid _ flat
  intro j i
  let u : ℂ × ℂ := nineDirectionGrid j
  let q : K5Dir := ![u.1,u.2]
  have norm : ‖q‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    fin_cases j <;> fin_cases l <;> norm_num [q,u,nineDirectionGrid]
  have hpt : (0 : MPt) ∈ Metric.ball (0 : MPt) D.pointRadius := Metric.mem_ball_self hr
  have inside := ((hcore 0 hpt).2.2 (false,false) q (norm.trans_lt hdir)).1
  have hp := (hparent (.graph (false,false))).2.2.1 inside
  have grad (a : Index) := nineStoredGradient D Y hY q 0 hp (Pi.single a 1)
  fin_cases i <;> exact grad _

/-- The card `T_6_3_nine_stored_inverse_at_mark`. -/
theorem S_6_3_nine_stored_inverse_at_mark_v1
    (h1 : T_5_2_nine_direction_analytic_recovery) :
    T_6_3_nine_stored_inverse_at_mark := by
  unfold T_6_3_nine_stored_inverse_at_mark
  intro D Y g dom hY metric symmetric flat
  exact @nineStoredInverseAtMark h1 D Y g dom hY metric symmetric flat

end ProjectiveTwistorEinsteinGerms.Cards
