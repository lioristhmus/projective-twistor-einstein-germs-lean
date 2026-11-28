module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_marked_stored_north_angle_eq_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_graph_conormal_kills_direction_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_graph_jet_spatial_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_submersion
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

private theorem analyticAt_storedResidue {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : GenerationParam 0 → ℂ → E → ℂ} {U : Set E}
    (h : componentAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 U f)
    {z : E} (hz : z ∈ U) : AnalyticAt ℂ (f 0 0) z := by
  let ins : E → GenerationParam 0 × ℂ × E := fun v => (0,0,v)
  exact (h (ins z) ⟨Set.mem_univ _,by simp [ins],hz⟩).comp (f := ins)
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))

/-- At the marked physical point, the old angle of the stored north-north
scalar graph at zero direction is zero. The physical sky submersion is
used on the residue slice at the actual old angle. -/
private theorem markedStoredNorthAngle_eq_zero (graphConormal_kills_directionDerivative : T_5_2_graph_conormal_kills_direction_derivative) (graphJetSpatialKernel_of_physicalIncidence : T_5_2_graph_jet_spatial_kernel)
    (submersion : T_4_2_sky_submersion)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D (Y 0) (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D (Y 0) S)
    (regularity : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) :
    (Y 0 (.graphDirectionInverse (false,false) 0) (0,0),
      Y 0 (.graphDirectionInverse (false,false) 1) (0,0)) = (0 : ℂ × ℂ) := by
  let i : K5Chart := (false,false)
  let c := P.physicalChart i
  let φ := hitTransition F γ T R P.physicalChart
  let old := fun p : MPt × (ℂ × ℂ) =>
    skyFamily F γ T R P.physicalChart p.1 c.1 c.2 p.2
  let w : MPt × (ℂ × ℂ) → P9Pt := fun p => atlasCoord φ (old p) i
  let X := storedEval (Y 0) true
  let E := storedEval (Y 0) false
  let J := storedMoser (Y 0) i true
  let f : MPt × K5Dir → ℂ := Y 0 (.graph i)
  let U := fun p : MPt × K5Dir =>
    (Y 0 (.graphDirectionInverse i 0) p,Y 0 (.graphDirectionInverse i 1) p)
  let k := fun q : K5Dir => (F 0).mulVec (nullDir c (U (0,q)))
  obtain ⟨rpos,dirpos,_,_,_,_,_,cores,_,_,parents⟩ := dom
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := S
  obtain ⟨_,x0,_,dX,_,_,_⟩ := center
  change X 0 = 0 at x0
  change HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0 at dX
  obtain ⟨_,_,atPoint⟩ := stored
  let W := Metric.ball (0 : MPt) D.pointRadius
  let Q := Metric.ball (0 : K5Dir) D.directionRadius
  have zeroW : (0 : MPt) ∈ W := mem_ball_self rpos
  have zeroQ : (0 : K5Dir) ∈ Q := mem_ball_self (zero_lt_one.trans dirpos)
  have known (x : MPt) (q : K5Dir) (hx : x ∈ W) (hq : q ∈ Q) :
      AtlasInChart (fun j l => hitOverlap F γ T R (P.physicalChart j) (P.physicalChart l))
        (old (X x,U (x,q))) i ∧
      (∀ s, w (X x,U (x,q)) ∈ D.core (.moser i true s)) ∧
      J (w (X x,U (x,q))) = angularGraphJet f (x,q) := by
    obtain ⟨ho,_,_,core,_,_,jet⟩ := (atPoint x hx).2.2.2.2 i q (mem_ball_zero_iff.mp hq)
    exact ⟨ho,core,jet⟩
  have hU (q : K5Dir) (hq : q ∈ Q) : AnalyticAt ℂ U (0,q) := by
    have hs (s : Fin 2) : AnalyticAt ℂ
        (fun p : MPt × K5Dir => Y 0 (.graphDirectionInverse i s) p) (0,q) :=
      analyticAt_storedResidue (f := fun _ ε (p : MPt × K5Dir) => Y ε (.graphDirectionInverse i s) p)
        (U := D.parent (.graphDirectionInverse i s)) (regularity (.graphDirectionInverse i s))
        ((parents _).2.2.1 (((cores 0 zeroW).2.2 i q (mem_ball_zero_iff.mp hq)).2.2 s))
    exact (hs 0).prod (hs 1)
  have kerAt (q : K5Dir) (hq : q ∈ Q) :
      DifferentiableAt ℂ (fun x => angularGraphJet f (x,q)) 0 ∧
      fderiv ℂ (fun x => angularGraphJet f (x,q)) 0 (k q) = 0 ∧
      Function.Surjective (fderiv ℂ (fun v => U (0,v)) q) := by
    have step := known 0 q zeroW hq
    rw [x0] at step
    have Rpos : 0 < R := data.1
    have sub := submersion g F γ ρ R K T R T K5Chart P.physicalChart φ data Rpos le_rfl
      data.2.1 le_rfl tr 0 (by simpa only [norm_zero] using div_pos Rpos (by norm_num : (0 : ℝ) < 5))
      c.1 c.2 (U (0,q)) i step.1
    have surj : Function.Surjective (fderiv ℂ w (0,U (0,q))) := sub.1
    have diffw : DifferentiableAt ℂ w (0,U (0,q)) := by
      by_contra hd
      obtain ⟨v,hv⟩ := surj (fun _ => 1)
      rw [fderiv_zero_of_not_differentiableAt hd] at hv
      have bad := congrFun hv 0
      simp at bad
    have diffJ : DifferentiableAt ℂ J (w (0,U (0,q))) := by
      apply (analyticAt_pi_iff.mpr ?_).differentiableAt
      intro s
      exact analyticAt_storedResidue (f := fun _ ε (z : P9Pt) => Y ε (.moser i true s) z)
        (U := D.parent (.moser i true s)) (regularity (.moser i true s)) ((parents _).2.2.1 (step.2.1 s))
    have eq : angularGraphJet f =ᶠ[𝓝 ((0 : MPt),q)] fun p => J (w (X p.1,U p)) := by
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds zeroW),
        continuous_snd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hq)] with p hp hq'
      exact (known p.1 p.2 hp hq').2.2.symm
    exact graphJetSpatialKernel_of_physicalIncidence f X U w J q (k q) x0 dX
      (hU q hq).differentiableAt diffw diffJ eq sub.2
  have hf : AnalyticAt ℂ f (0,0) :=
    analyticAt_storedResidue (f := fun _ ε (p : MPt × K5Dir) => Y ε (.graph i) p)
      (U := D.parent (.graph i)) (regularity (.graph i))
      ((parents _).2.2.1 (((cores 0 zeroW).2.2 i 0 (mem_ball_zero_iff.mp zeroQ)).1))
  let u := fun q : K5Dir => U (0,q)
  have au : DifferentiableAt ℂ u 0 :=
    (hU 0 zeroQ).differentiableAt.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : MPt) (0 : K5Dir)).differentiableAt
  have F0 : F 0 = 1 := data.2.2.2.2.2.1.1
  have flatChart : c = (true,true) := present.2.2.2.1 i
  have diffk : DifferentiableAt ℂ k 0 := by
    rw [differentiableAt_pi]
    intro j
    change DifferentiableAt ℂ (fun q => ((F 0).mulVec (nullDir c (u q))) j) 0
    simp only [F0, Matrix.one_mulVec, nullDir, p1Spinor]
    split_ifs <;> first
      | exact differentiableAt_const _
      | exact au.fst.mul au.snd
      | exact (differentiableAt_const _).mul au.snd
      | exact au.fst.mul (differentiableAt_const _)
  have near : ∀ᶠ q in 𝓝 (0 : K5Dir),
      DifferentiableAt ℂ (fun x => angularGraphJet f (x,q)) 0 ∧
      fderiv ℂ (fun x => angularGraphJet f (x,q)) 0 (k q) = 0 := by
    filter_upwards [isOpen_ball.mem_nhds zeroQ] with q hq
    exact ⟨(kerAt q hq).1,(kerAt q hq).2.1⟩
  have annihilate := graphConormal_kills_directionDerivative f k hf diffk near
  let π : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj (0,0)
  have graphZero : (fun x => f (x,0)) =ᶠ[𝓝 (0 : MPt)] fun x => π x := by
    have hx : W ∈ 𝓝 (X 0) := by rw [x0]; exact isOpen_ball.mem_nhds zeroW
    filter_upwards [isOpen_ball.mem_nhds zeroW,dX.continuousAt.tendsto.eventually hx] with x hn hX
    obtain ⟨_,_,_,_,_,raw,_⟩ := (atPoint x hn).2.2.2.2 i 0 (mem_ball_zero_iff.mp zeroQ)
    have point := congrFun (atPoint (X x) hX).2.1 (0,0)
    have qzero : (![0,0] : K5Dir) = 0 := by
      funext s
      fin_cases s <;> simp
    have eval : (Y 0) (.graphBeforeEvaluation i) (X x,0) = π (E (X x)) := by
      simpa [π,E,i,generationEvaluation,qzero] using point.symm
    exact raw.trans (eval.trans (congrArg π (atPoint x hn).1))
  have eval : HasFDerivAt (fun x => f (x,0)) π 0 :=
    (π.hasFDerivAt (x := (0 : MPt))).congr_of_eventuallyEq graphZero
  rw [eval.fderiv] at annihilate
  have derivMul : HasFDerivAt (fun q => π (k q))
      ((u 0).1 • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ u 0)) +
        (u 0).2 • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ u 0))) 0 := by
    have h₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp (0 : K5Dir) au.hasFDerivAt
    have h₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp (0 : K5Dir) au.hasFDerivAt
    have both := h₁.fun_mul h₂
    have eq : (fun q => π (k q)) = fun q => (u q).1 * (u q).2 := by
      funext q
      simp [π,k,F0,flatChart,nullDir,p1Spinor,p1Hat,u]
    simpa only [eq,Function.comp_def,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd'] using both
  have productZero (v : K5Dir) :
      (u 0).1 * (fderiv ℂ u 0 v).2 + (u 0).2 * (fderiv ℂ u 0 v).1 = 0 := by
    have h := congrArg (fun L : K5Dir →L[ℂ] ℂ => L v)
      (derivMul.unique (π.hasFDerivAt.comp (0 : K5Dir) diffk.hasFDerivAt))
    change (u 0).1 • (fderiv ℂ u 0 v).2 + (u 0).2 • (fderiv ℂ u 0 v).1 =
      π (fderiv ℂ k 0 v) at h
    exact (by simpa only [smul_eq_mul] using h.trans (annihilate v) : _)
  have surj : Function.Surjective (fderiv ℂ u 0) := (kerAt 0 zeroQ).2.2
  obtain ⟨a,ha⟩ := surj (0,1)
  obtain ⟨b,hb⟩ := surj (1,0)
  have h₁ : (u 0).1 = 0 := by simpa [ha] using productZero a
  have h₂ : (u 0).2 = 0 := by simpa [hb] using productZero b
  exact Prod.ext h₁ h₂

/-- The card `T_6_3_marked_stored_north_angle_eq_zero`. -/
theorem S_6_3_marked_stored_north_angle_eq_zero_v1
    (h1 : T_5_2_graph_conormal_kills_direction_derivative)
    (h2 : T_5_2_graph_jet_spatial_kernel)
    (h3 : T_4_2_sky_submersion) :
    T_6_3_marked_stored_north_angle_eq_zero := by
  unfold T_6_3_marked_stored_north_angle_eq_zero
  intro P present D Y S Λ g F γ A ρ R K T data tr dom stored center regularity
  exact @markedStoredNorthAngle_eq_zero h1 h2 h3 P present D Y S Λ g F γ A ρ R K T data tr dom stored center regularity

end ProjectiveTwistorEinsteinGerms.Cards
