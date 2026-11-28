module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_evaluated_graph_joint_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

private theorem vectorJetOfSameGerm {ι : Type} (N : ℕ) {f g : ℂ → ι → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTruncVec N f = jetTruncVec N g := by
  funext j
  have he : (fun s => f s j) =ᶠ[𝓝 0] fun s => g s j := h.mono (fun _ eq => congrFun eq j)
  unfold jetTruncVec jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff,he.iteratedDeriv_eq k]

/-- Composition at a moving physical launch preserves the position/angle
germ at every retained direction, including the edge of the bidisc. -/
private theorem evaluatedGraphJointGerm (comp : T_6_jet_multivariate_comp_vec)
    (N : ℕ) (Yf Yc : ℂ → StoredRayTuple ℂ) (i : K5Chart) (q : K5Dir)
    (lu : AnalyticAt ℂ (storedEvalFamily Yf true) (0,0))
    (lv : AnalyticAt ℂ (storedEvalFamily Yc true) (0,0))
    (mark : storedEval (Yf 0) true 0 = 0)
    (inv : ∀ᶠ x in 𝓝 (0:MPt), jetTruncVec N (fun s => storedEval (Yf s) true x) =
      jetTruncVec N (fun s => storedEval (Yc s) true x))
    (af : AnalyticAt ℂ (fun z : ℂ × (MPt × K5Dir) => Yf z.1 (.graphBeforeEvaluation i) z.2) (0,0,q))
    (ac : AnalyticAt ℂ (fun z : ℂ × (MPt × K5Dir) => Yc z.1 (.graphBeforeEvaluation i) z.2) (0,0,q))
    (raw : ∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), jetTrunc N (fun s => Yf s (.graphBeforeEvaluation i) z) =
      jetTrunc N (fun s => Yc s (.graphBeforeEvaluation i) z))
    (cf : ∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), ∀ᶠ s in 𝓝 (0:ℂ),
      Yf s (.graph i) z = Yf s (.graphBeforeEvaluation i) (storedEval (Yf s) true z.1,z.2))
    (cc : ∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), ∀ᶠ s in 𝓝 (0:ℂ),
      Yc s (.graph i) z = Yc s (.graphBeforeEvaluation i) (storedEval (Yc s) true z.1,z.2)) :
    ∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), jetTrunc N (fun s => Yf s (.graph i) z) =
      jetTrunc N (fun s => Yc s (.graph i) z) := by
  let b : MPt × K5Dir := (0,q)
  let l := fun z : MPt × K5Dir => ((0:ℂ),z.1)
  let t := fun z : MPt × K5Dir => (storedEval (Yf 0) true z.1,z.2)
  have lt' : Tendsto l (𝓝 b) (𝓝 ((0:ℂ),(0:MPt))) :=
    (continuousAt_const.prodMk continuous_fst.continuousAt : ContinuousAt l b).tendsto
  have tt : Tendsto t (𝓝 b) (𝓝 b) := by
    have h := (lu.continuousAt.tendsto.comp lt').prodMk_nhds
      (continuous_snd.continuousAt (x := b)).tendsto
    simpa only [t,b,storedEvalFamily,mark,Function.comp_def] using h
  have lift : Tendsto (fun z : MPt × K5Dir => ((0:ℂ),t z)) (𝓝 b) (𝓝 ((0:ℂ),b)) :=
    tendsto_const_nhds.prodMk_nhds tt
  filter_upwards [cf,cc,tt.eventually raw.eventually_nhds,lift.eventually af.eventually_analyticAt,
    lift.eventually ac.eventually_analyticAt,lt'.eventually lu.eventually_analyticAt,lt'.eventually lv.eventually_analyticAt,
    (continuous_fst.continuousAt (x := b)).tendsto.eventually inv] with z f c h hf hc au av ij
  let u := fun s => storedEval (Yf s) true z.1
  let v := fun s => storedEval (Yc s) true z.1
  let F := fun w : ℂ × MPt => fun _ : Unit => Yf w.1 (.graphBeforeEvaluation i) (w.2,z.2)
  let C := fun w : ℂ × MPt => fun _ : Unit => Yc w.1 (.graphBeforeEvaluation i) (w.2,z.2)
  let append := fun w : ℂ × MPt => (w.1,w.2,z.2)
  have da : AnalyticAt ℂ append (0,u 0) := analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have dh : Tendsto (fun x : MPt => (x,z.2)) (𝓝 (u 0)) (𝓝 (t z)) :=
    continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have eq := comp Index Unit N F C u v
    (au.comp (f := fun s : ℂ => (s,z.1)) (analyticAt_id.prod analyticAt_const))
    (av.comp (f := fun s : ℂ => (s,z.1)) (analyticAt_id.prod analyticAt_const))
    (analyticAt_pi_iff.mpr fun _ => hf.comp (g := fun t : ℂ × (MPt × K5Dir) => Yf t.1 (.graphBeforeEvaluation i) t.2) (f := append) (x := ((0:ℂ),u 0)) da)
    (analyticAt_pi_iff.mpr fun _ => hc.comp (g := fun t : ℂ × (MPt × K5Dir) => Yc t.1 (.graphBeforeEvaluation i) t.2) (f := append) (x := ((0:ℂ),u 0)) da)
    ((dh.eventually h).mono fun x hx => funext fun _ => hx) ij
  have sf := vectorJetOfSameGerm (ι := Unit) N (f.mono fun _ he => funext fun _ : Unit => he)
  have sc := vectorJetOfSameGerm (ι := Unit) N (c.mono fun _ he => funext fun _ : Unit => he)
  exact (congrFun sf ()).trans ((congrFun eq ()).trans (congrFun sc ()).symm)

/-- The card `T_6_3_evaluated_graph_joint_germ`. -/
theorem S_6_3_evaluated_graph_joint_germ_v1
    (h1 : T_6_jet_multivariate_comp_vec) :
    T_6_3_evaluated_graph_joint_germ := by
  unfold T_6_3_evaluated_graph_joint_germ
  intro N Yf Yc i q lu lv mark inv af ac raw cf cc
  exact @evaluatedGraphJointGerm h1 N Yf Yc i q lu lv mark inv af ac raw cf cc

end ProjectiveTwistorEinsteinGerms.Cards
