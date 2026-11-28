module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_inverse_jets_from_left_germs
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

private theorem sameJetGerm {ι : Type} (N : ℕ) {f g : ℂ → ι → ℂ} (e : f =ᶠ[𝓝 0] g) :
    jetTruncVec N f = jetTruncVec N g := by
  funext i
  have h : (fun s => f s i) =ᶠ[𝓝 0] fun s => g s i := e.mono fun _ he => congrFun he i
  unfold jetTruncVec jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff,h.iteratedDeriv_eq k]

/-- Compare the actual inverse branches at fixed target points. Only
forward-map jets and the two actual left-inverse equations are inputs. -/
private theorem inverseJetsFromLeftGerms (analyticLocalRightOfLeft : T_6_3_analytic_local_right_of_left) (comp : T_6_jet_multivariate_comp_vec)
    (ι : Type) [Fintype ι] (N : ℕ) (F C J I : ℂ × (ι → ℂ) → ι → ℂ) (a w : ι → ℂ)
    (fw : F (0,a) = w) (cw : C (0,a) = w)
    (af : AnalyticAt ℂ F (0,a)) (ac : AnalyticAt ℂ C (0,a))
    (aj : AnalyticAt ℂ J (0,w)) (ai : AnalyticAt ℂ I (0,w))
    (lf : ∀ᶠ z in 𝓝 ((0:ℂ),a), J (z.1,F z) = z.2)
    (lc : ∀ᶠ z in 𝓝 ((0:ℂ),a), I (z.1,C z) = z.2)
    (same : ∀ᶠ u in 𝓝 a, jetTruncVec N (fun s => F (s,u)) = jetTruncVec N (fun s => C (s,u))) :
    ∀ᶠ y in 𝓝 w, jetTruncVec N (fun s => J (s,y)) = jetTruncVec N (fun s => I (s,y)) := by
  let c := fun z : ℂ × (ι → ℂ) => (z.1,C z)
  let i := fun z : ℂ × (ι → ℂ) => (z.1,I z)
  have cp : c (0,a) = (0,w) := Prod.ext rfl cw
  have ip : I (0,w) = a := cw ▸ lc.self_of_nhds
  have back := analyticLocalRightOfLeft c i (0,a) (analyticAt_fst.prod ac)
    (show AnalyticAt ℂ i (c (0,a)) by rw [cp]; exact analyticAt_fst.prod ai)
    (lc.mono fun z hz => Prod.ext rfl hz)
  rw [cp] at back
  let lift := fun y : ι → ℂ => ((0:ℂ),y)
  have lt (v : ι → ℂ) : ContinuousAt lift v := continuousAt_const.prodMk continuousAt_id
  let t := fun y : ι → ℂ => I (0,y)
  have tt : Tendsto t (𝓝 w) (𝓝 a) := by
    have h := (ai.continuousAt.comp (lt w)).tendsto
    change Tendsto t (𝓝 w) (𝓝 (I (0,w))) at h
    rw [ip] at h
    exact h
  have tj : Tendsto (fun y : ι → ℂ => ((0:ℂ),F (0,t y))) (𝓝 w) (𝓝 ((0:ℂ),w)) := by
    have v := af.continuousAt.tendsto.comp ((lt a).tendsto.comp tt)
    change Tendsto (fun y : ι → ℂ => F (0,t y)) (𝓝 w) (𝓝 (F (0,a))) at v
    have cv : Tendsto (fun y : ι → ℂ => F (0,t y)) (𝓝 w) (𝓝 w) := fw ▸ v
    exact tendsto_const_nhds.prodMk_nhds cv
  filter_upwards [(lt w).tendsto.eventually ai.eventually_analyticAt,
    ((lt a).tendsto.comp tt).eventually af.eventually_analyticAt,
    ((lt a).tendsto.comp tt).eventually ac.eventually_analyticAt,
    tt.eventually same.eventually_nhds,tj.eventually aj.eventually_analyticAt,
    ((lt a).tendsto.comp tt).eventually lf.eventually_nhds,
    (lt w).tendsto.eventually back.eventually_nhds] with y hi hf hc eq hj left right
  let u := fun s : ℂ => I (s,y)
  have ins : ContinuousAt (fun s : ℂ => (s,y)) 0 := continuousAt_id.prodMk continuousAt_const
  have ua : AnalyticAt ℂ u 0 := hi.comp (f := fun s : ℂ => (s,y)) (analyticAt_id.prod analyticAt_const)
  let f := fun s : ℂ => F (s,u s)
  let g := fun s : ℂ => C (s,u s)
  have fa : AnalyticAt ℂ f 0 := hf.comp (f := fun s : ℂ => (s,u s)) (analyticAt_id.prod ua)
  have ga : AnalyticAt ℂ g 0 := hc.comp (f := fun s : ℂ => (s,u s)) (analyticAt_id.prod ua)
  have hg : g =ᶠ[𝓝 0] fun _ => y := (ins.tendsto.eventually right).mono fun s h => congrArg Prod.snd h
  have h1 := comp ι ι N F C u u ua ua hf hc eq rfl
  have h2 := comp ι ι N J J f g fa ga hj hj (Eventually.of_forall fun _ => rfl) h1
  have h3 : (fun s => J (s,f s)) =ᶠ[𝓝 0] u := (continuousAt_id.prodMk ua.continuousAt).tendsto.eventually left
  have h4 : (fun s => J (s,g s)) =ᶠ[𝓝 0] fun s => J (s,y) := hg.mono fun s h => congrArg (fun v => J (s,v)) h
  exact (sameJetGerm N h4).symm.trans (h2.symm.trans (sameJetGerm N h3))

/-- The card `T_6_3_inverse_jets_from_left_germs`. -/
theorem S_6_3_inverse_jets_from_left_germs_v1
    (h1 : T_6_3_analytic_local_right_of_left)
    (h2 : T_6_jet_multivariate_comp_vec) :
    T_6_3_inverse_jets_from_left_germs := by
  unfold T_6_3_inverse_jets_from_left_germs
  intro ι x_3 N F C J I a w fw cw af ac aj ai lf lc same
  exact @inverseJetsFromLeftGerms h1 h2 ι x_3 N F C J I a w fw cw af ac aj ai lf lc same

end ProjectiveTwistorEinsteinGerms.Cards
