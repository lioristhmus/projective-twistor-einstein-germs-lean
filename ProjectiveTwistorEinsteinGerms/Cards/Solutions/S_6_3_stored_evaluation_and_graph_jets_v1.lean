module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_evaluation_and_graph_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_four_point_angle_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

private theorem sameVectorJetOfGerm {ι : Type} (N : ℕ) {f h : ℂ → ι → ℂ}
    (eq : f =ᶠ[𝓝 0] h) : jetTruncVec N f = jetTruncVec N h := by
  funext i
  have e : (fun s => f s i) =ᶠ[𝓝 0] fun s => h s i := eq.mono fun _ he => congrFun he i
  unfold jetTruncVec jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff,e.iteratedDeriv_eq k]

/-- At a nonsingular residue point, equality of the jets of two moving
images under the analytic Cartan map implies equality of their source
jets.  The finite calculation may give the image equation only in A_N. -/
private theorem jetsDeterminedByRegularMap (comp : T_6_jet_multivariate_comp_vec)
    (ι : Type) [Fintype ι] (N : ℕ) (A : ℂ × (ι → ℂ) → ι → ℂ)
    (uf uc : ℂ → ι → ℂ) (res : uc 0 = uf 0)
    (aa : AnalyticAt ℂ A (0,uf 0)) (af : AnalyticAt ℂ uf 0) (ac : AnalyticAt ℂ uc 0)
    (reg : Function.Injective (fderiv ℂ (fun u => A (0,u)) (uf 0)))
    (yj : jetTruncVec N (fun s => A (s,uf s)) = jetTruncVec N (fun s => A (s,uc s))) :
    jetTruncVec N uf = jetTruncVec N uc := by
  let p : ℂ × (ι → ℂ) := (0,uf 0)
  let B := fun z : ℂ × (ι → ℂ) => (z.1,A z)
  let L := (ContinuousLinearMap.fst ℂ ℂ (ι → ℂ)).prod (fderiv ℂ A p)
  have dB : HasFDerivAt B L p := hasFDerivAt_fst.prodMk aa.differentiableAt.hasFDerivAt
  have du := aa.differentiableAt.hasFDerivAt.comp (uf 0) (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0:ℂ) (uf 0))
  have inj : Function.Injective L := by
    intro a b e
    have d : L (a-b) = 0 := by rw [map_sub,e,sub_self]
    have l : (a-b).1 = 0 := congrArg Prod.fst d
    have r : fderiv ℂ A p (a-b) = 0 := congrArg Prod.snd d
    have v : (0,(a-b).2) = a-b := Prod.ext l.symm rfl
    have eq := congrArg (fun m : (ι → ℂ) →L[ℂ] (ι → ℂ) => m (a-b).2) du.fderiv
    change fderiv ℂ (fun u => A (0,u)) (uf 0) (a-b).2 = fderiv ℂ A p (0,(a-b).2) at eq
    rw [v,r] at eq
    exact sub_eq_zero.mp (Prod.ext l (reg (eq.trans (map_zero _).symm)))
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp inj
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have di : HasFDerivAt B (iso : _ →L[ℂ] _) p := dB
  have ba : AnalyticAt ℂ B p := analyticAt_fst.prod aa
  have strict : HasStrictFDerivAt B (iso : _ →L[ℂ] _) p := di.fderiv ▸ ba.hasStrictFDerivAt
  let e := strict.toOpenPartialHomeomorph B
  have mem : p ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  let I := fun y : ℂ × (ι → ℂ) => (e.symm y).2
  have ia : AnalyticAt ℂ I (B p) := analyticAt_snd.comp (e.analyticAt_symm' mem ba di.fderiv)
  let yf := fun s : ℂ => A (s,uf s)
  let yc := fun s : ℂ => A (s,uc s)
  have yfA : AnalyticAt ℂ yf 0 := aa.comp (f := fun s : ℂ => (s,uf s)) (analyticAt_id.prod af)
  have ycA : AnalyticAt ℂ yc 0 := (show AnalyticAt ℂ A (0,uc 0) by simpa only [res] using aa).comp
    (f := fun s : ℂ => (s,uc s)) (analyticAt_id.prod ac)
  have back := comp ι ι N I I yf yc yfA ycA ia ia (Eventually.of_forall fun _ => rfl) yj
  have undo (u : ℂ → (ι → ℂ)) (ua : AnalyticAt ℂ u 0) (eq : u 0 = uf 0) :
      (fun s => I (s,A (s,u s))) =ᶠ[𝓝 0] u := by
    have ma : (0,u 0) ∈ e.source := by simpa [eq,p] using mem
    filter_upwards [(continuousAt_id.prodMk ua.continuousAt).preimage_mem_nhds (e.open_source.mem_nhds ma)] with s hs
    exact congrArg Prod.snd (e.left_inv hs)
  exact (sameVectorJetOfGerm N (undo uf af rfl)).symm.trans
    (back.trans (sameVectorJetOfGerm N (undo uc ac res)))

private def combineFourValues (v : Fin 4 → ℂ) : MPt := fun j =>
  if j.1 = 0 then (if j.2 = 0 then v 0 else v 2 - v 0)
  else if j.2 = 0 then v 1 - v 0 else v 3 - v 1 - v 2 + v 0

/-- Four scalar jets at a fixed physical launch determine all four
coordinates of the forward E4 jet. -/
private theorem generationEvaluationJetOfFour (comp : T_6_jet_multivariate_comp_vec)
    (N : ℕ) (f c : ℂ → K5Dir → ℂ)
    (af : ∀ j, AnalyticAt ℂ (fun s => f s (fourPointDirection j)) 0)
    (ac : ∀ j, AnalyticAt ℂ (fun s => c s (fourPointDirection j)) 0)
    (matchFour : ∀ j, jetTrunc N (fun s => f s (fourPointDirection j)) =
      jetTrunc N (fun s => c s (fourPointDirection j))) :
    jetTruncVec N (fun s => generationEvaluation (f s)) =
      jetTruncVec N (fun s => generationEvaluation (c s)) := by
  let F := fun s j => f s (fourPointDirection j)
  let C := fun s j => c s (fourPointDirection j)
  let read := fun z : ℂ × (Fin 4 → ℂ) => combineFourValues z.2
  have a : AnalyticAt ℂ read (0,F 0) := by
    apply analyticAt_pi_iff.mpr
    intro j
    have h (i : Fin 4) : AnalyticAt ℂ (fun z : ℂ × (Fin 4 → ℂ) => z.2 i) (0,F 0) :=
      (analyticAt_pi_iff.mp analyticAt_snd) i
    by_cases l : j.1 = 0 <;> by_cases r : j.2 = 0
    · simpa [read,combineFourValues,l,r] using h 0
    · simpa [read,combineFourValues,l,r] using (h 2).fun_sub (h 0)
    · simpa [read,combineFourValues,l,r] using (h 1).fun_sub (h 0)
    · simpa [read,combineFourValues,l,r] using (((h 3).fun_sub (h 1)).fun_sub (h 2)).fun_add (h 0)
  exact comp (Fin 4) Index N read read F C (analyticAt_pi_iff.mpr af) (analyticAt_pi_iff.mpr ac)
    a a (Eventually.of_forall fun _ => rfl) (funext matchFour)

/-- For marked coordinate maps, matching the forward jets on a spatial
germ fixes the inverse jets on a spatial germ.  Only the single marked
residue point is matched in advance.  The left inverse from the residue
inverse function theorem proves agreement of nearby residue branches. -/
private theorem markedEvaluationInverseJets (comp : T_6_jet_multivariate_comp_vec)
    (residue : T_6_jet_trunc_residue) (N : ℕ)
    (A C U V : ℂ × MPt → MPt)
    (ha : AnalyticAt ℂ A (0,0)) (hc : AnalyticAt ℂ C (0,0))
    (hu : AnalyticAt ℂ U (0,0)) (hv : AnalyticAt ℂ V (0,0))
    (u0 : U (0,0) = 0) (v0 : V (0,0) = 0)
    (d : HasFDerivAt (fun x : MPt => C (0,x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (forward : ∀ᶠ x in 𝓝 0, jetTruncVec N (fun s => A (s,x)) = jetTruncVec N (fun s => C (s,x)))
    (target : ∀ᶠ y in 𝓝 0, jetTruncVec N (fun s => A (s,U (s,y))) = jetTruncVec N (fun s => C (s,V (s,y)))) :
    ∀ᶠ y in 𝓝 0, jetTruncVec N (fun s => U (s,y)) = jetTruncVec N (fun s => V (s,y)) := by
  let c := fun x : MPt => C (0,x)
  let u := fun y : MPt => U (0,y)
  let v := fun y : MPt => V (0,y)
  have ins (x : MPt) : AnalyticAt ℂ (fun z : MPt => ((0:ℂ),z)) x := analyticAt_const.prod analyticAt_id
  have ca : AnalyticAt ℂ c 0 := hc.comp (f := fun z : MPt => ((0:ℂ),z)) (ins 0)
  have uc : ContinuousAt u 0 := (hu.comp (f := fun z : MPt => ((0:ℂ),z)) (ins 0)).continuousAt
  have vc : ContinuousAt v 0 := (hv.comp (f := fun z : MPt => ((0:ℂ),z)) (ins 0)).continuousAt
  have ut : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [u,u0] using uc.tendsto
  have vt : Tendsto v (𝓝 0) (𝓝 0) := by simpa only [v,v0] using vc.tendsto
  let iso := ContinuousLinearEquiv.refl ℂ MPt
  have di : HasFDerivAt c (iso : MPt →L[ℂ] MPt) 0 := d
  have strict : HasStrictFDerivAt c (iso : MPt →L[ℂ] MPt) 0 := di.fderiv ▸ ca.hasStrictFDerivAt
  let e := strict.toOpenPartialHomeomorph c
  have mark : (0 : MPt) ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have inv : AnalyticAt ℂ e.symm (c 0) := e.analyticAt_symm' mark ca di.fderiv
  have regular : ∀ᶠ x in 𝓝 (0 : MPt), Function.Injective (fderiv ℂ c x) := by
    filter_upwards [e.open_source.mem_nhds mark, ca.eventually_analyticAt,
      ca.continuousAt.tendsto.eventually inv.eventually_analyticAt] with x hx ax bx
    have left : (e.symm ∘ c) =ᶠ[𝓝 x] id := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact e.left_inv hz
    have de := left.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp x bx.differentiableAt ax.differentiableAt,fderiv_id] at de
    intro b b' eq
    have lk (w : MPt) : fderiv ℂ e.symm (c x) (fderiv ℂ c x w) = w := congrArg (fun L : MPt →L[ℂ] MPt => L w) de
    exact (lk b).symm.trans ((congrArg (fderiv ℂ e.symm (c x)) eq).trans (lk b'))
  have baseEq {f g : ℂ → MPt} (hj : jetTruncVec N f = jetTruncVec N g) : f 0 = g 0 := by
    funext j
    exact (residue N (fun s => f s j)).symm.trans
      ((congrArg (Amplitude.residue N) (congrFun hj j)).trans (residue N (fun s => g s j)))
  have near := (ins 0).continuousAt.tendsto
  filter_upwards [ut.eventually forward.eventually_nhds,ut.eventually regular,target,
    ut.eventually (e.open_source.mem_nhds mark),vt.eventually (e.open_source.mem_nhds mark),
    ut.eventually (near.eventually ha.eventually_analyticAt),ut.eventually (near.eventually hc.eventually_analyticAt),
    near.eventually hu.eventually_analyticAt,near.eventually hv.eventually_analyticAt] with y fy reg eq uy vy a b uA vA
  have src : v y = u y := e.injOn vy uy ((baseEq eq).symm.trans (baseEq fy.self_of_nhds))
  let f := fun s : ℂ => U (s,y)
  let g := fun s : ℂ => V (s,y)
  have af : AnalyticAt ℂ f 0 := uA.comp (f := fun s : ℂ => (s,y)) (analyticAt_id.prod analyticAt_const)
  have ag : AnalyticAt ℂ g 0 := vA.comp (f := fun s : ℂ => (s,y)) (analyticAt_id.prod analyticAt_const)
  have h := comp Index Index N A C f f af af a b fy rfl
  exact jetsDeterminedByRegularMap comp Index N C f g src b af ag reg (h.symm.trans eq)

private theorem vectorJetOfSameGerm {ι : Type} (N : ℕ) {f g : ℂ → ι → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTruncVec N f = jetTruncVec N g := by
  funext j
  have he : (fun s => f s j) =ᶠ[𝓝 0] fun s => g s j := h.mono (fun _ eq => congrFun eq j)
  unfold jetTruncVec jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff,he.iteratedDeriv_eq k]

/-- Read the actual E4 and its inverse before composing the stored scalar
graphs. The input comparison uses only fixed physical launch points prior
to evaluation. It does not assume any jet equality of evaluation inverses
or agreement of inverse branches away from the mark. -/
private theorem storedEvaluationAndGraphJets (fourPointAngleBound : T_6_3_four_point_angle_bound) (comp : T_6_jet_multivariate_comp_vec)
    (residue : T_6_jet_trunc_residue) (N : ℕ) (Yf Yc : ℂ → StoredRayTuple ℂ)
    (lf : StoredFourEvaluationLaws Yf) (lc : StoredFourEvaluationLaws Yc)
    (four : ∀ j, ∀ᶠ x in 𝓝 (0:MPt), jetTrunc N (fun s => preEvalGraph Yf (false,false) (fourPointDirection j) (s,x)) =
      jetTrunc N (fun s => preEvalGraph Yc (false,false) (fourPointDirection j) (s,x)))
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1)
    (raw : ∀ᶠ x in 𝓝 (0:MPt), jetTrunc N (fun s => preEvalGraph Yf i q (s,x)) =
      jetTrunc N (fun s => preEvalGraph Yc i q (s,x))) :
    (∀ᶠ x in 𝓝 (0:MPt), jetTruncVec N (fun s => storedEval (Yf s) false x) =
      jetTruncVec N (fun s => storedEval (Yc s) false x)) ∧
    (∀ᶠ x in 𝓝 (0:MPt), jetTruncVec N (fun s => storedEval (Yf s) true x) =
      jetTruncVec N (fun s => storedEval (Yc s) true x)) ∧
    ∀ᶠ x in 𝓝 (0:MPt), jetTrunc N (fun s => Yf s (.graph i) (x,q)) =
      jetTrunc N (fun s => Yc s (.graph i) (x,q)) := by
  let a := storedEvalFamily Yf false
  let c := storedEvalFamily Yc false
  let u := storedEvalFamily Yf true
  let v := storedEvalFamily Yc true
  let g := fun j => preEvalGraph Yf (false,false) (fourPointDirection j)
  let h := fun j => preEvalGraph Yc (false,false) (fourPointDirection j)
  have ins : ContinuousAt (fun x : MPt => ((0:ℂ),x)) 0 := continuousAt_const.prodMk continuousAt_id
  have slice {f : ℂ × MPt → ℂ} (a : AnalyticAt ℂ f (0,0)) :
      ∀ᶠ x in 𝓝 (0:MPt), AnalyticAt ℂ (fun s : ℂ => f (s,x)) 0 := by
    filter_upwards [ins.tendsto.eventually a.eventually_analyticAt] with x hx
    exact hx.comp (f := fun s : ℂ => (s,x)) (analyticAt_id.prod analyticAt_const)
  have near (j : Fin 4) : ∀ᶠ x in 𝓝 (0:MPt),
      AnalyticAt ℂ (fun s : ℂ => g j (s,x)) 0 ∧ AnalyticAt ℂ (fun s : ℂ => h j (s,x)) 0 ∧
      jetTrunc N (fun s => g j (s,x)) = jetTrunc N (fun s => h j (s,x)) :=
    (slice (lf.graphAnalytic _ _ (fourPointAngleBound j))).and
      ((slice (lc.graphAnalytic _ _ (fourPointAngleBound j))).and (four j))
  have ef : ∀ᶠ x in 𝓝 (0:MPt), jetTruncVec N (fun s => a (s,x)) = jetTruncVec N (fun s => c (s,x)) := by
    filter_upwards [eventually_all.mpr near, lf.reads, lc.reads] with x hx hf hc
    exact (vectorJetOfSameGerm N hf).trans ((generationEvaluationJetOfFour comp N
      (fun s q => preEvalGraph Yf (false,false) q (s,x)) (fun s q => preEvalGraph Yc (false,false) q (s,x))
      (fun j => (hx j).1) (fun j => (hx j).2.1) (fun j => (hx j).2.2)).trans (vectorJetOfSameGerm N hc).symm)
  have target : ∀ᶠ x in 𝓝 (0:MPt),
      jetTruncVec N (fun s => a (s,u (s,x))) = jetTruncVec N (fun s => c (s,v (s,x))) := by
    filter_upwards [lf.returns,lc.returns] with x h1 h2
    apply vectorJetOfSameGerm N
    filter_upwards [h1,h2] with s sf sc
    exact sf.trans sc.symm
  have ej := markedEvaluationInverseJets comp residue N a c u v (lf.evalAnalytic false)
    (lc.evalAnalytic false) (lf.evalAnalytic true) (lc.evalAnalytic true) lf.inverseOrigin lc.inverseOrigin
    lc.forwardDerivative ef target
  refine ⟨ef,ej,?_⟩
  let F := fun z : ℂ × MPt => fun _ : Unit => preEvalGraph Yf i q z
  let C := fun z : ℂ × MPt => fun _ : Unit => preEvalGraph Yc i q z
  have da : AnalyticAt ℂ F (0,0) := analyticAt_pi_iff.mpr fun _ => lf.graphAnalytic i q hq
  have dc : AnalyticAt ℂ C (0,0) := analyticAt_pi_iff.mpr fun _ => lc.graphAnalytic i q hq
  have uC : Tendsto (fun x : MPt => u (0,x)) (𝓝 0) (𝓝 0) := by
    have h := (lf.evalAnalytic true).continuousAt.comp (f := fun x : MPt => ((0:ℂ),x)) ins
    simpa only [u,Function.comp_def,storedEvalFamily,lf.inverseOrigin] using h.tendsto
  have uL : Tendsto (fun x : MPt => ((0:ℂ),u (0,x))) (𝓝 0) (𝓝 ((0:ℂ),(0:MPt))) :=
    tendsto_const_nhds.prodMk_nhds uC
  filter_upwards [ej,uC.eventually raw.eventually_nhds,uL.eventually da.eventually_analyticAt,
    uL.eventually dc.eventually_analyticAt,ins.tendsto.eventually (lf.evalAnalytic true).eventually_analyticAt,
    ins.tendsto.eventually (lc.evalAnalytic true).eventually_analyticAt,lf.composed i q hq,lc.composed i q hq] with x ex gx a1 a2 u1 u2 f1 f2
  have vec := comp Index Unit N F C (fun s => u (s,x)) (fun s => v (s,x))
    (u1.comp (f := fun s : ℂ => (s,x)) (analyticAt_id.prod analyticAt_const))
    (u2.comp (f := fun s : ℂ => (s,x)) (analyticAt_id.prod analyticAt_const))
    a1 a2 (gx.mono fun y hy => funext fun _ => hy) ex
  have e1 := vectorJetOfSameGerm (ι := Unit) N (f1.mono fun _ he => funext fun _ : Unit => he)
  have e2 := vectorJetOfSameGerm (ι := Unit) N (f2.mono fun _ he => funext fun _ : Unit => he)
  exact (congrFun e1 ()).trans ((congrFun vec ()).trans (congrFun e2 ()).symm)

/-- The card `T_6_3_stored_evaluation_and_graph_jets`. -/
theorem S_6_3_stored_evaluation_and_graph_jets_v1
    (h1 : T_6_3_four_point_angle_bound)
    (h2 : T_6_jet_multivariate_comp_vec)
    (h3 : T_6_jet_trunc_residue) :
    T_6_3_stored_evaluation_and_graph_jets := by
  unfold T_6_3_stored_evaluation_and_graph_jets
  intro N Yf Yc lf lc four i q hq raw
  exact @storedEvaluationAndGraphJets h1 h2 h3 N Yf Yc lf lc four i q hq raw

end ProjectiveTwistorEinsteinGerms.Cards
