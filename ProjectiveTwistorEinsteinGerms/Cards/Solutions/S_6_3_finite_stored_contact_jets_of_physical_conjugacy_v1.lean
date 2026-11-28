module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_stored_contact_jets_of_physical_conjugacy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields PlaneWaves Amplitude Filter

open scoped Topology

private theorem actualContactRead {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {R S : RayTuple K5Chart} {i j : K5Chart} {z : P9Pt}
    (chart : IsLaunchChartNormalization P D Y R S) (geom : IsStoredRayGeometry D Y S)
    (inside : z ∈ S.2.1 i j) :
    (∀ q, z ∈ D.core (.contact i j q)) ∧
    storedPoint Y i j z = storedMoser Y j true (R.2.2.1 i j (storedMoser Y i false z)) := by
  rcases R with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  have norm := chart.2.1 i j z inside
  obtain ⟨_,core,_,_,_,_,_,_,_,reads⟩ := geom
  exact ⟨fun q => (core i j q inside).1,(reads i j z inside).1.symm.trans norm.2.2.1⟩

private theorem spatialJetCompose (comp : T_6_jet_multivariate_comp_vec) (N : ℕ)
    (F G U V : ℂ × P9Pt → P9Pt) (z : P9Pt)
    (au : AnalyticAt ℂ U (0,z)) (av : AnalyticAt ℂ V (0,z))
    (af : AnalyticAt ℂ F (0,U (0,z))) (ag : AnalyticAt ℂ G (0,U (0,z)))
    (inner : ∀ᶠ x in 𝓝 z, jetTruncVec N (fun e => U (e,x)) = jetTruncVec N (fun e => V (e,x)))
    (outer : ∀ᶠ y in 𝓝 (U (0,z)), jetTruncVec N (fun e => F (e,y)) = jetTruncVec N (fun e => G (e,y))) :
    ∀ᶠ x in 𝓝 z, jetTruncVec N (fun e => F (e,U (e,x))) = jetTruncVec N (fun e => G (e,V (e,x))) := by
  have ins : ContinuousAt (fun x : P9Pt => ((0 : ℂ),x)) z := continuousAt_const.prodMk continuousAt_id
  have t := au.continuousAt.tendsto.comp ins.tendsto
  have t' : Tendsto (fun x : P9Pt => ((0 : ℂ),U (0,x))) (𝓝 z) (𝓝 (0,U (0,z))) :=
    tendsto_const_nhds.prodMk_nhds t
  filter_upwards [ins.tendsto.eventually au.eventually_analyticAt,
    ins.tendsto.eventually av.eventually_analyticAt,t'.eventually af.eventually_analyticAt,
    t'.eventually ag.eventually_analyticAt,t.eventually outer.eventually_nhds,inner] with x u v f g o h
  exact comp (Fin 5) (Fin 5) N F G _ _
    (u.comp (f := fun e : ℂ => (e,x)) (analyticAt_id.prod analyticAt_const))
    (v.comp (f := fun e : ℂ => (e,x)) (analyticAt_id.prod analyticAt_const)) f g o h

private theorem jetOfContactGerm (N : ℕ) {f g : ℂ → P9Pt} (h : f =ᶠ[𝓝 0] g) :
    jetTruncVec N f = jetTruncVec N g := by
  funext j
  have e : (fun t => f t j) =ᶠ[𝓝 0] fun t => g t j := h.mono fun _ p => congrFun p j
  unfold jetTruncVec jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff,e.iteratedDeriv_eq k]

/-- Read the very transition stored by each normalizer at its moving physical
hit. Source, middle and destination maps each have a distinct base point.
The common-overlap hypotheses refer to the two actual normalized atlases. -/
private theorem finiteStoredContactJets_of_physicalConjugacy
    (comp : T_6_jet_multivariate_comp_vec) (res : T_6_jet_trunc_residue)
    (N : ℕ) (P : GenerationPresentation) (Df Dc : GenerationDomains)
    (Y Z : ℂ → StoredRayTuple ℂ) (R S H K : ℂ → RayTuple K5Chart)
    (X : StoredRayTuple (JetAlgebra N)) (i j : K5Chart) (z : P9Pt)
    (hf : ∀ᶠ e in 𝓝 (0:ℂ), IsLaunchChartNormalization P Df (Y e) (R e) (S e) ∧ IsStoredRayGeometry Df (Y e) (S e))
    (hc : ∀ᶠ e in 𝓝 (0:ℂ), IsLaunchChartNormalization P Dc (Z e) (H e) (K e) ∧ IsStoredRayGeometry Dc (Z e) (K e))
    (ofin : contactOverlapGerm S i j z) (oc : contactOverlapGerm K i j z)
    (read : ∀ q x, x ∈ Df.core (.contact i j q) → X (.contact i j q) x = jetTrunc N (fun e => Y e (.contact i j q) x)) :
    let U := contactFrameMap Y i false
    let V := contactFrameMap Z i false
    let F := physicalContactMap R i j
    let G := physicalContactMap H i j
    let I := contactFrameMap Y j true
    let J := contactFrameMap Z j true
    let w := U (0,z)
    let y := F (0,w)
    AnalyticAt ℂ U (0,z) → AnalyticAt ℂ V (0,z) →
    AnalyticAt ℂ F (0,w) → AnalyticAt ℂ G (0,w) →
    AnalyticAt ℂ I (0,y) → AnalyticAt ℂ J (0,y) →
    (∀ᶠ x in 𝓝 z, jetTruncVec N (fun e => U (e,x)) = jetTruncVec N (fun e => V (e,x))) →
    (∀ᶠ x in 𝓝 w, jetTruncVec N (fun e => F (e,x)) = jetTruncVec N (fun e => G (e,x))) →
    (∀ᶠ x in 𝓝 y, jetTruncVec N (fun e => I (e,x)) = jetTruncVec N (fun e => J (e,x))) →
    ∀ q, X (.contact i j q) =ᶠ[𝓝 z] fun x => jetTrunc N (fun e => Z e (.contact i j q) x) := by
  intro U V F G I J w y au av af ag ai aj inner middle inv q
  have eq0 : U (0,z) = V (0,z) := by
    funext c
    exact (res N _).symm.trans ((congrArg (Amplitude.residue N) (congrFun inner.self_of_nhds c)).trans (res N _))
  let A := fun u : ℂ × P9Pt => F (u.1,U u)
  let B := fun u : ℂ × P9Pt => G (u.1,V u)
  have aA : AnalyticAt ℂ A (0,z) := af.comp (f := fun u => (u.1,U u)) (analyticAt_fst.prod au)
  have gv : AnalyticAt ℂ G (0,V (0,z)) := eq0 ▸ ag
  have aB : AnalyticAt ℂ B (0,z) := gv.comp (f := fun u => (u.1,V u)) (analyticAt_fst.prod av)
  have mid := spatialJetCompose comp N F G U V z au av af ag inner middle
  have all := spatialJetCompose comp N I J A B z aA aB ai aj mid inv
  have reads : ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
      (∀ c, u.2 ∈ Df.core (.contact i j c)) ∧
      storedPoint (Y u.1) i j u.2 = I (u.1,A u) ∧ storedPoint (Z u.1) i j u.2 = J (u.1,B u) := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hf,
      continuous_fst.continuousAt.tendsto.eventually hc,ofin,oc] with u h k v t
    obtain ⟨core,eqn⟩ := actualContactRead h.1 h.2 v
    exact ⟨core,eqn,(actualContactRead k.1 k.2 t).2⟩
  have ins : ContinuousAt (fun x : P9Pt => ((0:ℂ),x)) z := continuousAt_const.prodMk continuousAt_id
  filter_upwards [all,ins.tendsto.eventually reads.eventually_nhds] with x jets around
  have vert : ContinuousAt (fun e : ℂ => (e,x)) 0 := continuousAt_id.prodMk continuousAt_const
  have e := vert.tendsto.eventually around
  have f := jetOfContactGerm N (e.mono fun _ h => h.2.1)
  have c := jetOfContactGerm N (e.mono fun _ h => h.2.2)
  exact (read q x (around.self_of_nhds.1 q)).trans (congrFun (f.trans (jets.trans c.symm)) q)

/-- The card `T_6_3_finite_stored_contact_jets_of_physical_conjugacy`. -/
theorem S_6_3_finite_stored_contact_jets_of_physical_conjugacy_v1
    (h1 : T_6_jet_multivariate_comp_vec)
    (h2 : T_6_jet_trunc_residue) :
    T_6_3_finite_stored_contact_jets_of_physical_conjugacy := by
  unfold T_6_3_finite_stored_contact_jets_of_physical_conjugacy
  intro N P Df Dc Y Z R S H K X i j z hf hc ofin oc read
  exact @finiteStoredContactJets_of_physicalConjugacy h1 h2 N P Df Dc Y Z R S H K X i j z hf hc ofin oc read

end ProjectiveTwistorEinsteinGerms.Cards
