module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_contact_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_inverse_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_cartan_stored_overlap_germ_of_actual_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_interchart_multiplier_jets_of_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_stored_contact_jets_of_physical_conjugacy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_inverse_jets_from_left_germs
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_transitions_of_selected_witnesses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_overlap_germ_of_marked_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_material_position
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_moser_group
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- The central storage at every small amplitude (a clause of the successor finite
normalization) puts every compact marked overlap point into the stored overlap. This is
the overlap seed that the old finite premise had to assume separately. -/
private theorem launchMarkedOverlapSeeds {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    {S : ℂ → RayTuple K5Chart} (dom : HasCommonSkyBuffer D)
    (center : ∀ᶠ ε in 𝓝 (0 : ℂ), IsActualCentralStorage D (Y ε) (S ε)) :
    HasMarkedOverlapSeeds S := by
  intro i j z hz
  have model : ModelSkyOverlap D i j z :=
    ⟨⟨hz.1.1, hz.1.2.1.trans_lt dom.2.1, hz.1.2.2.trans_lt dom.2.1⟩, hz.2.1,
      ⟨hz.2.2.1, hz.2.2.2.1.trans_lt dom.2.1, hz.2.2.2.2.trans_lt dom.2.1⟩⟩
  filter_upwards [center] with ε hc
  generalize S ε = T at hc ⊢
  rcases T with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact (hc.2.2.2.2.2.2 i j z model).1

/-- Group 2 for the successor normalizations, from group 1. -/
private theorem launchContactGroupSlices (actualMoserInverseData : T_6_3_actual_moser_inverse_data) (cartanStoredOverlapGerm_of_actualHit : T_6_3_cartan_stored_overlap_germ_of_actual_hit) (finiteCartanInterchartMultiplierJets_of_contact : T_4_2_hilbert_transition → T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_finite_cartan_interchart_multiplier_jets_of_contact) (finiteStoredContactJets_of_physicalConjugacy : T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_3_finite_stored_contact_jets_of_physical_conjugacy) (inverseJetsFromLeftGerms : T_6_jet_multivariate_comp_vec → T_6_3_inverse_jets_from_left_germs) (physicalTransitionsOfSelectedWitnesses : T_4_2_sky_branch → T_4_2_sky_glue → T_6_3_physical_transitions_of_selected_witnesses) (storedOverlapGerm_of_markedSeed : T_6_3_stored_overlap_germ_of_marked_seed)
    (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue) (hilbert : T_4_2_hilbert_transition)
    (comp : T_6_jet_multivariate_comp_vec) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (invJet : T_6_jet_trunc_inv)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic)
    (joint : LaunchJointFiniteMetricFromItsStorage)
    (material : MaterialPositionFromSelectedMetric) (moser : LaunchMoserGroupSlices) :
    LaunchContactGroupSlices := by
  intro k P a E F W B J present hF hW hB hJ N p hp
  have slices := moser P a E F W B J present hF hW hB hJ N p hp
  obtain ⟨dom,metric,L,A,S,Y,_,_,_,transport,center,reg,stored,metricRead,read⟩ :=
    hF.2.2 N p hp.1
  have seeds : HasMarkedOverlapSeeds S :=
    launchMarkedOverlapSeeds dom (stored.mono fun _ h => h.2.2.2.2.2.1)
  let R := generationPhysicalRay P (a.label p) L A
  let baseF : Set (GenerationParam 0) := Set.univ
  let liftF := fun (_ : GenerationParam 0) => Y
  have base := hF.1.2.2 hp.1
  have analyticL := joint P present Y S dom transport center reg
    (stored.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1⟩)
  have mat := material p base hW hJ transport (F.formalMetric N p) metric metricRead analyticL
  have fl := stored.mono fun e h => And.intro h.1 (And.intro h.2.1 h.2.2.2.1)
  have pos : 0 < B.Tc := zero_lt_one.trans hB.2.2.1
  have closed : ∀ᶠ e in 𝓝 (0:ℂ), e ∈ closedBall (0:ℂ) B.Tc := closedBall_mem_nhds _ pos
  have bnear := closed.mono fun e he => hB.2.2.2.2.2.2.2.2 p hp.2 e he
  have cl := bnear.mono fun e h => And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.2.1)
  have bc := bnear.self_of_nhds.2.2.2.2.2.2.1
  let Mf := moserAtAmplitude Y
  let Mc := moserAtAmplitude (B.Y p)
  have fdata (t : K5Chart) (x : P9Pt) (hx : CompactModelSky x) :=
    actualMoserInverseData baseF 0 (Set.mem_univ _) 0 le_rfl P (F.domain N p) liftF R S
      dom reg center fl.self_of_nhds.2.2 (fl.mono fun _ h => h.1) t x hx
  have cdata (t : K5Chart) (x : P9Pt) (hx : CompactModelSky x) :=
    actualMoserInverseData B.nearby p hp.2 B.Tc pos.le P B.D B.Y (W.ray p) (B.ray p)
      hB.2.1 hB.2.2.2.2.2.1 bc cl.self_of_nhds.2.2 (cl.mono fun _ h => h.1) t x hx
  have jets (t : K5Chart) (x : P9Pt) (hx : CompactModelSky x) :
      ∀ᶠ y in 𝓝 x, jetTruncVec N (fun e => Mf t false (e,y)) =
        jetTruncVec N (fun e => Mc t false (e,y)) := by
    have each (q : Fin 5) : ∀ᶠ v in 𝓝 x, jetTrunc N (fun e => Y e (.moser t false q) v) =
        jetTrunc N (fun e => B.Y p e (.moser t false q) v) := by
      let s := StoredRayComponent.moser t false q
      have hj := hF.2.1 N s
      have member := (hj.2.2 (p,x) (hj.2.1 ⟨hp.1,hx⟩)).2
      obtain ⟨_,_,_,_,_,_,_,_,_,_,ranges⟩ := dom
      filter_upwards [(ranges s).2.1.mem_nhds member, slices.1 t false q x hx] with v mem eq
      exact (read s v mem).symm.trans eq
    exact (eventually_all.mpr each).mono fun _ h => funext h
  have contact : ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z → ∀ q : Fin 5,
      F.X N p (.contact i j q) =ᶠ[𝓝 z]
        fun x => jetTrunc N (fun e => B.Y p e (.contact i j q) x) := by
    intro i j z hz
    obtain ⟨fv,cv,fa,ca,over,middle⟩ :=
      physicalTransitionsOfSelectedWitnesses branch glue p base present transport hW mat i j z hz
    let z' := k5Transition i j z
    let w := generationFlatToPhysical z
    let v := generationFlatToPhysical z'
    have fi := fdata i z hz.1
    have ci := cdata i z hz.1
    have fj := fdata j z' hz.2.2
    have cj := cdata j z' hz.2.2
    have back := inverseJetsFromLeftGerms comp (Fin 5) N (Mf j false) (Mc j false) (Mf j true) (Mc j true) z' v
      fj.1 cj.1 fj.2.1 cj.2.1 fj.2.2.1 cj.2.2.1 fj.2.2.2 cj.2.2.2 (jets j z' hz.2.2)
    let f := fun u : ℂ × P9Pt => (u.1,Mf i false u)
    let g := fun u : ℂ × P9Pt => (u.1,Mc i false u)
    have f0 : f (0,z) = (0,w) := Prod.ext rfl fi.1
    have g0 : g (0,z) = (0,w) := Prod.ext rfl ci.1
    have af : AnalyticAt ℂ f (0,z) := analyticAt_fst.prod fi.2.1
    have ag : AnalyticAt ℂ g (0,z) := analyticAt_fst.prod ci.2.1
    have fh := af.continuousAt.tendsto
    have ch := ag.continuousAt.tendsto
    rw [f0] at fh
    rw [g0] at ch
    let φ := physicalContactMap R i j
    let ψ := physicalContactMap (W.ray p) i j
    have jf : AnalyticAt ℂ φ (f (0,z)) := by rw [f0]; exact fa
    have jc : AnalyticAt ℂ ψ (g (0,z)) := by rw [g0]; exact ca
    have ofn := storedOverlapGerm_of_markedSeed baseF 0 (Set.mem_univ _) 0 le_rfl P (F.domain N p) liftF R S
      dom reg center fl i j z hz (seeds i j z hz) ((fh.eventually over).mono fun _ h => h.1)
      ((congrArg φ f0).trans fv) (jf.comp af)
    have oc := cartanStoredOverlapGerm_of_actualHit hB p hp.2 i j z hz
      ((ch.eventually over).mono fun _ h => h.2) ((congrArg ψ g0).trans cv) (jc.comp ag)
    have eqv : φ (f (0,z)) = v := (congrArg φ f0).trans fv
    apply finiteStoredContactJets_of_physicalConjugacy comp res N P (F.domain N p) B.D Y (B.Y p)
      R S (W.ray p) (B.ray p) (F.X N p) i j z (fl.mono fun _ h => h.2) (cl.mono fun _ h => h.2)
      (ofn.mono fun _ h => h.1) (oc.mono fun _ h => h.1) (fun q => read (.contact i j q))
      fi.2.1 ci.2.1 jf
    · change AnalyticAt ℂ ψ (f (0,z))
      rw [f0]
      exact ca
    · change AnalyticAt ℂ (Mf j true) (0,φ (f (0,z)))
      rw [eqv]
      exact fj.2.2.1
    · change AnalyticAt ℂ (Mc j true) (0,φ (f (0,z)))
      rw [eqv]
      exact cj.2.2.1
    · exact jets i z hz.1
    · change ∀ᶠ x in 𝓝 (Mf i false (0,z)), jetTruncVec N (fun e => φ (e,x)) = jetTruncVec N (fun e => ψ (e,x))
      rw [show Mf i false (0,z) = w from fi.1]
      exact middle
    · change ∀ᶠ x in 𝓝 (φ (f (0,z))), jetTruncVec N (fun e => Mf j true (e,x)) = jetTruncVec N (fun e => Mc j true (e,x))
      rw [eqv]
      exact back
  refine ⟨fun i j s x hx => contact i j x hx s, ?_⟩
  intro i j inv z hz
  obtain ⟨fv,cv,fa,ca,over,_⟩ :=
    physicalTransitionsOfSelectedWitnesses branch glue p base present transport hW mat i j z hz
  have fi := fdata i z hz.1
  have ci := cdata i z hz.1
  let w := generationFlatToPhysical z
  let f := fun u : ℂ × P9Pt => (u.1,moserAtAmplitude Y i false u)
  let g := fun u : ℂ × P9Pt => (u.1,moserAtAmplitude (B.Y p) i false u)
  have f0 : f (0,z) = (0,w) := Prod.ext rfl fi.1
  have g0 : g (0,z) = (0,w) := Prod.ext rfl ci.1
  have af : AnalyticAt ℂ f (0,z) := analyticAt_fst.prod fi.2.1
  have ag : AnalyticAt ℂ g (0,z) := analyticAt_fst.prod ci.2.1
  have fh := af.continuousAt.tendsto
  have ch := ag.continuousAt.tendsto
  rw [f0] at fh
  rw [g0] at ch
  let φ := fun u : ℂ × P9Pt => (R u.1).2.2.1 i j u.2
  let ψ := fun u : ℂ × P9Pt => (W.ray p u.1).2.2.1 i j u.2
  have jf : AnalyticAt ℂ φ (f (0,z)) := by rw [f0]; exact fa
  have jc : AnalyticAt ℂ ψ (g (0,z)) := by rw [g0]; exact ca
  have ofn := storedOverlapGerm_of_markedSeed baseF 0 (Set.mem_univ _) 0 le_rfl P (F.domain N p)
    liftF R S dom reg center fl i j z hz (seeds i j z hz) ((fh.eventually over).mono fun _ h => h.1)
    ((congrArg φ f0).trans fv) (jf.comp af)
  have oc := cartanStoredOverlapGerm_of_actualHit hB p hp.2 i j z hz
    ((ch.eventually over).mono fun _ h => h.2) ((congrArg ψ g0).trans cv) (jc.comp ag)
  exact finiteCartanInterchartMultiplierJets_of_contact hilbert ringJet invJet commute reads basic
    p base hW B hB hp.2 (F.domain N p) L A S Y dom transport reg (F.X N p) read i j z
    fl ofn oc jf jc (contact i j z hz) inv

/-- The card `T_6_3_launch_contact_group`. -/
theorem S_6_3_launch_contact_group_v1
    (h1 : T_6_3_actual_moser_inverse_data)
    (h2 : T_6_3_cartan_stored_overlap_germ_of_actual_hit)
    (h3 : T_6_3_finite_cartan_interchart_multiplier_jets_of_contact)
    (h4 : T_6_3_finite_stored_contact_jets_of_physical_conjugacy)
    (h5 : T_6_3_inverse_jets_from_left_germs)
    (h6 : T_6_3_physical_transitions_of_selected_witnesses)
    (h7 : T_6_3_stored_overlap_germ_of_marked_seed)
    (h8 : T_4_2_sky_branch)
    (h9 : T_4_2_sky_glue)
    (h10 : T_4_2_hilbert_transition)
    (h11 : T_6_jet_multivariate_comp_vec)
    (h12 : T_6_jet_trunc_residue)
    (h13 : T_6_jet_trunc_ring_hom)
    (h14 : T_6_jet_trunc_inv)
    (h15 : T_6_amp_coeff_spatial_deriv)
    (h16 : T_6_jet_coeff_trunc_formula)
    (h17 : T_5_jet_coeff_basic)
    (h18 : T_6_3_launch_joint_finite_metric_from_storage)
    (h19 : T_6_3_launch_material_position)
    (h20 : T_6_3_launch_moser_group) :
    T_6_3_launch_contact_group := by
  unfold T_6_3_launch_contact_group
  exact @launchContactGroupSlices h1 h2 (fun _ _ _ _ _ _ => h3) (fun _ _ => h4) (fun _ => h5) (fun _ _ => h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20

end ProjectiveTwistorEinsteinGerms.Cards
