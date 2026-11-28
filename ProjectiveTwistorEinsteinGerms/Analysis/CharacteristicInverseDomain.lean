module

public import ProjectiveTwistorEinsteinGerms.Analysis.CharacteristicInitialPointInverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CharacteristicInverseDomain

open Set Filter Metric ActualScalarCharacteristicBounds ActualScalarCharacteristicField
open CharacteristicInitializedFlow CharacteristicBoundedFlow CharacteristicInitialPointInverse
open NormalizedQGroupedCoefficientBounds
open scoped Topology

theorem actual_inverse_neighborhood (A a b M R : ℝ) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ u ∈ ball ((0,0) : PhaseSpace) epsilon,
      u ∈ (chart A a b M R).source ∧ u ∈ (chart A a b M R).target ∧
        AnalyticAt ℂ (inverse A a b M R) u := by
  have hn : ∀ᶠ u in 𝓝 ((0,0) : PhaseSpace),
      u ∈ (chart A a b M R).source ∧ u ∈ (chart A a b M R).target ∧
        AnalyticAt ℂ (inverse A a b M R) u := by
    filter_upwards [(chart A a b M R).open_source.mem_nhds (zero_mem_source A a b M R),
      (chart A a b M R).open_target.mem_nhds (zero_mem_target A a b M R),
      (inverse_analyticAt_zero A a b M R).eventually_analyticAt] with u hs ht ha
    exact ⟨hs,ht,ha⟩
  exact Metric.mem_nhds_iff.mp hn

theorem inverse_zero_time (A a b M R : ℝ) (z : ℂ)
    (hs : ((0,z) : PhaseSpace) ∈ (chart A a b M R).source)
    (hi : flow A a b M R (0,z) = initialCurve M R z) :
    inverse A a b M R (0,z) = (0,z) := by
  have he : coordinateMap A a b M R (0,z) = (0,z) := by
    apply Prod.ext
    · rfl
    · exact congrArg Prod.fst hi
  simpa only [he] using inverse_coordinateMap A a b M R (0,z) hs

/-- Differentiate the actual analytic right inverse:every selected root is simple. -/
theorem actual_initial_point_simple (A a b M R : ℝ) (tau z : ℂ)
    (ht : ((tau,z) : PhaseSpace) ∈ (chart A a b M R).target)
    (hx : AnalyticAt ℂ (inverse A a b M R) (tau,z))
    (hf : AnalyticAt ℂ (flow A a b M R) (tau,initialPoint A a b M R (tau,z))) :
    deriv (fun zeta => (flow A a b M R (tau,zeta)).1)
      (initialPoint A a b M R (tau,z)) ≠ 0 := by
  let f := fun zeta : ℂ => (flow A a b M R (tau,zeta)).1
  let g := fun y : ℂ => initialPoint A a b M R (tau,y)
  have hp : AnalyticAt ℂ (fun y : ℂ => ((tau,y) : PhaseSpace)) z :=
    analyticAt_const.prod analyticAt_id
  have ha : AnalyticAt ℂ f (g z) :=
    (analyticAt_fst.comp hf).comp (analyticAt_const.prod analyticAt_id)
  have hb : AnalyticAt ℂ g z := (analyticAt_snd.comp hx).comp hp
  have htarget : ∀ᶠ y in 𝓝 z, ((tau,y) : PhaseSpace) ∈ (chart A a b M R).target :=
    hp.continuousAt ((chart A a b M R).open_target.mem_nhds ht)
  have heq : f ∘ g =ᶠ[𝓝 z] id := by
    filter_upwards [htarget] with y hy
    exact actual_initial_point_right_inverse A a b M R tau y hy
  have hc := ha.differentiableAt.hasDerivAt.comp z hb.differentiableAt.hasDerivAt
  have hid := (hasDerivAt_id z).congr_of_eventuallyEq heq
  have hproduct := hc.unique hid
  intro hzero
  change deriv f (g z) = 0 at hzero
  rw [hzero,zero_mul] at hproduct
  exact zero_ne_one hproduct

/-- The original scalar function,using the constructed initial-point inverse. -/
def scalarSolution (A M R : ℝ) (u : PhaseSpace) : ℂ :=
  (flow A groupedA groupedB M R (u.1,initialPoint A groupedA groupedB M R u)).2

/-- Full specified inverse disk and bounded jointly holomorphic scalar solution,with the original forward estimates. -/
theorem actual_original_inverse_domain (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ rho T : ℝ, 0 < rho ∧ rho ≤ R/8 ∧ 16*groupedB*rho^2*scalarCeiling M ≤ 1 ∧ 0 < T ∧
      (∀ tau zeta : ℂ, ‖tau‖ < T → ‖zeta‖ ≤ rho →
        AnalyticAt ℂ (flow A groupedA groupedB M R) (tau,zeta) ∧
        HasDerivAt (fun t => flow A groupedA groupedB M R (t,zeta))
          (vectorField A groupedA groupedB (flow A groupedA groupedB M R (tau,zeta))) tau ∧
        flow A groupedA groupedB M R (0,zeta) = initialCurve M R zeta ∧
        ‖scaledDisplacement (flow A groupedA groupedB M R) rho (scalarCeiling M) (tau,zeta)‖ < 1/8 ∧
        ‖(flow A groupedA groupedB M R (tau,zeta)).1-zeta‖ < rho/8 ∧
        ‖(flow A groupedA groupedB M R (tau,zeta)).2-initialValue M R zeta‖ < scalarCeiling M/8 ∧
        flow A groupedA groupedB M R (tau,zeta) ∈ polydisc (2*rho) (scalarCeiling M)) ∧
      (∀ tau z : ℂ, ‖tau‖ < T → ‖z‖ < rho/2 →
        AnalyticAt ℂ (initialPoint A groupedA groupedB M R) (tau,z) ∧
        ‖initialPoint A groupedA groupedB M R (tau,z)‖ < 3*rho/4 ∧
        (flow A groupedA groupedB M R (tau,initialPoint A groupedA groupedB M R (tau,z))).1 = z ∧
        deriv (fun zeta => (flow A groupedA groupedB M R (tau,zeta)).1)
          (initialPoint A groupedA groupedB M R (tau,z)) ≠ 0 ∧
        (∀ zeta : ℂ, ‖zeta‖ < 3*rho/4 → (flow A groupedA groupedB M R (tau,zeta)).1 = z →
          zeta = initialPoint A groupedA groupedB M R (tau,z)) ∧
        AnalyticAt ℂ (scalarSolution A M R) (tau,z) ∧
        ‖scalarSolution A M R (tau,z)‖ ≤ scalarCeiling M ∧
        scalarSolution A M R (0,z) = initialValue M R z) := by
  obtain ⟨epsilon,hepsilon,hchart⟩ := actual_inverse_neighborhood A groupedA groupedB M R
  obtain ⟨delta,hdelta,hflow⟩ := actual_common_complex_time_flow A groupedA groupedB M R
  let sigma := min epsilon delta/2
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hse : sigma < epsilon := by
    have h := min_le_left epsilon delta
    dsimp [sigma]
    linarith
  have hsd : sigma < delta := by
    have h := min_le_right epsilon delta
    dsimp [sigma]
    linarith
  let rho := min (originalRadius M R) sigma
  have hrho : 0 < rho := lt_min (original_radius_reserve M R hM hR).1 hsigma
  have hrs : rho ≤ sigma := min_le_right _ _
  have hreserve := original_reserve_below M R rho hM hR hrho.le (min_le_left _ _)
  have hchartK : ∀ u ∈ polydisc sigma rho,
      u ∈ (chart A groupedA groupedB M R).source ∧ u ∈ (chart A groupedA groupedB M R).target ∧
        AnalyticAt ℂ (inverse A groupedA groupedB M R) u := by
    intro u hu
    rw [polydisc_mem] at hu
    apply hchart
    rw [mem_ball,dist_eq_norm]
    simpa [Prod.norm_def] using (max_lt_iff.mpr
      ⟨hu.1.trans_lt hse,(hu.2.trans hrs).trans_lt hse⟩)
  have hflowK : ∀ u ∈ polydisc sigma rho,
      AnalyticAt ℂ (flow A groupedA groupedB M R) u ∧
      HasDerivAt (fun t => flow A groupedA groupedB M R (t,u.2))
        (vectorField A groupedA groupedB (flow A groupedA groupedB M R u)) u.1 ∧
      flow A groupedA groupedB M R (0,u.2) = initialCurve M R u.2 := by
    intro u hu
    rw [polydisc_mem] at hu
    exact hflow u.1 u.2 (hu.1.trans_lt hsd) ((hu.2.trans hrs).trans_lt hsd)
  have hf : ContinuousOn (flow A groupedA groupedB M R) (polydisc sigma rho) :=
    fun u hu => (hflowK u hu).1.continuousAt.continuousWithinAt
  have hx : ContinuousOn (inverse A groupedA groupedB M R) (polydisc sigma rho) :=
    fun u hu => (hchartK u hu).2.2.continuousAt.continuousWithinAt
  obtain ⟨Tf,hTf,hTfs,hfdisp⟩ := uniform_scaled_displacement
    (flow A groupedA groupedB M R) sigma rho (scalarCeiling M) hsigma hf
  obtain ⟨Ti,hTi,_hTis,hidisp⟩ := uniform_scaled_displacement
    (inverse A groupedA groupedB M R) sigma rho rho hsigma hx
  let T := min Tf Ti
  have hT : 0 < T := lt_min hTf hTi
  have hTs : T ≤ sigma := (min_le_left _ _).trans hTfs
  have hmem : ∀ tau z : ℂ, ‖tau‖ < T → ‖z‖ ≤ rho → ((tau,z) : PhaseSpace) ∈ polydisc sigma rho := by
    intro tau z ht hz
    rw [polydisc_mem]
    exact ⟨(ht.trans_le hTs).le,hz⟩
  have hzeroMem : ∀ z : ℂ, ‖z‖ ≤ rho → ((0,z) : PhaseSpace) ∈ polydisc sigma rho := by
    intro z hz
    rw [polydisc_mem]
    exact ⟨by simpa only [norm_zero] using hsigma.le,hz⟩
  have hinitialInverse : ∀ z : ℂ, ‖z‖ ≤ rho → inverse A groupedA groupedB M R (0,z) = (0,z) := by
    intro z hz
    exact inverse_zero_time A groupedA groupedB M R z (hchartK _ (hzeroMem z hz)).1
      (hflowK _ (hzeroMem z hz)).2.2
  have hforward : ∀ tau zeta : ℂ, ‖tau‖ < T → ‖zeta‖ ≤ rho →
      AnalyticAt ℂ (flow A groupedA groupedB M R) (tau,zeta) ∧
      HasDerivAt (fun t => flow A groupedA groupedB M R (t,zeta))
        (vectorField A groupedA groupedB (flow A groupedA groupedB M R (tau,zeta))) tau ∧
      flow A groupedA groupedB M R (0,zeta) = initialCurve M R zeta ∧
      ‖scaledDisplacement (flow A groupedA groupedB M R) rho (scalarCeiling M) (tau,zeta)‖ < 1/8 ∧
      ‖(flow A groupedA groupedB M R (tau,zeta)).1-zeta‖ < rho/8 ∧
      ‖(flow A groupedA groupedB M R (tau,zeta)).2-initialValue M R zeta‖ < scalarCeiling M/8 ∧
      flow A groupedA groupedB M R (tau,zeta) ∈ polydisc (2*rho) (scalarCeiling M) := by
    intro tau zeta ht hz
    rcases hflowK _ (hmem tau zeta ht hz) with ⟨ha,hd,hi⟩
    have hs := hfdisp tau zeta (ht.trans_le (min_le_left _ _)) hz
    have hc := component_displacements (flow A groupedA groupedB M R) rho (scalarCeiling M)
      hrho (scalarCeiling_positive M hM) tau zeta hs
    have hc' : ‖(flow A groupedA groupedB M R (tau,zeta)).1-zeta‖ < rho/8 ∧
        ‖(flow A groupedA groupedB M R (tau,zeta)).2-initialValue M R zeta‖ < scalarCeiling M/8 := by
      simpa only [hi,initialCurve] using hc
    exact ⟨ha,hd,hi,hs,hc'.1,hc'.2,
      displacement_implies_original_polydisc M R rho hM hR hrho hreserve.1 zeta hz _ hc'.1 hc'.2⟩
  refine ⟨rho,T,hrho,hreserve.1,hreserve.2,hT,hforward,?_⟩
  intro tau z ht hz
  have hzrho : ‖z‖ ≤ rho := by linarith
  have hu := hmem tau z ht hzrho
  rcases hchartK _ hu with ⟨_hsource,htarget,hxa⟩
  have hpa : AnalyticAt ℂ (initialPoint A groupedA groupedB M R) (tau,z) := analyticAt_snd.comp hxa
  have hc := (component_displacements (inverse A groupedA groupedB M R) rho rho hrho hrho tau z
    (hidisp tau z (ht.trans_le (min_le_right _ _)) hzrho)).2
  rw [hinitialInverse z hzrho] at hc
  change ‖initialPoint A groupedA groupedB M R (tau,z)-z‖ < rho/8 at hc
  have hpoint : ‖initialPoint A groupedA groupedB M R (tau,z)‖ < 3*rho/4 := by
    calc
      ‖initialPoint A groupedA groupedB M R (tau,z)‖ =
          ‖(initialPoint A groupedA groupedB M R (tau,z)-z)+z‖ := by rw [sub_add_cancel]
      _ ≤ ‖initialPoint A groupedA groupedB M R (tau,z)-z‖+‖z‖ := norm_add_le _ _
      _ < 3*rho/4 := by linarith
  have hpointRho : ‖initialPoint A groupedA groupedB M R (tau,z)‖ ≤ rho := by linarith
  rcases hforward tau (initialPoint A groupedA groupedB M R (tau,z)) ht hpointRho with
    ⟨hfa,_hfd,_hfi,_hfs,_hfz,_hfw,hfp⟩
  have hroot := actual_initial_point_right_inverse A groupedA groupedB M R tau z htarget
  have hsimple := actual_initial_point_simple A groupedA groupedB M R tau z htarget hxa hfa
  have hunique : ∀ zeta : ℂ, ‖zeta‖ < 3*rho/4 → (flow A groupedA groupedB M R (tau,zeta)).1 = z →
      zeta = initialPoint A groupedA groupedB M R (tau,z) := by
    intro zeta hzeta he
    have hzr : ‖zeta‖ ≤ rho := by linarith
    exact actual_initial_point_unique_in_source A groupedA groupedB M R tau z zeta
      (hchartK _ (hmem tau zeta ht hzr)).1 he
  have hsa : AnalyticAt ℂ (scalarSolution A M R) (tau,z) := by
    have hj : AnalyticAt ℂ
        (fun u : PhaseSpace => (u.1,initialPoint A groupedA groupedB M R u)) (tau,z) :=
      analyticAt_fst.prod hpa
    have hh := hfa.comp
      (f := fun u : PhaseSpace => (u.1,initialPoint A groupedA groupedB M R u))
      (x := ((tau,z) : PhaseSpace)) hj
    simpa [scalarSolution,Function.comp_def] using! (analyticAt_snd.comp hh)
  have hbound : ‖scalarSolution A M R (tau,z)‖ ≤ scalarCeiling M :=
    ((polydisc_mem _ _ _).mp hfp).2
  have hinit : scalarSolution A M R (0,z) = initialValue M R z := by
    have hp0 : initialPoint A groupedA groupedB M R (0,z) = z :=
      congrArg Prod.snd (hinitialInverse z hzrho)
    have hf0 := (hflowK _ (hzeroMem z hzrho)).2.2
    unfold scalarSolution
    rw [hp0]
    exact congrArg Prod.snd hf0
  exact ⟨hpa,hpoint,hroot,hsimple,hunique,hsa,hbound,hinit⟩

end ProjectiveTwistorEinsteinGerms.CharacteristicInverseDomain
