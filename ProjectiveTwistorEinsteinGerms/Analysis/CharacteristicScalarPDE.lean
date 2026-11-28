module

public import ProjectiveTwistorEinsteinGerms.Analysis.CharacteristicInverseDomain

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CharacteristicScalarPDE

open Set Filter Metric ActualScalarCharacteristicBounds ActualScalarCharacteristicField
open CharacteristicInitializedFlow CharacteristicBoundedFlow CharacteristicInitialPointInverse
open CharacteristicInverseDomain NormalizedQGroupedCoefficientBounds
open scoped Topology

theorem scalarSolution_along_characteristic (A M R : ℝ) (u : PhaseSpace)
    (hu : u ∈ (chart A groupedA groupedB M R).source) :
    scalarSolution A M R (coordinateMap A groupedA groupedB M R u) =
      (flow A groupedA groupedB M R u).2 := by
  have hi := inverse_coordinateMap A groupedA groupedB M R u hu
  have hz := congrArg Prod.snd hi
  have hp : ((coordinateMap A groupedA groupedB M R u).1,
      initialPoint A groupedA groupedB M R (coordinateMap A groupedA groupedB M R u)) = u := by
    apply Prod.ext
    · rfl
    · exact hz
  unfold scalarSolution
  rw [hp]

theorem actual_partial_derivatives (f : PhaseSpace → ℂ) (u : PhaseSpace) (hf : AnalyticAt ℂ f u) :
    deriv (fun t => f (t,u.2)) u.1 = fderiv ℂ f u (1,0) ∧
      deriv (fun z => f (u.1,z)) u.2 = fderiv ℂ f u (0,1) := by
  have ht := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt u.1
    (hasFDerivAt_prodMk_left u.1 u.2).hasDerivAt
  have hz := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt u.2
    (hasFDerivAt_prodMk_right u.1 u.2).hasDerivAt
  exact ⟨by simpa using! ht.deriv,by simpa using! hz.deriv⟩

/-- Differentiate the actual characteristic identity,using the actual original vector field. -/
theorem actual_scalar_PDE_of_characteristics (A M R : ℝ) (tau z : ℂ)
    (ht : ((tau,z) : PhaseSpace) ∈ (chart A groupedA groupedB M R).target)
    (hf : AnalyticAt ℂ (scalarSolution A M R) (tau,z))
    (hode : HasDerivAt
      (fun t => flow A groupedA groupedB M R (t,initialPoint A groupedA groupedB M R (tau,z)))
      (vectorField A groupedA groupedB
        (flow A groupedA groupedB M R (tau,initialPoint A groupedA groupedB M R (tau,z)))) tau) :
    deriv (fun t => scalarSolution A M R (t,z)) tau =
      (A : ℂ)*(1+z*partialW groupedA groupedB z (scalarSolution A M R (tau,z)))*
        deriv (fun y => scalarSolution A M R (tau,y)) z+
      (A : ℂ)*z*partialZ groupedA groupedB z (scalarSolution A M R (tau,z)) := by
  let q := initialPoint A groupedA groupedB M R (tau,z)
  let L := fderiv ℂ (scalarSolution A M R) (tau,z)
  let v := vectorField A groupedA groupedB (flow A groupedA groupedB M R (tau,q))
  have hpair : inverse A groupedA groupedB M R (tau,z) = (tau,q) := by
    apply Prod.ext
    · exact inverse_preserves_time A groupedA groupedB M R (tau,z) ht
    · rfl
  have hs : ((tau,q) : PhaseSpace) ∈ (chart A groupedA groupedB M R).source := by
    have h := (chart A groupedA groupedB M R).map_target ht
    change inverse A groupedA groupedB M R (tau,z) ∈ (chart A groupedA groupedB M R).source at h
    rw [hpair] at h
    exact h
  have hroot := actual_initial_point_right_inverse A groupedA groupedB M R tau z ht
  have hgu : coordinateMap A groupedA groupedB M R (tau,q) = (tau,z) := Prod.ext rfl hroot
  have hztime : HasDerivAt (fun t => (flow A groupedA groupedB M R (t,q)).1) v.1 tau := by
    have hp : HasFDerivAt (Prod.fst : PhaseSpace → ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ)
        (flow A groupedA groupedB M R (tau,q)) := hasFDerivAt_fst
    simpa [q,v,Function.comp_def] using! hp.comp_hasDerivAt tau hode
  have hwtime : HasDerivAt (fun t => (flow A groupedA groupedB M R (t,q)).2) v.2 tau := by
    have hp : HasFDerivAt (Prod.snd : PhaseSpace → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ)
        (flow A groupedA groupedB M R (tau,q)) := hasFDerivAt_snd
    simpa [q,v,Function.comp_def] using! hp.comp_hasDerivAt tau hode
  have hgtime : HasDerivAt (fun t => coordinateMap A groupedA groupedB M R (t,q)) (1,v.1) tau := by
    simpa [coordinateMap] using!
      ((hasDerivAt_id tau).hasFDerivAt.prodMk hztime.hasFDerivAt).hasDerivAt
  have hbase : HasFDerivAt (scalarSolution A M R) L (coordinateMap A groupedA groupedB M R (tau,q)) := by
    rw [hgu]
    exact hf.differentiableAt.hasFDerivAt
  have hc := hbase.comp_hasDerivAt tau hgtime
  have hsource : ∀ᶠ t in 𝓝 tau, ((t,q) : PhaseSpace) ∈ (chart A groupedA groupedB M R).source :=
    (continuous_id.prodMk continuous_const).continuousAt
      ((chart A groupedA groupedB M R).open_source.mem_nhds hs)
  have heq : (fun t => scalarSolution A M R (coordinateMap A groupedA groupedB M R (t,q))) =ᶠ[𝓝 tau]
      (fun t => (flow A groupedA groupedB M R (t,q)).2) := by
    filter_upwards [hsource] with t ht
    exact scalarSolution_along_characteristic A M R (t,q) ht
  have hv : L (1,v.1) = v.2 := hc.unique (hwtime.congr_of_eventuallyEq heq)
  have hsplit : ((1,v.1) : PhaseSpace) = (1,0)+v.1 • ((0,1) : PhaseSpace) := by
    ext <;> simp
  rw [hsplit,map_add,map_smul,smul_eq_mul] at hv
  have hphase : flow A groupedA groupedB M R (tau,q) = (z,scalarSolution A M R (tau,z)) :=
    Prod.ext hroot rfl
  dsimp [v] at hv
  rw [hphase] at hv
  simp only [vectorField] at hv
  rcases actual_partial_derivatives (scalarSolution A M R) (tau,z) hf with ⟨hdt,hdz⟩
  rw [hdt,hdz]
  change L (1,0) = (A : ℂ)*(1+z*partialW groupedA groupedB z (scalarSolution A M R (tau,z)))*L (0,1)+
    (A : ℂ)*z*partialZ groupedA groupedB z (scalarSolution A M R (tau,z))
  linear_combination hv

/-- A genuine positive scalar domain for the original bounded holomorphic solution and PDE. -/
theorem actual_original_bounded_scalar_PDE (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ rho T : ℝ, 0 < rho ∧ rho ≤ R/8 ∧ 16*groupedB*rho^2*scalarCeiling M ≤ 1 ∧ 0 < T ∧
      ∀ tau z : ℂ, ‖tau‖ < T → ‖z‖ < rho/2 →
        AnalyticAt ℂ (scalarSolution A M R) (tau,z) ∧
        ‖scalarSolution A M R (tau,z)‖ ≤ scalarCeiling M ∧
        scalarSolution A M R (0,z) = initialValue M R z ∧
        3/4 ≤ ‖denominator groupedB z (scalarSolution A M R (tau,z))‖ ∧
        deriv (fun t => scalarSolution A M R (t,z)) tau =
          (A : ℂ)*(1+z*partialW groupedA groupedB z (scalarSolution A M R (tau,z)))*
            deriv (fun y => scalarSolution A M R (tau,y)) z+
          (A : ℂ)*z*partialZ groupedA groupedB z (scalarSolution A M R (tau,z)) := by
  obtain ⟨rho0,T0,hrho0,_hR80,_hreserve0,hT0,hforward,hinv⟩ := actual_original_inverse_domain A M R hM hR
  obtain ⟨epsilon,hepsilon,hchart⟩ := actual_inverse_neighborhood A groupedA groupedB M R
  let rho := min rho0 (min (originalRadius M R) (epsilon/2))
  let T := min T0 (epsilon/2)
  have hrho : 0 < rho := lt_min hrho0 (lt_min (original_radius_reserve M R hM hR).1 (by positivity))
  have hT : 0 < T := lt_min hT0 (by positivity)
  have hrr : rho ≤ rho0 := min_le_left _ _
  have hre : rho ≤ epsilon/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hreserve := original_reserve_below M R rho hM hR hrho.le
    ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨rho,T,hrho,hreserve.1,hreserve.2,hT,?_⟩
  intro tau z ht hz
  have ht0 : ‖tau‖ < T0 := ht.trans_le (min_le_left _ _)
  have hz0 : ‖z‖ < rho0/2 := hz.trans_le (by linarith)
  have hball : ((tau,z) : PhaseSpace) ∈ ball ((0,0) : PhaseSpace) epsilon := by
    rw [mem_ball,dist_eq_norm]
    have hte := ht.trans_le (min_le_right T0 (epsilon/2))
    simpa [Prod.norm_def] using (max_lt_iff.mpr ⟨by linarith,by linarith⟩)
  have htarget := (hchart _ hball).2.1
  rcases hinv tau z ht0 hz0 with ⟨_hpa,hpoint,_hroot,_hsimple,_hunique,hfa,hbound,hinit⟩
  have hpointRho : ‖initialPoint A groupedA groupedB M R (tau,z)‖ ≤ rho0 := by linarith
  have hode := (hforward tau (initialPoint A groupedA groupedB M R (tau,z)) ht0 hpointRho).2.1
  have hpde := actual_scalar_PDE_of_characteristics A M R tau z htarget hfa hode
  have hden := denominator_norm_lower groupedB rho (scalarCeiling M) groupedB_pos.le hrho.le
    (scalarCeiling_positive M hM).le hreserve.2 z (scalarSolution A M R (tau,z)) (by linarith) hbound
  exact ⟨hfa,hbound,hinit,hden,hpde⟩

end ProjectiveTwistorEinsteinGerms.CharacteristicScalarPDE
