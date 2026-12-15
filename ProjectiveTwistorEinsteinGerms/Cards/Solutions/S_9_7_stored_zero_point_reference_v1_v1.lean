module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_zero_point_reference_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_cartan_zero_flat_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_zero_moser_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_fixed_flat_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology Matrix BigOperators

private theorem cartanZero_compact_inside (D : GenerationDomains) (hR : 1 < D.directionRadius)
    {i j : K5Chart} {z : P9Pt} (hz : CompactModelSkyOverlap i j z) : ModelSkyOverlap D i j z :=
  ⟨⟨hz.1.1, hz.1.2.1.trans_lt hR, hz.1.2.2.trans_lt hR⟩, hz.2.1,
    ⟨hz.2.2.1, hz.2.2.2.1.trans_lt hR, hz.2.2.2.2.trans_lt hR⟩⟩

private theorem cartanZero_compact_tube {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {z : P9Pt} (hz : CompactModelSky z) : z ∈ k5Tube δ R := by
  have h := hz.1
  change z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 at h
  exact ⟨by simpa [h.1] using hδ, by simpa [h.2.1] using hδ,
    by simpa [h.2.2] using hδ, hz.2.1.trans_lt hR, hz.2.2.trans_lt hR⟩

theorem S_9_7_stored_zero_point_reference_v1_v1
    (hFlow : T_9_7_cartan_zero_flat_flow_v1) (hMoser : T_9_7_stored_zero_moser_v1)
    (hFixed : T_6_fixed_flat_presentation) (hTransition : T_5_1_flat_transition_analytic_at) :
    T_9_7_stored_zero_point_reference_v1 := by
  intro k P a W B hP hW hB p hp i j z hz
  have hPa := hB.1.2.2 hp
  have hAt0 := hB.2.2.2.2.2.2.2.2 p hp 0 (mem_closedBall_self (zero_lt_one.trans hB.2.2.1).le)
  have hW0 := hW.2.2.2.2.2 p hPa 0 (mem_closedBall_self (zero_lt_one.trans hW.1).le)
  have hPhysical := hW0.2.2.2.1
  have hUniqueHit := hW0.2.2.2.2.2.1
  have hWRay := hW0.2.2.2.2.2.2.1
  let F := W.frame p 0
  let G := W.geodesic p 0
  let e := P.physicalChart
  let F₀ : Point → Matrix Index Index ℂ := fun _ => 1
  let G₀ : Point → Point → ℂ → Point := fun x k t => x + t • k
  let τ := hitTransition F G W.timeRadius W.chartRadius e
  have he : e = fixedFlatPhysicalChart := by
    apply Equiv.ext
    exact hP.2.2.2.1
  obtain ⟨hFrame, hStraight⟩ := hFlow P a W hW p hPa
  obtain ⟨δ, R, hδ, hR, hTubes⟩ := hMoser P a W B hP hW hB p hp
  have hTop : IsOpen (k5Tube δ R) :=
    (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
            (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))
  have hOverlap : IsOpen (k5Overlap i j) := by
    have hCoord (C : Prop) (d : Fin 5) : IsOpen {x : P9Pt | C → x d ≠ 0} := by
      by_cases hC : C
      · rw [show {x : P9Pt | C → x d ≠ 0} = (fun x : P9Pt => x d) ⁻¹' {v : ℂ | v ≠ 0} by
          ext x; simp [hC]]
        exact isOpen_ne.preimage (continuous_apply d)
      · simp [hC]
    exact (hCoord (i.1 ≠ j.1) 4).inter (hCoord (i.2 ≠ j.2) 2)
  have hRgeom := hAt0.2.2.2.2.1
  have hRcenter := hAt0.2.2.2.2.2.2.1
  have hRnorm := hAt0.2.2.1
  rw [hWRay] at hRnorm
  have hR0 : z ∈ (B.ray p 0).2.1 i j :=
    (hRcenter.2.2.2.2.2.2 i j z (cartanZero_compact_inside B.D hB.2.1.2.1 hz)).1
  have hRopen : IsOpen ((B.ray p 0).2.1 i j) := (hRgeom.2.2.2.2.2.2.2.1.2.1 i j).1
  have hZ := hTop.mem_nhds (cartanZero_compact_tube hδ hR hz.1)
  have hZ' := hTop.mem_nhds (cartanZero_compact_tube hδ hR hz.2.2)
  have hCont := (hTransition i j hOverlap Subset.rfl z hz.2.1).continuousAt
  have hTg : ∀ᶠ x in 𝓝 z, k5Transition i j x ∈ k5Tube δ R := hCont.tendsto hZ'
  have hEv := ((Filter.eventually_of_mem hZ (fun _ hx => hx)).and hTg).and
    ((Filter.eventually_of_mem (hOverlap.mem_nhds hz.2.1) (fun _ hx => hx)).and
      (Filter.eventually_of_mem (hRopen.mem_nhds hR0) (fun _ hx => hx)))
  filter_upwards [hEv] with x hx
  obtain ⟨⟨hx₁, hx₂⟩, hxOv, hxActual⟩ := hx
  let u := generationFlatToPhysical x
  let v := generationFlatToPhysical (k5Transition i j x)
  obtain ⟨hu, hMu, _⟩ := (hTubes i).2 x hx₁
  obtain ⟨hv, _, hMv⟩ := (hTubes j).2 (k5Transition i j x) hx₂
  have huFlat : u ∈ canonChart W.chartRadius (fixedFlatPhysicalChart i) := by
    rw [← he]
    exact hu
  have hvFlat : v ∈ canonChart W.chartRadius (fixedFlatPhysicalChart j) := by
    rw [← he]
    exact hv
  have hFlatHitLaw := (hFixed.2.2 i j x hxOv).2.2.2.2 W.chartRadius W.timeRadius
    (by linarith [hPhysical.1, hPhysical.2.1]) huFlat
  obtain ⟨hHitFlat, _, _⟩ := hFlatHitLaw.2 hvFlat
  have huF : F (hitBase (e i) u) = 1 := hFrame _ (mem_ball_zero_iff.mpr hu.1)
  have hvF : F (hitBase (e j) v) = 1 := hFrame _ (mem_ball_zero_iff.mpr hv.1)
  have huDir : canonDir F (e i) u = canonDir F₀ (e i) u := by
    simp only [canonDir, huF, F₀]
  have hvDir : canonDir F (e j) v = canonDir F₀ (e j) v := by
    simp only [canonDir, hvF, F₀]
  let x₀ := hitBase (e i) u
  let k₀ := canonDir F (e i) u
  let t₀ := fixedFlatHitTime i j x
  let s₀ := fixedFlatHitSpeed i j x
  have hHitFlat' : canonHitAt F₀ G₀ W.timeRadius x₀ (canonDir F₀ (e i) u) (e j) v s₀ t₀ := by
    change canonHitAt F₀ G₀ W.timeRadius (hitBase (e i) u) (canonDir F₀ (e i) u) (e j) v s₀ t₀
    rw [he]
    simpa only [canonDir, F₀, G₀, Matrix.one_mulVec, fixedFlatPosition, fixedFlatDirection,
      u, v, s₀, t₀] using hHitFlat
  have hVel : ‖k₀‖ < W.velocityBound := hPhysical.2.2.2.2.2.2.2.1
    (e i) x₀ (hitDir u) hu.1 hu.2.1 hu.2.2
  obtain ⟨hPosition, hVelocity⟩ := hStraight x₀ k₀ hu.1 hVel t₀ hHitFlat'.1
  have hFlatDer : deriv (G₀ x₀ (canonDir F₀ (e i) u)) t₀ = canonDir F₀ (e i) u := by
    simpa [G₀, id] using
      ((hasDerivAt_const t₀ x₀).add ((hasDerivAt_id t₀).smul_const (canonDir F₀ (e i) u))).deriv
  have hHit : canonHitAt F G W.timeRadius x₀ k₀ (e j) v s₀ t₀ := by
    refine ⟨hHitFlat'.1, ?_, ?_⟩
    · change W.geodesic p 0 x₀ k₀ t₀ = hitBase (e j) v
      rw [hPosition]
      have hd : k₀ = canonDir F₀ (e i) u := huDir
      rw [hd]
      exact hHitFlat'.2.1
    · change deriv (W.geodesic p 0 x₀ k₀) t₀ = s₀ • canonDir F (e j) v
      rw [hVelocity, hvDir]
      exact huDir.trans (hFlatDer.symm.trans hHitFlat'.2.2)
  have hIn : u ∈ hitOverlap F G W.timeRadius W.chartRadius (e i) (e j) :=
    ⟨hu, v, hv, s₀, t₀, hHit⟩
  obtain ⟨_, _, _, _, hUnique⟩ := hUniqueHit i j u hIn
  have hTau : τ i j u = v := (hUnique v s₀ t₀ hv hHit).1.symm
  have hφ := (hRnorm.2.1 i j x hxActual).2.2.1
  have hRead := (hRgeom.2.2.2.2.2.2.2.2.2 i j x hxActual).1
  rw [← hRead, hφ, hMu]
  change storedMoser (B.Y p 0) j true (τ i j u) = k5Transition i j x
  rwa [hTau]

end ProjectiveTwistorEinsteinGerms.Cards

end
