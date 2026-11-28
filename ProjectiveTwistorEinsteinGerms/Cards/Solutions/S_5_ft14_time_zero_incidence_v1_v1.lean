module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_time_zero_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft8_eikonal_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_jet_vanishing_factor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# Proof of `T_5_ft14_time_zero_incidence_v1` (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Matrix
open scoped Topology

private theorem ft14t_jet1_trivial (f : K5Dir → ℂ) (q : K5Dir) :
    k5Jet1 f q 2 = q 0 ∧ k5Jet1 f q 4 = q 1 :=
  ⟨by simp [k5Jet1], by simp [k5Jet1]⟩

private theorem ft14t_flat_jet (i : K5Chart) (x : MPt) (q : K5Dir) :
    let a := x (p1Hat i.2, p1Hat i.1)
    let b := x (p1Other i.2, p1Hat i.1)
    let c := x (p1Hat i.2, p1Other i.1)
    let d := x (p1Other i.2, p1Other i.1)
    k5Jet1 (ft2FlatScalar i x) q = ![a + q 1 * c, b + q 1 * d, q 0, -(c + q 0 * d), q 1] := by
  intro a b c d
  let π₀ := (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ)
  let π₁ := (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ)
  have h := (((hasFDerivAt_const (𝕜 := ℂ) a q).add (π₀.hasFDerivAt.mul_const b)).add
    (π₁.hasFDerivAt.mul_const c)).add ((π₀.hasFDerivAt.mul π₁.hasFDerivAt).mul_const d)
  unfold k5Jet1
  have eqd : fderiv ℂ (ft2FlatScalar i x) q = _ := h.fderiv
  rw [eqd]
  funext l
  fin_cases l <;> simp [ft2FlatScalar, π₀, π₁, a, b, c, d] <;> ring

private theorem ft14t_flat_jet' (i : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar i x) q =
      ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
        x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1), q 0,
        -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)), q 1] :=
  ft14t_flat_jet i x q

private theorem ft14_jet0 (f : ℂ → ℂ) :
    jetTrunc 0 f = algebraMap ℂ (JetAlgebra 0) (f 0) := by
  unfold jetTrunc jetTruncPoly ampTaylorCoeff
  simp [AdjoinRoot.algebraMap_eq]

private theorem ft14_jetTrunc_congr (M : ℕ) {f1 f2 : ℂ → ℂ} (h : f1 =ᶠ[𝓝 0] f2) :
    jetTrunc M f1 = jetTrunc M f2 := by
  have hc : ∀ n, ampTaylorCoeff f1 n = ampTaylorCoeff f2 n := by
    intro n
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f1 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f2 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem ft14_jetTrunc_sub (h_hom : T_6_jet_trunc_ring_hom)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g := by
  have hsub : (fun ε => f ε - g ε) = f + (fun _ : ℂ => (-1 : ℂ)) * g := by
    funext ε
    show f ε - g ε = f ε + (-1 : ℂ) * g ε
    ring
  have h1 : jetTrunc M (f + (fun _ : ℂ => (-1 : ℂ)) * g) =
      jetTrunc M f + jetTrunc M ((fun _ : ℂ => (-1 : ℂ)) * g) :=
    (h_hom M f ((fun _ : ℂ => (-1 : ℂ)) * g) hf (analyticAt_const.mul hg)).1
  have h2 : jetTrunc M ((fun _ : ℂ => (-1 : ℂ)) * g) =
      jetTrunc M (fun _ : ℂ => (-1 : ℂ)) * jetTrunc M g :=
    (h_hom M (fun _ : ℂ => (-1 : ℂ)) g analyticAt_const hg).2.1
  have h3 : jetTrunc M (fun _ : ℂ => (-1 : ℂ)) = algebraMap ℂ (JetAlgebra M) (-1) :=
    (h_hom M f g hf hg).2.2 (-1)
  rw [hsub, h1, h2, h3, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]

private theorem ft14_jetTrunc_eq_iff_sub_zero (h_hom : T_6_jet_trunc_ring_hom)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M f = jetTrunc M g ↔ jetTrunc M (fun ε => f ε - g ε) = 0 := by
  rw [ft14_jetTrunc_sub h_hom M hf hg, sub_eq_zero]

private theorem ft14_analyticAt_pow (n : ℕ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ n) 0 := by
  induction n with
  | zero =>
    simpa only [pow_zero] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0)
  | succ k ih =>
    have h : (fun ε : ℂ => ε ^ (k + 1)) = (fun ε : ℂ => ε ^ k) * id := by
      funext ε
      exact pow_succ ε k
    rw [h]
    exact ih.mul analyticAt_id

private theorem ft14_eventually_slice_analytic {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ × E → ℂ} {u0 : E} (hF : AnalyticAt ℂ F ((0 : ℂ), u0)) :
    ∀ᶠ u in 𝓝 u0, AnalyticAt ℂ (fun ε : ℂ => F (ε, u)) 0 := by
  have hcont : Tendsto (fun u : E => ((0 : ℂ), u)) (𝓝 u0) (𝓝 ((0 : ℂ), u0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hcont.eventually hF.eventually_analyticAt] with u hu
  exact AnalyticAt.comp (g := F) (f := fun ε : ℂ => ((ε, u) : ℂ × E)) (x := (0 : ℂ))
    hu (analyticAt_id.prod analyticAt_const)

private theorem ft14_dirDeriv_analytic
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (F : ℂ × MPt × K5Dir → ℂ) (p0 : ℂ × MPt × K5Dir)
    (hF : AnalyticAt ℂ F p0) (w : K5Dir) :
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => fderiv ℂ (fun q' => F (p.1, p.2.1, q')) p.2.2 w) p0 := by
  obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhds_iff.1 hF.eventually_analyticAt
  have hFd : DifferentiableOn ℂ F (ball p0 δ) :=
    fun p hp => (hU hp).differentiableAt.differentiableWithinAt
  let Le : K5Dir →L[ℂ] ℂ × MPt × K5Dir :=
    (0 : K5Dir →L[ℂ] ℂ).prod ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir))
  have hpart : DifferentiableOn ℂ
      (fun p : ℂ × MPt × K5Dir => fderiv ℂ (fun q' => F (p.1, p.2.1, q')) p.2.2 w)
      (ball p0 δ) := by
    refine (h_part (ℂ × MPt × K5Dir) (ball p0 δ) F (Le w)
      isOpen_ball hFd).congr fun p hp => ?_
    have h1 : HasFDerivAt (fun q' : K5Dir => ((p.1, p.2.1, q') : ℂ × MPt × K5Dir)) Le p.2.2 :=
      (hasFDerivAt_const p.1 p.2.2).prodMk
        ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2))
    have h2 : HasFDerivAt (fun q' : K5Dir => F (p.1, p.2.1, q')) ((fderiv ℂ F p).comp Le) p.2.2 :=
      (hFd.differentiableAt (isOpen_ball.mem_nhds hp)).hasFDerivAt.comp p.2.2 h1
    rw [h2.fderiv, ContinuousLinearMap.comp_apply]
  exact h_osg (ℂ × MPt × K5Dir) (ball p0 δ) _ isOpen_ball hpart p0 (mem_ball_self hδ)

private theorem ft14_k5Jet1_analytic
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (g : ℂ → MPt → K5Dir → ℂ) (p0 : ℂ × MPt × K5Dir)
    (hG : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2) p0) :
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => k5Jet1 (g p.1 p.2.1) p.2.2) p0 := by
  have hqAll : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => p.2.2) p0 :=
    AnalyticAt.comp (g := fun u : MPt × K5Dir => u.2) (f := fun p : ℂ × MPt × K5Dir => p.2)
      analyticAt_snd analyticAt_snd
  have hq0 : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => p.2.2 0) p0 :=
    AnalyticAt.comp (g := fun d : K5Dir => d 0) (f := fun p : ℂ × MPt × K5Dir => p.2.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt p0.2.2) hqAll
  have hq1 : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => p.2.2 1) p0 :=
    AnalyticAt.comp (g := fun d : K5Dir => d 1) (f := fun p : ℂ × MPt × K5Dir => p.2.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt p0.2.2) hqAll
  have hd0 := ft14_dirDeriv_analytic h_osg h_part (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
    p0 hG (Pi.single 0 1)
  have hd1 := ft14_dirDeriv_analytic h_osg h_part (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
    p0 hG (Pi.single 1 1)
  refine analyticAt_pi_iff.2 fun m => ?_
  fin_cases m
  · exact hG.sub (hq0.mul hd0)
  · exact hd0
  · exact hq0
  · exact hd1.neg
  · exact hq1

set_option maxHeartbeats 800000 in
private theorem ft14_holo_implicit_unique {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [CompleteSpace Q] {ι : Type} [Fintype ι] (G : Q × (ι → ℂ) → ι → ℂ) (q0 : Q)
    (s0 : ι → ℂ) (hG : AnalyticAt ℂ G (q0, s0)) (h0 : G (q0, s0) = 0)
    (e : (ι → ℂ) ≃L[ℂ] (ι → ℂ))
    (he : (fderiv ℂ G (q0, s0)).comp (ContinuousLinearMap.inr ℂ Q (ι → ℂ)) =
      (e : (ι → ℂ) →L[ℂ] (ι → ℂ))) :
    ∃ (σ : Q → ι → ℂ) (r ρ : ℝ), 0 < r ∧ 0 < ρ ∧ σ q0 = s0 ∧ AnalyticAt ℂ σ q0 ∧
      (∀ q ∈ ball q0 r, σ q ∈ ball s0 ρ ∧ G (q, σ q) = 0) ∧
      (∀ q ∈ ball q0 r, ∀ s ∈ ball s0 ρ, G (q, s) = 0 → s = σ q) := by
  obtain ⟨D, hDdef⟩ : ∃ D : Q × (ι → ℂ) →L[ℂ] (ι → ℂ), D = fderiv ℂ G (q0, s0) := ⟨_, rfl⟩
  have hD : HasFDerivAt G D (q0, s0) := by
    rw [hDdef]
    exact hG.differentiableAt.hasFDerivAt
  have hsplit : ∀ (u : Q) (v : ι → ℂ), D (u, v) - D (u, 0) = e v := by
    intro u v
    rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero, hDdef]
    exact congrArg (fun L : (ι → ℂ) →L[ℂ] (ι → ℂ) => L v) he
  let Ψ' : Q × (ι → ℂ) →L[ℂ] Q × (ι → ℂ) := (ContinuousLinearMap.fst ℂ Q (ι → ℂ)).prod D
  let Φ' : Q × (ι → ℂ) →L[ℂ] Q × (ι → ℂ) := (ContinuousLinearMap.fst ℂ Q (ι → ℂ)).prod
    ((e.symm : (ι → ℂ) →L[ℂ] (ι → ℂ)).comp (ContinuousLinearMap.snd ℂ Q (ι → ℂ) -
      D.comp ((ContinuousLinearMap.inl ℂ Q (ι → ℂ)).comp (ContinuousLinearMap.fst ℂ Q (ι → ℂ)))))
  have h1 : Function.LeftInverse Φ' Ψ' := by
    rintro ⟨u, v⟩
    show ((u, e.symm (D (u, v) - D (u, 0))) : Q × (ι → ℂ)) = (u, v)
    rw [hsplit u v, e.symm_apply_apply]
  have h2 : Function.RightInverse Φ' Ψ' := by
    rintro ⟨u, w⟩
    show ((u, D (u, e.symm (w - D (u, 0)))) : Q × (ι → ℂ)) = (u, w)
    have h := hsplit u (e.symm (w - D (u, 0)))
    rw [e.apply_symm_apply, sub_left_inj] at h
    rw [h]
  let f' : (Q × (ι → ℂ)) ≃L[ℂ] (Q × (ι → ℂ)) := ContinuousLinearEquiv.equivOfInverse Ψ' Φ' h1 h2
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Q × (ι → ℂ) → Q × (ι → ℂ), Ψ = fun p => (p.1, G p) := ⟨_, rfl⟩
  have hf' : HasFDerivAt Ψ (f' : (Q × (ι → ℂ)) →L[ℂ] (Q × (ι → ℂ))) (q0, s0) := by
    rw [hΨdef]
    exact hasFDerivAt_fst.prodMk hD
  have hΨa : AnalyticAt ℂ Ψ (q0, s0) := by
    rw [hΨdef]
    exact analyticAt_fst.prod hG
  have hfd : fderiv ℂ Ψ (q0, s0) = (f' : (Q × (ι → ℂ)) →L[ℂ] (Q × (ι → ℂ))) := hf'.fderiv
  have hstrict : HasStrictFDerivAt Ψ (f' : (Q × (ι → ℂ)) →L[ℂ] (Q × (ι → ℂ))) (q0, s0) := by
    rw [← hfd]
    exact hΨa.hasStrictFDerivAt
  have hpt : Ψ (q0, s0) = (q0, 0) := by
    rw [hΨdef]
    show ((q0, G (q0, s0)) : Q × (ι → ℂ)) = (q0, 0)
    rw [h0]
  have hsymm : AnalyticAt ℂ (hstrict.toOpenPartialHomeomorph Ψ).symm (q0, 0) := by
    rw [← hpt]
    exact (hstrict.toOpenPartialHomeomorph Ψ).analyticAt_symm' (i := f')
      hstrict.mem_toOpenPartialHomeomorph_source hΨa hfd
  have hφ0 : (hstrict.toOpenPartialHomeomorph Ψ).symm (q0, 0) = (q0, s0) := by
    rw [← hpt]
    exact hstrict.localInverse_apply_image
  have hright : ∀ᶠ y in 𝓝 ((q0, 0) : Q × (ι → ℂ)),
      Ψ ((hstrict.toOpenPartialHomeomorph Ψ).symm y) = y := by
    rw [← hpt]
    exact hstrict.eventually_right_inverse
  have hleft : ∀ᶠ x in 𝓝 (q0, s0),
      (hstrict.toOpenPartialHomeomorph Ψ).symm (Ψ x) = x :=
    hstrict.eventually_left_inverse
  have hlim : Tendsto (fun q : Q => ((q, 0) : Q × (ι → ℂ))) (𝓝 q0) (𝓝 ((q0, 0) : Q × (ι → ℂ))) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hin : AnalyticAt ℂ (fun q : Q => (hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)) q0 :=
    AnalyticAt.comp (g := (hstrict.toOpenPartialHomeomorph Ψ).symm)
      (f := fun q : Q => ((q, 0) : Q × (ι → ℂ))) (x := q0) hsymm
      (analyticAt_id.prod analyticAt_const)
  have hσ0 : ((hstrict.toOpenPartialHomeomorph Ψ).symm (q0, 0)).2 = s0 := by rw [hφ0]
  have hσA : AnalyticAt ℂ (fun q : Q => ((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)).2) q0 :=
    AnalyticAt.comp (g := fun p : Q × (ι → ℂ) => p.2)
      (f := fun q : Q => (hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)) (x := q0)
      analyticAt_snd hin
  have hσG : ∀ᶠ q in 𝓝 q0, G (q, ((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)).2) = 0 := by
    filter_upwards [hlim.eventually hright] with q hq
    have hp : (((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)).1,
        G ((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0))) = (q, 0) :=
      (congrFun hΨdef ((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0))).symm.trans hq
    have hq' : ((q, ((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)).2) : Q × (ι → ℂ)) =
        (hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0) :=
      Prod.ext (congrArg Prod.fst hp).symm rfl
    show G (q, ((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)).2) = 0
    rw [hq']
    exact congrArg Prod.snd hp
  obtain ⟨ρ, hρ, hleft_ball⟩ := Metric.mem_nhds_iff.1 hleft
  have hσmem : ∀ᶠ q in 𝓝 q0,
      ((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)).2 ∈ ball s0 ρ := by
    have hball : ball s0 ρ ∈ 𝓝 (((hstrict.toOpenPartialHomeomorph Ψ).symm (q0, 0)).2) := by
      rw [hσ0]
      exact ball_mem_nhds s0 hρ
    exact hσA.continuousAt.eventually hball
  obtain ⟨r0, hr0, hrsub⟩ := Metric.mem_nhds_iff.1 (hσmem.and hσG)
  refine ⟨fun q => ((hstrict.toOpenPartialHomeomorph Ψ).symm (q, 0)).2,
    min r0 ρ, ρ, lt_min hr0 hρ, hρ, hσ0, hσA, ?_, ?_⟩
  · intro q hq
    exact hrsub (ball_subset_ball (min_le_left r0 ρ) hq)
  · intro q hq s hs hGs
    have hqs : ((q, s) : Q × (ι → ℂ)) ∈ ball (q0, s0) ρ := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (mem_ball.1 (ball_subset_ball (min_le_right r0 ρ) hq)) (mem_ball.1 hs)
    have hlinv : (hstrict.toOpenPartialHomeomorph Ψ).symm (Ψ (q, s)) = (q, s) := hleft_ball hqs
    have hΨqs : Ψ (q, s) = (q, 0) := (congrFun hΨdef (q, s)).trans (Prod.ext rfl hGs)
    rw [hΨqs] at hlinv
    exact (congrArg Prod.snd hlinv).symm

private theorem ft14_minZero_eq {ι : Type} [Fintype ι] {F : (ι → ℂ) → ι → ℂ} {s : ι → ℂ} {ρ : ℝ}
    (hFs : F s = 0) (hs : ‖s‖ < ρ)
    (huniq : ∀ s' ∈ ball (0 : ι → ℂ) ρ, F s' = 0 → s' = s) :
    ft14MinZero F = s := by
  have hmin : ft14IsMinZero F s := by
    refine ⟨hFs, fun s' hFs' => ?_⟩
    by_cases hlt : ‖s'‖ < ρ
    · rw [huniq s' (mem_ball_zero_iff.2 hlt) hFs']
    · linarith
  have hsel : ft14IsMinZero F (ft14MinZero F) :=
    Classical.epsilon_spec (p := ft14IsMinZero F) ⟨s, hmin⟩
  have hlt : ‖ft14MinZero F‖ < ρ := lt_of_le_of_lt (hsel.2 s hFs) hs
  exact huniq (ft14MinZero F) (mem_ball_zero_iff.2 hlt) hsel.1

private def ft14tFlatIncidence (i : K5Chart) (q : K5Dir) (x : MPt) : Fin 3 → ℂ :=
  ![k5Jet1 (ft2FlatScalar i x) q 0, k5Jet1 (ft2FlatScalar i x) q 1,
    k5Jet1 (ft2FlatScalar i x) q 3]

private def ft14tFlatJacobian (q : K5Dir) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, q 1; 0, 1, 0; 0, 0, -1]

private theorem ft14t_flat_incidence_shift (i : K5Chart) (q : K5Dir) (x : MPt) (s : Fin 3 → ℂ) :
    ft14tFlatIncidence i q (ft14tFlatShift i x s) =
      ft14tFlatIncidence i q x + ft14tFlatJacobian q *ᵥ s := by
  obtain ⟨i1, i2⟩ := i
  funext m
  fin_cases m <;> cases i1 <;> cases i2 <;>
    simp [ft14tFlatIncidence, ft14tFlatShift, ft14tFlatJacobian, ft14t_flat_jet', dotProduct,
      Fin.sum_univ_three, p1Hat, p1Other] <;> ring

private theorem ft14_flatShift_zero (i : K5Chart) (x : MPt) :
    ft14tFlatShift i x 0 = x := by
  simp [ft14tFlatShift]

private theorem ft14_flatIncidence_zero (i : K5Chart) (q : K5Dir) :
    ft14tFlatIncidence i q 0 = 0 := by
  have h0 : ft2FlatScalar i 0 = fun _ => (0 : ℂ) := by
    funext q'
    simp [ft2FlatScalar]
  funext m
  fin_cases m <;> simp [ft14tFlatIncidence, h0, k5Jet1]

private theorem ft14_flatBase_incidence (i : K5Chart) (z : P9Pt) :
    ft14tFlatIncidence i ![z 2, z 4] (ft14FlatBase i z) = ![z 0, z 1, z 3] := by
  unfold ft14FlatBase
  rw [ft14t_flat_incidence_shift, ft14_flatIncidence_zero, zero_add]
  funext m
  fin_cases m
  · simp [ft14tFlatJacobian]; ring
  · simp [ft14tFlatJacobian]
  · simp [ft14tFlatJacobian]

private def ft14JacCLM (q : K5Dir) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun m : Fin 3 =>
    match m with
    | ⟨0, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0 +
        q 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2
    | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1
    | ⟨2, _⟩ => -(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2)

private theorem ft14_jac_apply (q : K5Dir) (s : Fin 3 → ℂ) :
    ft14JacCLM q s = ft14tFlatJacobian q *ᵥ s := by
  funext m
  fin_cases m <;> simp [ft14JacCLM, ft14tFlatJacobian, dotProduct, Fin.sum_univ_three]

private theorem ft14_jac_invol (q : K5Dir) :
    Function.LeftInverse (ft14JacCLM q) (ft14JacCLM q) := by
  intro s
  funext m
  fin_cases m <;> simp [ft14JacCLM]

private def ft14JacCLE (q : K5Dir) : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (ft14JacCLM q) (ft14JacCLM q)
    (ft14_jac_invol q) (ft14_jac_invol q)

private theorem ft14_incidence_of_residual_zero (f : MPt → K5Dir → ℂ) (i : K5Chart) (z : P9Pt)
    (s : Fin 3 → ℂ) (h : ft14IncidenceResidual f i z s = 0) :
    ∀ m : Fin 5, k5Jet1 (f (ft14tFlatShift i (ft14FlatBase i z) s)) ![z 2, z 4] m = z m := by
  intro m
  fin_cases m
  · exact sub_eq_zero.1 (congrFun h 0)
  · exact sub_eq_zero.1 (congrFun h 1)
  · exact (ft14t_jet1_trivial _ _).1
  · exact sub_eq_zero.1 (congrFun h 2)
  · exact (ft14t_jet1_trivial _ _).2

private theorem ft14_flatShift_analytic (i : K5Chart) (x0 : MPt) (s0 : Fin 3 → ℂ) :
    AnalyticAt ℂ (fun p : MPt × (Fin 3 → ℂ) => ft14tFlatShift i p.1 p.2) (x0, s0) := by
  have h0 : AnalyticAt ℂ (fun p : MPt × (Fin 3 → ℂ) => p.2 0) (x0, s0) :=
    AnalyticAt.comp (g := fun s : Fin 3 → ℂ => s 0) (f := fun p : MPt × (Fin 3 → ℂ) => p.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).analyticAt s0)
      analyticAt_snd
  have h1 : AnalyticAt ℂ (fun p : MPt × (Fin 3 → ℂ) => p.2 1) (x0, s0) :=
    AnalyticAt.comp (g := fun s : Fin 3 → ℂ => s 1) (f := fun p : MPt × (Fin 3 → ℂ) => p.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1).analyticAt s0)
      analyticAt_snd
  have h2 : AnalyticAt ℂ (fun p : MPt × (Fin 3 → ℂ) => p.2 2) (x0, s0) :=
    AnalyticAt.comp (g := fun s : Fin 3 → ℂ => s 2) (f := fun p : MPt × (Fin 3 → ℂ) => p.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).analyticAt s0)
      analyticAt_snd
  exact ((analyticAt_fst.add (h0.smul analyticAt_const)).add
    (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

private theorem ft14_flatBase_analytic (i : K5Chart) (z0 : P9Pt) :
    AnalyticAt ℂ (ft14FlatBase i) z0 := by
  have hcoord : AnalyticAt ℂ (fun z : P9Pt => (![z 0 + z 4 * z 3, z 1, -z 3] : Fin 3 → ℂ)) z0 := by
    refine analyticAt_pi_iff.2 fun m => ?_
    have hp : ∀ k : Fin 5, AnalyticAt ℂ (fun z : P9Pt => z k) z0 :=
      fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt z0
    fin_cases m
    · exact (hp 0).add ((hp 4).mul (hp 3))
    · exact hp 1
    · exact (hp 3).neg
  exact AnalyticAt.comp (g := fun p : MPt × (Fin 3 → ℂ) => ft14tFlatShift i p.1 p.2)
    (f := fun z : P9Pt => ((0 : MPt), (![z 0 + z 4 * z 3, z 1, -z 3] : Fin 3 → ℂ))) (x := z0)
    (ft14_flatShift_analytic i 0 _) (analyticAt_const.prod hcoord)

private theorem ft14_incidenceResidual_analytic
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (g : ℂ → MPt → K5Dir → ℂ) (i : K5Chart) (z0 : P9Pt)
    (hG : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
      ((0 : ℂ), ft14FlatBase i z0, ![z0 2, z0 4])) :
    AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) =>
      ft14IncidenceResidual (g p.1.1) i p.1.2 p.2) (((0 : ℂ), z0), 0) := by
  let ψ : (ℂ × P9Pt) × (Fin 3 → ℂ) → ℂ × MPt × K5Dir :=
    fun p => (p.1.1, ft14tFlatShift i (ft14FlatBase i p.1.2) p.2, ![p.1.2 2, p.1.2 4])
  have hψ0 : ψ (((0 : ℂ), z0), 0) = ((0 : ℂ), ft14FlatBase i z0, ![z0 2, z0 4]) := by
    show ((0 : ℂ), ft14tFlatShift i (ft14FlatBase i z0) 0, ![z0 2, z0 4]) = _
    rw [ft14_flatShift_zero]
  have hε : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => p.1.1) (((0 : ℂ), z0), 0) :=
    AnalyticAt.comp (g := fun q : ℂ × P9Pt => q.1)
      (f := fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => p.1) analyticAt_fst analyticAt_fst
  have hzAll : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => p.1.2) (((0 : ℂ), z0), 0) :=
    AnalyticAt.comp (g := fun q : ℂ × P9Pt => q.2)
      (f := fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => p.1) analyticAt_snd analyticAt_fst
  have hz : ∀ k : Fin 5, AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => p.1.2 k)
      (((0 : ℂ), z0), 0) := fun k =>
    AnalyticAt.comp (g := fun z : P9Pt => z k)
      (f := fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => p.1.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt z0) hzAll
  have hbase : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => ft14FlatBase i p.1.2)
      (((0 : ℂ), z0), 0) :=
    AnalyticAt.comp (g := ft14FlatBase i) (f := fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => p.1.2)
      (ft14_flatBase_analytic i z0) hzAll
  have hx : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) =>
      ft14tFlatShift i (ft14FlatBase i p.1.2) p.2) (((0 : ℂ), z0), 0) :=
    AnalyticAt.comp (g := fun u : MPt × (Fin 3 → ℂ) => ft14tFlatShift i u.1 u.2)
      (f := fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => (ft14FlatBase i p.1.2, p.2))
      (ft14_flatShift_analytic i (ft14FlatBase i z0) 0) (hbase.prod analyticAt_snd)
  have hq : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) => (![p.1.2 2, p.1.2 4] : K5Dir))
      (((0 : ℂ), z0), 0) := by
    refine analyticAt_pi_iff.2 fun a => ?_
    fin_cases a
    · exact hz 2
    · exact hz 4
  have hψ : AnalyticAt ℂ ψ (((0 : ℂ), z0), 0) := hε.prod (hx.prod hq)
  have hJet : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 3 → ℂ) =>
      k5Jet1 (g p.1.1 (ft14tFlatShift i (ft14FlatBase i p.1.2) p.2)) ![p.1.2 2, p.1.2 4])
      (((0 : ℂ), z0), 0) :=
    AnalyticAt.comp_of_eq (g := fun u : ℂ × MPt × K5Dir => k5Jet1 (g u.1 u.2.1) u.2.2)
      (f := ψ) (ft14_k5Jet1_analytic h_osg h_part g _ hG) hψ hψ0
  refine analyticAt_pi_iff.2 fun m => ?_
  fin_cases m
  · exact (analyticAt_pi_iff.1 hJet 0).sub (hz 0)
  · exact (analyticAt_pi_iff.1 hJet 1).sub (hz 1)
  · exact (analyticAt_pi_iff.1 hJet 3).sub (hz 3)

set_option maxHeartbeats 800000 in
private theorem ft14_initPoint_analytic_and_incidence_proof
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (g : ℂ → MPt → K5Dir → ℂ) (i : K5Chart) (z0 : P9Pt)
    (hG : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
      ((0 : ℂ), ft14FlatBase i z0, ![z0 2, z0 4]))
    (hflat : ∀ᶠ x in 𝓝 (ft14FlatBase i z0), ∀ q : K5Dir, g 0 x q = ft2FlatScalar i x q) :
    ft14InitPoint (g 0) i z0 = ft14FlatBase i z0 ∧
    AnalyticAt ℂ (fun p : ℂ × P9Pt => ft14InitPoint (g p.1) i p.2) ((0 : ℂ), z0) ∧
    (∀ᶠ p in 𝓝 ((0 : ℂ), z0), ∀ m : Fin 5,
      k5Jet1 (g p.1 (ft14InitPoint (g p.1) i p.2)) ![p.2 2, p.2 4] m = p.2 m) ∧
    ∀ M : ℕ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (g ε (ft14InitPoint (g ε) i z0)) ![z0 2, z0 4] m) =
        jetTrunc M (fun _ => z0 m) := by
  let G : (ℂ × P9Pt) × (Fin 3 → ℂ) → Fin 3 → ℂ :=
    fun p => ft14IncidenceResidual (g p.1.1) i p.1.2 p.2
  have hGa : AnalyticAt ℂ G (((0 : ℂ), z0), 0) :=
    ft14_incidenceResidual_analytic h_osg h_part g i z0 hG
  have hshift_cont : ContinuousAt (ft14tFlatShift i (ft14FlatBase i z0)) 0 :=
    (AnalyticAt.comp (g := fun u : MPt × (Fin 3 → ℂ) => ft14tFlatShift i u.1 u.2)
      (f := fun s : Fin 3 → ℂ => (ft14FlatBase i z0, s)) (x := 0)
      (ft14_flatShift_analytic i (ft14FlatBase i z0) 0)
      (analyticAt_const.prod analyticAt_id)).continuousAt
  have hflat_s : ∀ᶠ s in 𝓝 (0 : Fin 3 → ℂ), ∀ q : K5Dir,
      g 0 (ft14tFlatShift i (ft14FlatBase i z0) s) q =
        ft2FlatScalar i (ft14tFlatShift i (ft14FlatBase i z0) s) q := by
    have htend : Tendsto (ft14tFlatShift i (ft14FlatBase i z0)) (𝓝 0) (𝓝 (ft14FlatBase i z0)) := by
      simpa [ft14_flatShift_zero] using hshift_cont.tendsto
    exact htend.eventually hflat
  have hG_eq : (fun s : Fin 3 → ℂ => G (((0 : ℂ), z0), s)) =ᶠ[𝓝 (0 : Fin 3 → ℂ)]
      fun s => ft14JacCLM ![z0 2, z0 4] s := by
    filter_upwards [hflat_s] with s hs
    have hfun : g 0 (ft14tFlatShift i (ft14FlatBase i z0) s) =
        ft2FlatScalar i (ft14tFlatShift i (ft14FlatBase i z0) s) := funext hs
    have hsub : G (((0 : ℂ), z0), s) =
        ft14tFlatIncidence i ![z0 2, z0 4] (ft14tFlatShift i (ft14FlatBase i z0) s) -
          ![z0 0, z0 1, z0 3] := by
      show ft14IncidenceResidual (g 0) i z0 s = _
      unfold ft14IncidenceResidual
      rw [hfun]
      funext m
      fin_cases m <;> rfl
    rw [hsub, ft14t_flat_incidence_shift, ft14_flatBase_incidence, add_sub_cancel_left,
      ← ft14_jac_apply]
  have hG0 : G (((0 : ℂ), z0), 0) = 0 := by
    rw [hG_eq.eq_of_nhds, map_zero]
  have hGe : (fderiv ℂ G (((0 : ℂ), z0), 0)).comp
      (ContinuousLinearMap.inr ℂ (ℂ × P9Pt) (Fin 3 → ℂ)) =
      (ft14JacCLE ![z0 2, z0 4] : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) := by
    have hd1 : HasFDerivAt (fun s : Fin 3 → ℂ => G (((0 : ℂ), z0), s))
        ((fderiv ℂ G (((0 : ℂ), z0), 0)).comp
          (ContinuousLinearMap.inr ℂ (ℂ × P9Pt) (Fin 3 → ℂ))) 0 :=
      hGa.differentiableAt.hasFDerivAt.comp (0 : Fin 3 → ℂ)
        (hasFDerivAt_prodMk_right ((0 : ℂ), z0) (0 : Fin 3 → ℂ))
    have hd2 : HasFDerivAt (fun s : Fin 3 → ℂ => G (((0 : ℂ), z0), s))
        (ft14JacCLM ![z0 2, z0 4]) 0 :=
      (ft14JacCLM ![z0 2, z0 4]).hasFDerivAt.congr_of_eventuallyEq hG_eq
    exact hd1.unique hd2
  obtain ⟨σ, r, _, hr, -, hσ0, hσA, hσsol, hσuniq⟩ :=
    ft14_holo_implicit_unique G ((0 : ℂ), z0) 0 hGa hG0 (ft14JacCLE ![z0 2, z0 4]) hGe
  have hmin_eq : ∀ p ∈ ball ((0 : ℂ), z0) r,
      ft14MinZero (ft14IncidenceResidual (g p.1) i p.2) = σ p := fun p hp =>
    ft14_minZero_eq (hσsol p hp).2 (mem_ball_zero_iff.1 (hσsol p hp).1) (hσuniq p hp)
  have hinc_ball : ∀ p ∈ ball ((0 : ℂ), z0) r, ∀ m : Fin 5,
      k5Jet1 (g p.1 (ft14InitPoint (g p.1) i p.2)) ![p.2 2, p.2 4] m = p.2 m := by
    intro p hp
    have hres : ft14IncidenceResidual (g p.1) i p.2
        (ft14MinZero (ft14IncidenceResidual (g p.1) i p.2)) = 0 := by
      rw [hmin_eq p hp]
      exact (hσsol p hp).2
    exact ft14_incidence_of_residual_zero (g p.1) i p.2 _ hres
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ft14tFlatShift i (ft14FlatBase i z0) (ft14MinZero (ft14IncidenceResidual (g 0) i z0)) =
      ft14FlatBase i z0
    rw [hmin_eq ((0 : ℂ), z0) (mem_ball_self hr), hσ0, ft14_flatShift_zero]
  · have hAσ : AnalyticAt ℂ (fun p : ℂ × P9Pt => ft14tFlatShift i (ft14FlatBase i p.2) (σ p))
        ((0 : ℂ), z0) := by
      have hb : AnalyticAt ℂ (fun p : ℂ × P9Pt => ft14FlatBase i p.2) ((0 : ℂ), z0) :=
        AnalyticAt.comp (g := ft14FlatBase i) (f := fun p : ℂ × P9Pt => p.2)
          (ft14_flatBase_analytic i z0) analyticAt_snd
      exact AnalyticAt.comp_of_eq
        (g := fun u : MPt × (Fin 3 → ℂ) => ft14tFlatShift i u.1 u.2)
        (f := fun p : ℂ × P9Pt => (ft14FlatBase i p.2, σ p))
        (ft14_flatShift_analytic i (ft14FlatBase i z0) 0) (hb.prod hσA)
        (Prod.ext rfl hσ0)
    refine hAσ.congr ?_
    filter_upwards [ball_mem_nhds ((0 : ℂ), z0) hr] with p hp
    show ft14tFlatShift i (ft14FlatBase i p.2) (σ p) =
      ft14tFlatShift i (ft14FlatBase i p.2) (ft14MinZero (ft14IncidenceResidual (g p.1) i p.2))
    rw [hmin_eq p hp]
  · filter_upwards [ball_mem_nhds ((0 : ℂ), z0) hr] with p hp
    exact hinc_ball p hp
  · intro M m
    have hev : (fun ε => k5Jet1 (g ε (ft14InitPoint (g ε) i z0)) ![z0 2, z0 4] m) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => z0 m := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ε hε
      have hp : ((ε, z0) : ℂ × P9Pt) ∈ ball ((0 : ℂ), z0) r := by
        rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact mem_ball.1 hε
      exact hinc_ball (ε, z0) hp m
    exact ft14_jetTrunc_congr M hev

private theorem ft14_flatScalar_eq_clm (i : K5Chart) (q : K5Dir) :
    (fun y : MPt => ft2FlatScalar i y q) = ⇑(ft2ScalarCLM i q) := by
  funext y
  simp [ft2ScalarCLM, ft2FlatScalar]

private theorem ft14_flatScalar_fderiv_proof (i : K5Chart) (g0 : MPt → K5Dir → ℂ) (c : MPt)
    {r0 : ℝ} (hflat : ∀ y ∈ ball c r0, ∀ q : K5Dir, g0 y q = ft2FlatScalar i y q)
    (q : K5Dir) {y : MPt} (hy : y ∈ ball c r0) :
    fderiv ℂ (fun y' => g0 y' q) y = fderiv ℂ (fun y' => ft2FlatScalar i y' q) c := by
  have hev : (fun y' => g0 y' q) =ᶠ[𝓝 y] fun y' => ft2ScalarCLM i q y' := by
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    rw [hflat y' hy' q]
    exact congrFun (ft14_flatScalar_eq_clm i q) y'
  have h1 : fderiv ℂ (fun y' => g0 y' q) y = ft2ScalarCLM i q := by
    rw [hev.fderiv_eq]
    exact (ft2ScalarCLM i q).hasFDerivAt.fderiv
  have h2 : fderiv ℂ (fun y' => ft2FlatScalar i y' q) c = ft2ScalarCLM i q := by
    rw [ft14_flatScalar_eq_clm i q]
    exact (ft2ScalarCLM i q).hasFDerivAt.fderiv
  exact h1.trans h2.symm

private theorem ft14_jetTrunc_comp
    (h_jvf : T_6_2_jet_vanishing_factor)
    (h_cong : T_6_jet_trunc_eq_iff_congruent)
    (M : ℕ) {ι : Type} [Fintype ι] (F : ℂ × (ι → ℂ) → ℂ)
    (u v : ℂ → ι → ℂ) (hF : AnalyticAt ℂ F ((0 : ℂ), v 0))
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) (h0 : u 0 = v 0)
    (hjet : ∀ k : ι, jetTrunc M (fun ε => u ε k) = jetTrunc M (fun ε => v ε k)) :
    jetTrunc M (fun ε => F (ε, u ε)) = jetTrunc M (fun ε => F (ε, v ε)) := by
  have hcongk : ∀ k : ι, ∃ qk : ℂ → ℂ, AnalyticAt ℂ qk 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), u ε k - v ε k = ε ^ (M + 1) * qk ε := by
    intro k
    obtain ⟨qk, hqk, heq⟩ := (h_cong M _ _
      (analyticAt_pi_iff.1 hu k) (analyticAt_pi_iff.1 hv k)).1 (hjet k)
    exact ⟨qk, hqk, heq⟩
  choose Q hQA hQeq using hcongk
  let Qv : ℂ → ι → ℂ := fun ε k => Q k ε
  have hQvA : AnalyticAt ℂ Qv 0 := analyticAt_pi_iff.2 hQA
  have hQveq : ∀ᶠ ε in 𝓝 (0 : ℂ), u ε = v ε + (ε ^ (M + 1)) • Qv ε := by
    have hall : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ k : ι, u ε k - v ε k = ε ^ (M + 1) * Q k ε :=
      Filter.eventually_all.2 hQeq
    filter_upwards [hall] with ε hε
    funext k
    show u ε k = v ε k + ε ^ (M + 1) * Q k ε
    rw [← hε k]
    ring
  let H : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) → ℂ := fun p =>
    F (p.2.1, (p.2.2.1 + v 0) + p.1 • (p.2.2.2 + Qv 0)) - F (p.2.1, p.2.2.1 + v 0)
  have hHA : AnalyticAt ℂ H ((0 : ℂ), ((0 : ℂ), (0 : ι → ℂ), (0 : ι → ℂ))) := by
    let p0 : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) := ((0 : ℂ), ((0 : ℂ), (0 : ι → ℂ), (0 : ι → ℂ)))
    have hζ : AnalyticAt ℂ (fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.1) p0 := analyticAt_fst
    have hε : AnalyticAt ℂ (fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.2.1) p0 :=
      AnalyticAt.comp (g := fun q : ℂ × (ι → ℂ) × (ι → ℂ) => q.1)
        (f := fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.2) analyticAt_fst analyticAt_snd
    have hab : AnalyticAt ℂ (fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.2.2) p0 :=
      AnalyticAt.comp (g := fun q : ℂ × (ι → ℂ) × (ι → ℂ) => q.2)
        (f := fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.2) analyticAt_snd analyticAt_snd
    have ha : AnalyticAt ℂ (fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.2.2.1) p0 :=
      AnalyticAt.comp (g := fun q : (ι → ℂ) × (ι → ℂ) => q.1)
        (f := fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.2.2) analyticAt_fst hab
    have hb : AnalyticAt ℂ (fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.2.2.2) p0 :=
      AnalyticAt.comp (g := fun q : (ι → ℂ) × (ι → ℂ) => q.2)
        (f := fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => p.2.2) analyticAt_snd hab
    have h1 : AnalyticAt ℂ
        (fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) =>
          F (p.2.1, (p.2.2.1 + v 0) + p.1 • (p.2.2.2 + Qv 0))) p0 :=
      AnalyticAt.comp_of_eq (g := F)
        (f := fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) =>
          (p.2.1, (p.2.2.1 + v 0) + p.1 • (p.2.2.2 + Qv 0)))
        hF (hε.prod ((ha.add analyticAt_const).add (hζ.smul (hb.add analyticAt_const))))
        (by simp [p0])
    have h2 : AnalyticAt ℂ
        (fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => F (p.2.1, p.2.2.1 + v 0)) p0 :=
      AnalyticAt.comp_of_eq (g := F)
        (f := fun p : ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) => (p.2.1, p.2.2.1 + v 0))
        hF (hε.prod (ha.add analyticAt_const)) (by simp [p0])
    exact h1.sub h2
  have hHjet : ∀ᶠ x in 𝓝 (((0 : ℂ), (0 : ι → ℂ), (0 : ι → ℂ)) : ℂ × (ι → ℂ) × (ι → ℂ)),
      jetTrunc 0 (fun ζ => H (ζ, x)) = 0 := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [ft14_jet0]
    have hH0 : H (0, x) = 0 := by
      show F (x.1, (x.2.1 + v 0) + (0 : ℂ) • (x.2.2 + Qv 0)) - F (x.1, x.2.1 + v 0) = 0
      simp
    rw [hH0, map_zero]
  obtain ⟨R, hRA, hReq⟩ := h_jvf 0 H hHA hHjet
  let γ : ℂ → ℂ × (ℂ × (ι → ℂ) × (ι → ℂ)) :=
    fun ε => (ε ^ (M + 1), (ε, v ε - v 0, Qv ε - Qv 0))
  have hγ0 : γ 0 = ((0 : ℂ), ((0 : ℂ), (0 : ι → ℂ), (0 : ι → ℂ))) := by simp [γ]
  have hγA : AnalyticAt ℂ γ 0 :=
    (ft14_analyticAt_pow (M + 1)).prod
      (analyticAt_id.prod ((hv.sub analyticAt_const).prod (hQvA.sub analyticAt_const)))
  have hγT : Tendsto γ (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), ((0 : ℂ), (0 : ι → ℂ), (0 : ι → ℂ)))) := by
    simpa only [hγ0] using hγA.continuousAt.tendsto
  have hcong : JetCongruent M (fun ε => F (ε, u ε)) (fun ε => F (ε, v ε)) := by
    refine ⟨fun ε => R (γ ε), AnalyticAt.comp_of_eq (g := R) (f := γ) hRA hγA hγ0, ?_⟩
    filter_upwards [hQveq, hγT.eventually hReq] with ε hεu hεR
    have hHγ : H (γ ε) = F (ε, u ε) - F (ε, v ε) := by
      show F (ε, (v ε - v 0 + v 0) + (ε ^ (M + 1)) • (Qv ε - Qv 0 + Qv 0)) -
        F (ε, v ε - v 0 + v 0) = F (ε, u ε) - F (ε, v ε)
      rw [sub_add_cancel, sub_add_cancel, ← hεu]
    rw [← hHγ, hεR]
    simp [γ]
  have hFuA : AnalyticAt ℂ (fun ε => F (ε, u ε)) 0 :=
    AnalyticAt.comp_of_eq (g := F) (f := fun ε : ℂ => ((ε, u ε) : ℂ × (ι → ℂ)))
      hF (analyticAt_id.prod hu) (Prod.ext rfl h0)
  have hFvA : AnalyticAt ℂ (fun ε => F (ε, v ε)) 0 :=
    AnalyticAt.comp (g := F) (f := fun ε : ℂ => ((ε, v ε) : ℂ × (ι → ℂ)))
      hF (analyticAt_id.prod hv)
  exact (h_cong M _ _ hFuA hFvA).2 hcong

private def ft14hInc4 (j : K5Chart) (g : ℂ → MPt → K5Dir → ℂ) (q : ℂ → K5Dir)
    (p : ℂ × MPt) : Fin 4 → ℂ :=
  ![k5Jet1 (g p.1 p.2) (q p.1) 0,
    k5Jet1 (g p.1 p.2) (q p.1) 1,
    k5Jet1 (g p.1 p.2) (q p.1) 3,
    p.2 (p1Other j.2, p1Other j.1)]

private def ft14hInc4CLM (j : K5Chart) (q0 : K5Dir) : MPt →L[ℂ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun m : Fin 4 =>
    match m with
    | ⟨0, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Hat j.2, p1Hat j.1) +
        q0 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Hat j.2, p1Other j.1)
    | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Other j.2, p1Hat j.1) +
        q0 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Other j.2, p1Other j.1)
    | ⟨2, _⟩ => -(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Hat j.2, p1Other j.1) +
        q0 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Other j.2, p1Other j.1))
    | ⟨3, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Other j.2, p1Other j.1)

private def ft14hInc4InvCLM (j : K5Chart) (q0 : K5Dir) : (Fin 4 → ℂ) →L[ℂ] MPt :=
  let p0 := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0
  let p1 := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1
  let p2 := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2
  let p3 := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3
  ContinuousLinearMap.pi fun idx : Index =>
    if idx = (p1Hat j.2, p1Hat j.1) then p0 + q0 1 • p2 + (q0 0 * q0 1) • p3
    else if idx = (p1Other j.2, p1Hat j.1) then p1 - q0 1 • p3
    else if idx = (p1Hat j.2, p1Other j.1) then -p2 - q0 0 • p3
    else p3

private theorem ft14h_inc4_leftInv (j : K5Chart) (q0 : K5Dir) :
    Function.LeftInverse (ft14hInc4InvCLM j q0) (ft14hInc4CLM j q0) := by
  intro x
  funext idx
  obtain ⟨α, β⟩ := idx
  rcases j with ⟨_ | _, _ | _⟩ <;> fin_cases α <;> fin_cases β <;>
    simp [ft14hInc4InvCLM, ft14hInc4CLM, p1Hat, p1Other] <;> ring

private theorem ft14h_inc4_rightInv (j : K5Chart) (q0 : K5Dir) :
    Function.RightInverse (ft14hInc4InvCLM j q0) (ft14hInc4CLM j q0) := by
  intro u
  funext m
  rcases j with ⟨_ | _, _ | _⟩ <;> fin_cases m <;>
    simp [ft14hInc4InvCLM, ft14hInc4CLM, p1Hat, p1Other] <;> ring

private def ft14hInc4CLE (j : K5Chart) (q0 : K5Dir) : MPt ≃L[ℂ] (Fin 4 → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (ft14hInc4CLM j q0) (ft14hInc4InvCLM j q0)
    (ft14h_inc4_leftInv j q0) (ft14h_inc4_rightInv j q0)

set_option maxHeartbeats 800000 in
private theorem ft14_incidence_jet_unique
    (h_jvf : T_6_2_jet_vanishing_factor)
    (h_cong : T_6_jet_trunc_eq_iff_congruent)
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (M : ℕ) (j : K5Chart)
    (g : ℂ → MPt → K5Dir → ℂ) (x1 x2 : ℂ → MPt) (q : ℂ → K5Dir)
    (hx0 : x1 0 = x2 0) (hx1 : AnalyticAt ℂ x1 0) (hx2 : AnalyticAt ℂ x2 0)
    (hq : AnalyticAt ℂ q 0)
    (hG : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2) ((0 : ℂ), x2 0, q 0))
    (hflat : ∀ᶠ x in 𝓝 (x2 0), ∀ d : K5Dir, g 0 x d = ft2FlatScalar j x d)
    (hinc : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (g ε (x1 ε)) (q ε) m) =
        jetTrunc M (fun ε => k5Jet1 (g ε (x2 ε)) (q ε) m))
    (hcoord4 : jetTrunc M (fun ε => x1 ε (p1Other j.2, p1Other j.1)) =
      jetTrunc M (fun ε => x2 ε (p1Other j.2, p1Other j.1))) :
    ∀ b : Index, jetTrunc M (fun ε => x1 ε b) = jetTrunc M (fun ε => x2 ε b) := by
  let H : ℂ × MPt → Fin 4 → ℂ := ft14hInc4 j g q
  have hJetA : AnalyticAt ℂ (fun p : ℂ × MPt => k5Jet1 (g p.1 p.2) (q p.1)) ((0 : ℂ), x2 0) :=
    AnalyticAt.comp (g := fun u : ℂ × MPt × K5Dir => k5Jet1 (g u.1 u.2.1) u.2.2)
      (f := fun p : ℂ × MPt => (p.1, p.2, q p.1))
      (ft14_k5Jet1_analytic h_osg h_part g ((0 : ℂ), x2 0, q 0) hG)
      (analyticAt_fst.prod (analyticAt_snd.prod
        (AnalyticAt.comp (g := q) (f := fun p : ℂ × MPt => p.1) hq analyticAt_fst)))
  have hHa : AnalyticAt ℂ H ((0 : ℂ), x2 0) := by
    refine analyticAt_pi_iff.2 fun m => ?_
    fin_cases m
    · exact analyticAt_pi_iff.1 hJetA 0
    · exact analyticAt_pi_iff.1 hJetA 1
    · exact analyticAt_pi_iff.1 hJetA 3
    · exact AnalyticAt.comp (g := fun x : MPt => x (p1Other j.2, p1Other j.1))
        (f := fun p : ℂ × MPt => p.2)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Other j.2, p1Other j.1)).analyticAt (x2 0))
        analyticAt_snd
  have hH_eq : (fun y : MPt => H ((0 : ℂ), y)) =ᶠ[𝓝 (x2 0)] fun y => ft14hInc4CLM j (q 0) y := by
    filter_upwards [hflat] with y hy
    have hfun : g 0 y = ft2FlatScalar j y := funext hy
    funext m
    fin_cases m <;> simp [H, ft14hInc4, hfun, ft14t_flat_jet', ft14hInc4CLM]
  obtain ⟨D, hDdef⟩ : ∃ D : ℂ × MPt →L[ℂ] (Fin 4 → ℂ), D = fderiv ℂ H ((0 : ℂ), x2 0) := ⟨_, rfl⟩
  have hD : HasFDerivAt H D ((0 : ℂ), x2 0) := by
    rw [hDdef]
    exact hHa.differentiableAt.hasFDerivAt
  let e : MPt ≃L[ℂ] (Fin 4 → ℂ) := ft14hInc4CLE j (q 0)
  have he : D.comp (ContinuousLinearMap.inr ℂ ℂ MPt) = (e : MPt →L[ℂ] (Fin 4 → ℂ)) := by
    have hd1 : HasFDerivAt (fun y : MPt => H ((0 : ℂ), y))
        (D.comp (ContinuousLinearMap.inr ℂ ℂ MPt)) (x2 0) :=
      hD.comp (x2 0) (hasFDerivAt_prodMk_right (0 : ℂ) (x2 0))
    have hd2 : HasFDerivAt (fun y : MPt => H ((0 : ℂ), y)) (ft14hInc4CLM j (q 0)) (x2 0) :=
      (ft14hInc4CLM j (q 0)).hasFDerivAt.congr_of_eventuallyEq hH_eq
    exact hd1.unique hd2
  have hsplit : ∀ (u : ℂ) (v : MPt), D (u, v) - D (u, 0) = e v := by
    intro u v
    rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
    exact congrArg (fun L : MPt →L[ℂ] (Fin 4 → ℂ) => L v) he
  let Ψ' : ℂ × MPt →L[ℂ] ℂ × (Fin 4 → ℂ) := (ContinuousLinearMap.fst ℂ ℂ MPt).prod D
  let Φ' : ℂ × (Fin 4 → ℂ) →L[ℂ] ℂ × MPt := (ContinuousLinearMap.fst ℂ ℂ (Fin 4 → ℂ)).prod
    ((e.symm : (Fin 4 → ℂ) →L[ℂ] MPt).comp (ContinuousLinearMap.snd ℂ ℂ (Fin 4 → ℂ) -
      D.comp ((ContinuousLinearMap.inl ℂ ℂ MPt).comp (ContinuousLinearMap.fst ℂ ℂ (Fin 4 → ℂ)))))
  have h1 : Function.LeftInverse Φ' Ψ' := by
    rintro ⟨u, v⟩
    show ((u, e.symm (D (u, v) - D (u, 0))) : ℂ × MPt) = (u, v)
    rw [hsplit u v, e.symm_apply_apply]
  have h2 : Function.RightInverse Φ' Ψ' := by
    rintro ⟨u, w⟩
    show ((u, D (u, e.symm (w - D (u, 0)))) : ℂ × (Fin 4 → ℂ)) = (u, w)
    have h := hsplit u (e.symm (w - D (u, 0)))
    rw [e.apply_symm_apply, sub_left_inj] at h
    rw [h]
  let f' : (ℂ × MPt) ≃L[ℂ] (ℂ × (Fin 4 → ℂ)) := ContinuousLinearEquiv.equivOfInverse Ψ' Φ' h1 h2
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℂ × MPt → ℂ × (Fin 4 → ℂ), Ψ = fun p => (p.1, H p) := ⟨_, rfl⟩
  have hf' : HasFDerivAt Ψ (f' : (ℂ × MPt) →L[ℂ] (ℂ × (Fin 4 → ℂ))) ((0 : ℂ), x2 0) := by
    rw [hΨdef]
    exact hasFDerivAt_fst.prodMk hD
  have hΨa : AnalyticAt ℂ Ψ ((0 : ℂ), x2 0) := by
    rw [hΨdef]
    exact analyticAt_fst.prod hHa
  have hfd : fderiv ℂ Ψ ((0 : ℂ), x2 0) = (f' : (ℂ × MPt) →L[ℂ] (ℂ × (Fin 4 → ℂ))) := hf'.fderiv
  have hstrict : HasStrictFDerivAt Ψ (f' : (ℂ × MPt) →L[ℂ] (ℂ × (Fin 4 → ℂ))) ((0 : ℂ), x2 0) := by
    rw [← hfd]
    exact hΨa.hasStrictFDerivAt
  let Φ : ℂ × (Fin 4 → ℂ) → ℂ × MPt := (hstrict.toOpenPartialHomeomorph Ψ).symm
  have hΦa : AnalyticAt ℂ Φ ((0 : ℂ), H ((0 : ℂ), x2 0)) := by
    have hpt : Ψ ((0 : ℂ), x2 0) = ((0 : ℂ), H ((0 : ℂ), x2 0)) := congrFun hΨdef ((0 : ℂ), x2 0)
    rw [← hpt]
    exact (hstrict.toOpenPartialHomeomorph Ψ).analyticAt_symm' (i := f')
      hstrict.mem_toOpenPartialHomeomorph_source hΨa hfd
  have hleft : ∀ᶠ p in 𝓝 ((0 : ℂ), x2 0), Φ (Ψ p) = p := hstrict.eventually_left_inverse
  let u1 : ℂ → Fin 4 → ℂ := fun ε => H (ε, x1 ε)
  let u2 : ℂ → Fin 4 → ℂ := fun ε => H (ε, x2 ε)
  have hu1A : AnalyticAt ℂ u1 0 :=
    AnalyticAt.comp_of_eq (g := H) (f := fun ε : ℂ => ((ε, x1 ε) : ℂ × MPt))
      hHa (analyticAt_id.prod hx1) (Prod.ext rfl hx0)
  have hu2A : AnalyticAt ℂ u2 0 :=
    AnalyticAt.comp (g := H) (f := fun ε : ℂ => ((ε, x2 ε) : ℂ × MPt))
      hHa (analyticAt_id.prod hx2)
  have hu0 : u1 0 = u2 0 := by
    show H (0, x1 0) = H (0, x2 0)
    rw [hx0]
  have huje : ∀ k : Fin 4, jetTrunc M (fun ε => u1 ε k) = jetTrunc M (fun ε => u2 ε k) := by
    intro k
    fin_cases k
    · exact hinc 0
    · exact hinc 1
    · exact hinc 3
    · exact hcoord4
  have hp1T : Tendsto (fun ε : ℂ => ((ε, x1 ε) : ℂ × MPt)) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), x2 0)) := by
    have h : Tendsto (fun ε : ℂ => ((ε, x1 ε) : ℂ × MPt)) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), x1 0)) :=
      (analyticAt_id.prod hx1).continuousAt.tendsto
    rwa [hx0] at h
  have hp2T : Tendsto (fun ε : ℂ => ((ε, x2 ε) : ℂ × MPt)) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), x2 0)) :=
    (analyticAt_id.prod hx2).continuousAt.tendsto
  intro b
  have hFbA : AnalyticAt ℂ (fun p : ℂ × (Fin 4 → ℂ) => (Φ p).2 b) ((0 : ℂ), u2 0) :=
    AnalyticAt.comp (g := fun x : MPt => x b) (f := fun p : ℂ × (Fin 4 → ℂ) => (Φ p).2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).analyticAt _)
      (AnalyticAt.comp (g := fun p : ℂ × MPt => p.2) (f := Φ) analyticAt_snd hΦa)
  have hev1 : (fun ε => (Φ (ε, u1 ε)).2 b) =ᶠ[𝓝 (0 : ℂ)] fun ε => x1 ε b := by
    filter_upwards [hp1T.eventually hleft] with ε hε
    have hΨε : Ψ (ε, x1 ε) = (ε, u1 ε) := congrFun hΨdef (ε, x1 ε)
    rw [hΨε] at hε
    exact congrArg (fun p : ℂ × MPt => p.2 b) hε
  have hev2 : (fun ε => (Φ (ε, u2 ε)).2 b) =ᶠ[𝓝 (0 : ℂ)] fun ε => x2 ε b := by
    filter_upwards [hp2T.eventually hleft] with ε hε
    have hΨε : Ψ (ε, x2 ε) = (ε, u2 ε) := congrFun hΨdef (ε, x2 ε)
    rw [hΨε] at hε
    exact congrArg (fun p : ℂ × MPt => p.2 b) hε
  rw [← ft14_jetTrunc_congr M hev1, ← ft14_jetTrunc_congr M hev2]
  exact ft14_jetTrunc_comp h_jvf h_cong M (fun p : ℂ × (Fin 4 → ℂ) => (Φ p).2 b)
    u1 u2 hFbA hu1A hu2A hu0 huje

private theorem ft14_hitTime_analytic_and_match (j : K5Chart) (x : ℂ → ℂ → MPt) (y : ℂ → MPt)
    (t0 : ℂ) (hx : AnalyticAt ℂ (fun p : ℂ × ℂ => x p.1 p.2) ((0 : ℂ), t0))
    (hy : AnalyticAt ℂ y 0)
    (h0 : x 0 t0 (p1Other j.2, p1Other j.1) = y 0 (p1Other j.2, p1Other j.1))
    (htrans : deriv (fun t => x 0 t (p1Other j.2, p1Other j.1)) t0 ≠ 0) :
    ft14HitTimeSel j (x 0) (y 0) t0 = t0 ∧
    AnalyticAt ℂ (fun ε => ft14HitTimeSel j (x ε) (y ε) t0) 0 ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      x ε (ft14HitTimeSel j (x ε) (y ε) t0) (p1Other j.2, p1Other j.1) =
        y ε (p1Other j.2, p1Other j.1)) ∧
    ∀ M : ℕ,
      jetTrunc M (fun ε => x ε (ft14HitTimeSel j (x ε) (y ε) t0) (p1Other j.2, p1Other j.1)) =
        jetTrunc M (fun ε => y ε (p1Other j.2, p1Other j.1)) := by
  let π4 : MPt →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (p1Other j.2, p1Other j.1)
  let G : ℂ × (Fin 1 → ℂ) → Fin 1 → ℂ := fun p => ft14HitTimeResidual j (x p.1) (y p.1) t0 p.2
  have hx4 : AnalyticAt ℂ (fun p : ℂ × ℂ => x p.1 p.2 (p1Other j.2, p1Other j.1)) ((0 : ℂ), t0) :=
    AnalyticAt.comp (g := fun u : MPt => π4 u) (f := fun p : ℂ × ℂ => x p.1 p.2)
      (π4.analyticAt (x 0 t0)) hx
  have hy4 : AnalyticAt ℂ (fun ε : ℂ => y ε (p1Other j.2, p1Other j.1)) 0 :=
    AnalyticAt.comp (g := fun u : MPt => π4 u) (f := y) (π4.analyticAt (y 0)) hy
  have hGa : AnalyticAt ℂ G ((0 : ℂ), 0) := by
    have hs0 : AnalyticAt ℂ (fun p : ℂ × (Fin 1 → ℂ) => p.2 0) ((0 : ℂ), 0) :=
      AnalyticAt.comp (g := fun s : Fin 1 → ℂ => s 0) (f := fun p : ℂ × (Fin 1 → ℂ) => p.2)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt 0) analyticAt_snd
    have hcomp : AnalyticAt ℂ
        (fun p : ℂ × (Fin 1 → ℂ) => x p.1 (t0 + p.2 0) (p1Other j.2, p1Other j.1))
        ((0 : ℂ), 0) :=
      AnalyticAt.comp_of_eq
        (g := fun q : ℂ × ℂ => x q.1 q.2 (p1Other j.2, p1Other j.1))
        (f := fun p : ℂ × (Fin 1 → ℂ) => (p.1, t0 + p.2 0))
        hx4 (analyticAt_fst.prod (analyticAt_const.add hs0)) (by simp)
    have hyG : AnalyticAt ℂ
        (fun p : ℂ × (Fin 1 → ℂ) => y p.1 (p1Other j.2, p1Other j.1)) ((0 : ℂ), 0) :=
      AnalyticAt.comp (g := fun ε : ℂ => y ε (p1Other j.2, p1Other j.1))
        (f := fun p : ℂ × (Fin 1 → ℂ) => p.1) hy4 analyticAt_fst
    exact analyticAt_pi_iff.2 fun _ => hcomp.sub hyG
  have hG0 : G ((0 : ℂ), 0) = 0 := by
    funext _
    show x 0 (t0 + 0) (p1Other j.2, p1Other j.1) - y 0 (p1Other j.2, p1Other j.1) = 0
    rw [add_zero, h0, sub_self]
  let c : ℂ := deriv (fun t => x 0 t (p1Other j.2, p1Other j.1)) t0
  let eL : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) := c • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)
  let eInv : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) := c⁻¹ • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)
  have heL : Function.LeftInverse eInv eL := by
    intro s
    funext k
    show c⁻¹ * (c * s k) = s k
    rw [← mul_assoc, inv_mul_cancel₀ htrans, one_mul]
  have heR : Function.RightInverse eInv eL := by
    intro s
    funext k
    show c * (c⁻¹ * s k) = s k
    rw [← mul_assoc, mul_inv_cancel₀ htrans, one_mul]
  let e : (Fin 1 → ℂ) ≃L[ℂ] (Fin 1 → ℂ) := ContinuousLinearEquiv.equivOfInverse eL eInv heL heR
  have hGe : (fderiv ℂ G ((0 : ℂ), 0)).comp (ContinuousLinearMap.inr ℂ ℂ (Fin 1 → ℂ)) =
      (e : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) := by
    have hd1 : HasFDerivAt (fun s : Fin 1 → ℂ => G ((0 : ℂ), s))
        ((fderiv ℂ G ((0 : ℂ), 0)).comp (ContinuousLinearMap.inr ℂ ℂ (Fin 1 → ℂ))) 0 :=
      hGa.differentiableAt.hasFDerivAt.comp (0 : Fin 1 → ℂ)
        (hasFDerivAt_prodMk_right (0 : ℂ) (0 : Fin 1 → ℂ))
    have hdiff_t : DifferentiableAt ℂ (fun t => x 0 t (p1Other j.2, p1Other j.1)) t0 :=
      (AnalyticAt.comp (g := fun q : ℂ × ℂ => x q.1 q.2 (p1Other j.2, p1Other j.1))
        (f := fun t : ℂ => ((0 : ℂ), t)) hx4 (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hf_t : HasFDerivAt (fun t => x 0 t (p1Other j.2, p1Other j.1))
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) t0 :=
      hdiff_t.hasDerivAt.hasFDerivAt
    have hshift : HasFDerivAt (fun s : Fin 1 → ℂ => t0 + s 0)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) 0 := by
      have h : HasFDerivAt (fun s : Fin 1 → ℂ => t0 + s 0)
          (0 + ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) 0 :=
        (hasFDerivAt_const t0 (0 : Fin 1 → ℂ)).add
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
      rwa [zero_add] at h
    have hf_t' : HasFDerivAt (fun t => x 0 t (p1Other j.2, p1Other j.1))
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c)
        ((fun s : Fin 1 → ℂ => t0 + s 0) 0) := by
      simpa only [Pi.zero_apply, add_zero] using hf_t
    have hcomp0 : HasFDerivAt (fun s : Fin 1 → ℂ => x 0 (t0 + s 0) (p1Other j.2, p1Other j.1))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)) 0 := by
      have h := HasFDerivAt.comp (0 : Fin 1 → ℂ) hf_t' hshift
      exact h
    have hcomp_t : HasFDerivAt
        (fun s : Fin 1 → ℂ => x 0 (t0 + s 0) (p1Other j.2, p1Other j.1) -
          y 0 (p1Other j.2, p1Other j.1))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)) 0 :=
      hcomp0.sub_const (y 0 (p1Other j.2, p1Other j.1))
    have hd2 : HasFDerivAt (fun s : Fin 1 → ℂ => G ((0 : ℂ), s)) eL 0 := by
      have hpi := hasFDerivAt_pi.2 fun _ : Fin 1 => hcomp_t
      have heqL : ContinuousLinearMap.pi (fun _ : Fin 1 =>
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).comp
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)) = eL := by
        ext s k
        fin_cases k
        show s 0 * c = c * s 0
        ring
      rwa [heqL] at hpi
    exact hd1.unique hd2
  obtain ⟨σ, r, _, hr, -, hσ0, hσA, hσsol, hσuniq⟩ :=
    ft14_holo_implicit_unique G (0 : ℂ) 0 hGa hG0 e hGe
  have hmin_eq : ∀ ε ∈ ball (0 : ℂ) r,
      ft14MinZero (ft14HitTimeResidual j (x ε) (y ε) t0) = σ ε := fun ε hε =>
    ft14_minZero_eq (hσsol ε hε).2 (mem_ball_zero_iff.1 (hσsol ε hε).1) (hσuniq ε hε)
  have hev_match : ∀ᶠ ε in 𝓝 (0 : ℂ),
      x ε (ft14HitTimeSel j (x ε) (y ε) t0) (p1Other j.2, p1Other j.1) =
        y ε (p1Other j.2, p1Other j.1) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ε hε
    have hres : ft14HitTimeResidual j (x ε) (y ε) t0
        (ft14MinZero (ft14HitTimeResidual j (x ε) (y ε) t0)) = 0 := by
      rw [hmin_eq ε hε]
      exact (hσsol ε hε).2
    exact sub_eq_zero.1 (congrFun hres 0)
  refine ⟨?_, ?_, hev_match, fun M => ft14_jetTrunc_congr M hev_match⟩
  · show t0 + ft14MinZero (ft14HitTimeResidual j (x 0) (y 0) t0) 0 = t0
    rw [hmin_eq 0 (mem_ball_self hr), hσ0]
    exact add_zero t0
  · have hAσ : AnalyticAt ℂ (fun ε : ℂ => t0 + σ ε 0) 0 :=
      analyticAt_const.add (analyticAt_pi_iff.1 hσA 0)
    refine hAσ.congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ε hε
    show t0 + σ ε 0 = t0 + ft14MinZero (ft14HitTimeResidual j (x ε) (y ε) t0) 0
    rw [hmin_eq ε hε]

private theorem ft14_flat_vel_coord4_ne_zero_proof (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ k5Overlap i j) : ft2RayDir i z (p1Other j.2, p1Other j.1) ≠ 0 := by
  obtain ⟨h1, h2⟩ := hz
  have hsign : ft2Sign i ≠ 0 := by
    unfold ft2Sign
    split_ifs <;> norm_num
  show ft2Sign i * ft2Coord i (z 2 * z 4) (-z 4) (-z 2) 1 (p1Other j.2, p1Other j.1) ≠ 0
  refine mul_ne_zero hsign ?_
  by_cases hc1 : i.1 = j.1 <;> by_cases hc2 : i.2 = j.2
  · rw [← hc1, ← hc2]
    rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Coord, p1Hat, p1Other]
  · have hz2 : z 2 ≠ 0 := h2 hc2
    have hval : ft2Coord i (z 2 * z 4) (-z 4) (-z 2) 1 (p1Other j.2, p1Other j.1) = -z 2 := by
      rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
        first | contradiction | simp [ft2Coord, p1Hat, p1Other]
    rw [hval]
    exact neg_ne_zero.2 hz2
  · have hz4 : z 4 ≠ 0 := h1 hc1
    have hval : ft2Coord i (z 2 * z 4) (-z 4) (-z 2) 1 (p1Other j.2, p1Other j.1) = -z 4 := by
      rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
        first | contradiction | simp [ft2Coord, p1Hat, p1Other]
    rw [hval]
    exact neg_ne_zero.2 hz4
  · have hz4 : z 4 ≠ 0 := h1 hc1
    have hz2 : z 2 ≠ 0 := h2 hc2
    have hval : ft2Coord i (z 2 * z 4) (-z 4) (-z 2) 1 (p1Other j.2, p1Other j.1) = z 2 * z 4 := by
      rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
        first | contradiction | simp [ft2Coord, p1Hat, p1Other]
    rw [hval]
    exact mul_ne_zero hz2 hz4

private theorem ft14_flatBase_eq_ft2RayBase_proof (i : K5Chart) (z : P9Pt) :
    ft14FlatBase i z = ft2RayBase i z := by
  funext u
  obtain ⟨α, β⟩ := u
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases α <;> fin_cases β <;>
    simp [ft14FlatBase, ft14tFlatShift, ft2RayBase, ft2Coord, p1Hat, p1Other]

private theorem ft14h_flipKappa_flat (i1 i2 : Bool) (x : MPt) (q : K5Dir) (hq0 : q 0 ≠ 0) :
    k5FlipKappa (k5Jet1 (ft2FlatScalar (i1, i2) x) q) =
      k5Jet1 (ft2FlatScalar (i1, !i2) x) ![(q 0)⁻¹, q 1] := by
  rw [ft14t_flat_jet', ft14t_flat_jet']
  funext m
  fin_cases m
  · cases i1 <;> cases i2 <;> simp [k5FlipKappa, p1Hat, p1Other]
  · cases i1 <;> cases i2 <;> simp [k5FlipKappa, p1Hat, p1Other]
  · simp [k5FlipKappa]
  · cases i1 <;> cases i2 <;> simp [k5FlipKappa, p1Hat, p1Other] <;> field_simp [hq0] <;> ring
  · simp [k5FlipKappa]

private theorem ft14h_flipPi_flat (i1 i2 : Bool) (x : MPt) (q : K5Dir) (hq1 : q 1 ≠ 0) :
    k5FlipPi (k5Jet1 (ft2FlatScalar (i1, i2) x) q) =
      k5Jet1 (ft2FlatScalar (!i1, i2) x) ![q 0, (q 1)⁻¹] := by
  rw [ft14t_flat_jet', ft14t_flat_jet']
  funext m
  fin_cases m
  · cases i1 <;> cases i2 <;> simp [k5FlipPi, p1Hat, p1Other] <;> field_simp [hq1] <;> ring
  · cases i1 <;> cases i2 <;> simp [k5FlipPi, p1Hat, p1Other] <;> field_simp [hq1] <;> ring
  · simp [k5FlipPi]
  · cases i1 <;> cases i2 <;> simp [k5FlipPi, p1Hat, p1Other] <;> ring
  · simp [k5FlipPi]

private theorem ft14h_flat_change (i j : K5Chart) (x : MPt) (q : K5Dir)
    (valid : k5Jet1 (ft2FlatScalar i x) q ∈ k5Overlap i j) :
    k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) =
      k5Jet1 (ft2FlatScalar j x) ![if i.2 = j.2 then q 0 else (q 0)⁻¹,
        if i.1 = j.1 then q 1 else (q 1)⁻¹] := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  obtain ⟨h1, h2⟩ := valid
  have hq0 : i2 ≠ j2 → q 0 ≠ 0 := by
    intro hne
    have h := h2 hne
    rw [ft14t_flat_jet'] at h
    exact h
  have hq1 : i1 ≠ j1 → q 1 ≠ 0 := by
    intro hne
    have h := h1 hne
    rw [ft14t_flat_jet'] at h
    exact h
  unfold k5Transition
  by_cases hc2 : i2 = j2 <;> by_cases hc1 : i1 = j1
  · subst hc2 hc1
    simp
    congr 1
    funext a
    fin_cases a <;> rfl
  · subst hc2
    have hj1 : j1 = !i1 := by cases i1 <;> cases j1 <;> first | rfl | contradiction
    subst hj1
    have h := ft14h_flipPi_flat i1 i2 x q (hq1 hc1)
    cases i1 <;> simpa using h
  · subst hc1
    have hj2 : j2 = !i2 := by cases i2 <;> cases j2 <;> first | rfl | contradiction
    subst hj2
    have h := ft14h_flipKappa_flat i1 i2 x q (hq0 hc2)
    cases i2 <;> simpa using h
  · have hj1 : j1 = !i1 := by cases i1 <;> cases j1 <;> first | rfl | contradiction
    have hj2 : j2 = !i2 := by cases i2 <;> cases j2 <;> first | rfl | contradiction
    subst hj1 hj2
    have hk := ft14h_flipKappa_flat i1 i2 x q (hq0 hc2)
    have hp := ft14h_flipPi_flat i1 (!i2) x ![(q 0)⁻¹, q 1] (hq1 hc1)
    cases i1 <;> cases i2 <;> simpa [hk] using hp

private theorem ft14_flat_incidence_proof (i : K5Chart) (z : P9Pt) (t : ℂ) :
    k5Jet1 (ft2FlatScalar i (ft2RayPoint i z t)) ![z 2, z 4] = z := by
  have hcoord : ft2RayPoint i z t = ft2Coord i (z 0 + z 4 * z 3 + t * (ft2Sign i * (z 2 * z 4)))
      (z 1 + t * (ft2Sign i * -z 4)) (-z 3 + t * (ft2Sign i * -z 2)) (0 + t * (ft2Sign i * 1)) := by
    funext u
    simp only [ft2RayPoint, ft2RayBase, ft2RayDir, ft2Coord, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [ft14t_flat_jet', hcoord]
  funext m
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases m <;> simp [ft2Coord, p1Hat, p1Other] <;> ring

private theorem ft14h_flat_line (i : K5Chart) (x : MPt) (q : K5Dir) :
    x = ft2RayPoint i (k5Jet1 (ft2FlatScalar i x) q)
      (ft2Sign i * x (p1Other i.2, p1Other i.1)) := by
  rw [ft14t_flat_jet']
  funext u
  obtain ⟨α, β⟩ := u
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases α <;> fin_cases β <;>
    simp [ft2RayPoint, ft2RayBase, ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other] <;> ring

private theorem ft14_flat_hit_proof (h_coc : T_5_flat_charts_cocycle)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ k5Overlap i j) :
    ft2RayPoint i z (ft2HitTime i j z) = ft14FlatBase j (k5Transition i j z) := by
  obtain ⟨mem, inv⟩ := h_coc.2.1 i j z hz
  have hinc := ft14_flat_incidence_proof j (k5Transition i j z) 0
  have hc := ft14h_flat_change j i (ft2RayPoint j (k5Transition i j z) 0)
    ![k5Transition i j z 2, k5Transition i j z 4] (by rw [hinc]; exact mem)
  rw [hinc, inv] at hc
  obtain ⟨Q, hQ⟩ : ∃ Q : K5Dir,
      z = k5Jet1 (ft2FlatScalar i (ft2RayPoint j (k5Transition i j z) 0)) Q := ⟨_, hc⟩
  have hl := ft14h_flat_line i (ft2RayPoint j (k5Transition i j z) 0) Q
  rw [← hQ] at hl
  have hbase : ft2RayPoint j (k5Transition i j z) 0 = ft14FlatBase j (k5Transition i j z) := by
    rw [ft14_flatBase_eq_ft2RayBase_proof]
    show ft2RayBase j (k5Transition i j z) + (0 : ℂ) • ft2RayDir j (k5Transition i j z) = _
    simp
  exact hl.symm.trans hbase

private theorem ft14_flat_ray_coord4_deriv_proof (i j : K5Chart) (z : P9Pt) (t : ℂ) :
    deriv (fun s => ft2RayPoint i z s (p1Other j.2, p1Other j.1)) t =
      ft2RayDir i z (p1Other j.2, p1Other j.1) := by
  have h : HasDerivAt (fun s : ℂ => ft2RayBase i z (p1Other j.2, p1Other j.1) +
      s * ft2RayDir i z (p1Other j.2, p1Other j.1))
      (ft2RayDir i z (p1Other j.2, p1Other j.1)) t := by
    have h1 : HasDerivAt (fun s : ℂ => ft2RayBase i z (p1Other j.2, p1Other j.1) +
        s * ft2RayDir i z (p1Other j.2, p1Other j.1))
        (1 * ft2RayDir i z (p1Other j.2, p1Other j.1)) t :=
      ((hasDerivAt_id' t).mul_const (ft2RayDir i z (p1Other j.2, p1Other j.1))).const_add
        (ft2RayBase i z (p1Other j.2, p1Other j.1))
    rwa [one_mul] at h1
  exact h.deriv

private theorem ft14_flat_vel_eq_ft2RayDir_proof (i : K5Chart) (z : P9Pt) (c : MPt) :
    (FixedTangent.metric)⁻¹ *ᵥ
      (fun b : Index => fderiv ℂ (fun y => ft2FlatScalar i y ![z 2, z 4]) c (Pi.single b 1)) =
    ft2RayDir i z := by
  have hinv : (FixedTangent.metric)⁻¹ = FixedTangent.metric :=
    Matrix.inv_eq_right_inv metric_mul_self
  have hpair : ∀ v : MPt, dotProduct (FixedTangent.metric *ᵥ ft2RayDir i z) v =
      ft2ScalarCLM i ![z 2, z 4] v := by
    intro v
    rcases i with ⟨_ | _, _ | _⟩ <;>
      simp [ft2ScalarCLM, ft2RayDir, ft2Coord, ft2Sign, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower,
        p1Hat, p1Other] <;> ring
  have hvec : (fun b : Index => ft2ScalarCLM i ![z 2, z 4] (Pi.single b 1)) =
      FixedTangent.metric *ᵥ ft2RayDir i z := by
    funext b
    rw [← hpair (Pi.single b 1), dotProduct_single, mul_one]
  rw [hinv, ft14_flatScalar_eq_clm i ![z 2, z 4], (ft2ScalarCLM i ![z 2, z 4]).hasFDerivAt.fderiv,
    hvec, Matrix.mulVec_mulVec, metric_mul_self, Matrix.one_mulVec]

set_option maxHeartbeats 800000 in
private theorem ft14_landing_congruence_proof
    (h_ft8 : T_5_ft8_eikonal_incidence_v1)
    (h_jvf : T_6_2_jet_vanishing_factor)
    (h_cong : T_6_jet_trunc_eq_iff_congruent)
    (h_hom : T_6_jet_trunc_ring_hom)
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (M : ℕ) (j : K5Chart)
    (gi gj : ℂ → MPt → K5Dir → ℂ) (φ : ℂ → P9Pt → P9Pt)
    (x : ℂ → ℂ → MPt) (y : ℂ → MPt) (z : P9Pt) (t0 : ℂ)
    (hx : AnalyticAt ℂ (fun p : ℂ × ℂ => x p.1 p.2) ((0 : ℂ), t0))
    (hy : AnalyticAt ℂ y 0)
    (h0 : x 0 t0 = y 0)
    (htrans : deriv (fun t => x 0 t (p1Other j.2, p1Other j.1)) t0 ≠ 0)
    (hGi : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => gi p.1 p.2.1 p.2.2)
      ((0 : ℂ), y 0, ![z 2, z 4]))
    (hGj : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => gj p.1 p.2.1 p.2.2)
      ((0 : ℂ), y 0, ![φ 0 z 2, φ 0 z 4]))
    (hφ : AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p.1 p.2) ((0 : ℂ), z))
    (hflat_j : ∀ᶠ u in 𝓝 (y 0), ∀ d : K5Dir, gj 0 u d = ft2FlatScalar j u d)
    (hinc_i0 : k5Jet1 (gi 0 (y 0)) ![z 2, z 4] = z)
    (hinc_i : ∀ᶠ t in 𝓝 t0, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (gi ε (x ε t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m))
    (hinc_j : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (gj ε (y ε)) ![φ ε z 2, φ ε z 4] m) =
        jetTrunc M (fun ε => φ ε z m))
    (hglue : ∀ᶠ u in 𝓝 (y 0), ∀ m : Fin 5,
      jetTrunc M (fun ε => φ ε (k5Jet1 (gi ε u) ![z 2, z 4]) m) =
        jetTrunc M (fun ε => k5Jet1 (gj ε u) (k5DirProj (φ ε) (gi ε u) ![z 2, z 4]) m)) :
    let τ : ℂ → ℂ := fun ε => ft14HitTimeSel j (x ε) (y ε) t0
    τ 0 = t0 ∧ AnalyticAt ℂ τ 0 ∧
      ∀ b : Index, jetTrunc M (fun ε => x ε (τ ε) b) = jetTrunc M (fun ε => y ε b) := by
  let τ : ℂ → ℂ := fun ε => ft14HitTimeSel j (x ε) (y ε) t0
  obtain ⟨hτ0, hτA, -, hmatch4⟩ :=
    ft14_hitTime_analytic_and_match j x y t0 hx hy (congrFun h0 _) htrans
  have hτ0' : τ 0 = t0 := hτ0
  refine ⟨hτ0', hτA, ?_⟩
  let x1 : ℂ → MPt := fun ε => x ε (τ ε)
  have hx1_0 : x1 0 = y 0 := by
    show x 0 (τ 0) = y 0
    rw [hτ0', h0]
  have hx1A : AnalyticAt ℂ x1 0 :=
    AnalyticAt.comp_of_eq (g := fun p : ℂ × ℂ => x p.1 p.2)
      (f := fun ε : ℂ => ((ε, τ ε) : ℂ × ℂ)) hx (analyticAt_id.prod hτA) (Prod.ext rfl hτ0')
  have hφzA : AnalyticAt ℂ (fun ε : ℂ => φ ε z) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => φ p.1 p.2)
      (f := fun ε : ℂ => ((ε, z) : ℂ × P9Pt)) hφ (analyticAt_id.prod analyticAt_const)
  let q : ℂ → K5Dir := fun ε => ![φ ε z 2, φ ε z 4]
  have hqA : AnalyticAt ℂ q 0 := by
    refine analyticAt_pi_iff.2 fun a => ?_
    fin_cases a
    · exact analyticAt_pi_iff.1 hφzA 2
    · exact analyticAt_pi_iff.1 hφzA 4
  have hJiA : AnalyticAt ℂ (fun p : ℂ × MPt => k5Jet1 (gi p.1 p.2) ![z 2, z 4]) ((0 : ℂ), y 0) :=
    AnalyticAt.comp (g := fun u : ℂ × MPt × K5Dir => k5Jet1 (gi u.1 u.2.1) u.2.2)
      (f := fun p : ℂ × MPt => (p.1, p.2, (![z 2, z 4] : K5Dir)))
      (ft14_k5Jet1_analytic h_osg h_part gi ((0 : ℂ), y 0, ![z 2, z 4]) hGi)
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hφJiA : AnalyticAt ℂ
      (fun p : ℂ × MPt => φ p.1 (k5Jet1 (gi p.1 p.2) ![z 2, z 4])) ((0 : ℂ), y 0) :=
    AnalyticAt.comp_of_eq (g := fun p : ℂ × P9Pt => φ p.1 p.2)
      (f := fun p : ℂ × MPt => (p.1, k5Jet1 (gi p.1 p.2) ![z 2, z 4]))
      hφ (analyticAt_fst.prod hJiA) (Prod.ext rfl hinc_i0)
  have hdirA : AnalyticAt ℂ
      (fun p : ℂ × MPt => k5DirProj (φ p.1) (gi p.1 p.2) ![z 2, z 4]) ((0 : ℂ), y 0) := by
    refine analyticAt_pi_iff.2 fun a => ?_
    fin_cases a
    · exact analyticAt_pi_iff.1 hφJiA 2
    · exact analyticAt_pi_iff.1 hφJiA 4
  have hdir0 : k5DirProj (φ 0) (gi 0 (y 0)) ![z 2, z 4] = ![φ 0 z 2, φ 0 z 4] := by
    show ![φ 0 (k5Jet1 (gi 0 (y 0)) ![z 2, z 4]) 2, φ 0 (k5Jet1 (gi 0 (y 0)) ![z 2, z 4]) 4] = _
    rw [hinc_i0]
  have hGjJetA : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => k5Jet1 (gj p.1 p.2.1) p.2.2)
      ((0 : ℂ), y 0, ![φ 0 z 2, φ 0 z 4]) :=
    ft14_k5Jet1_analytic h_osg h_part gj ((0 : ℂ), y 0, ![φ 0 z 2, φ 0 z 4]) hGj
  have hJjDirA : AnalyticAt ℂ
      (fun p : ℂ × MPt => k5Jet1 (gj p.1 p.2) (k5DirProj (φ p.1) (gi p.1 p.2) ![z 2, z 4]))
      ((0 : ℂ), y 0) :=
    AnalyticAt.comp_of_eq
      (g := fun u : ℂ × MPt × K5Dir => k5Jet1 (gj u.1 u.2.1) u.2.2)
      (f := fun p : ℂ × MPt => (p.1, p.2, k5DirProj (φ p.1) (gi p.1 p.2) ![z 2, z 4]))
      hGjJetA (analyticAt_fst.prod (analyticAt_snd.prod hdirA))
      (Prod.ext rfl (Prod.ext rfl hdir0))
  have hstar1 : ∀ m : Fin 5,
      jetTrunc M (fun ε => φ ε (k5Jet1 (gi ε (x1 ε)) ![z 2, z 4]) m) =
        jetTrunc M (fun ε => k5Jet1 (gj ε (x1 ε))
          (k5DirProj (φ ε) (gi ε (x1 ε)) ![z 2, z 4]) m) := by
    intro m
    let F1L : ℂ × MPt → ℂ := fun p => φ p.1 (k5Jet1 (gi p.1 p.2) ![z 2, z 4]) m
    let F1R : ℂ × MPt → ℂ :=
      fun p => k5Jet1 (gj p.1 p.2) (k5DirProj (φ p.1) (gi p.1 p.2) ![z 2, z 4]) m
    have hF1LA : AnalyticAt ℂ F1L ((0 : ℂ), y 0) := analyticAt_pi_iff.1 hφJiA m
    have hF1RA : AnalyticAt ℂ F1R ((0 : ℂ), y 0) := analyticAt_pi_iff.1 hJjDirA m
    have hF1A : AnalyticAt ℂ (fun p : ℂ × MPt => F1L p - F1R p) ((0 : ℂ), x1 0) := by
      rw [hx1_0]
      exact hF1LA.sub hF1RA
    have hF1jet : ∀ᶠ u in 𝓝 (x1 0), jetTrunc M (fun ε => F1L (ε, u) - F1R (ε, u)) = 0 := by
      rw [hx1_0]
      filter_upwards [hglue, ft14_eventually_slice_analytic hF1LA,
        ft14_eventually_slice_analytic hF1RA] with u hu hLu hRu
      exact (ft14_jetTrunc_eq_iff_sub_zero h_hom M hLu hRu).1 (hu m)
    have hzero := h_ft8.2.1 M (fun p : ℂ × MPt => F1L p - F1R p) x1 hF1A hx1A hF1jet
    have hLx1 : AnalyticAt ℂ (fun ε => F1L (ε, x1 ε)) 0 :=
      AnalyticAt.comp_of_eq (g := F1L) (f := fun ε : ℂ => ((ε, x1 ε) : ℂ × MPt))
        hF1LA (analyticAt_id.prod hx1A) (Prod.ext rfl hx1_0)
    have hRx1 : AnalyticAt ℂ (fun ε => F1R (ε, x1 ε)) 0 :=
      AnalyticAt.comp_of_eq (g := F1R) (f := fun ε : ℂ => ((ε, x1 ε) : ℂ × MPt))
        hF1RA (analyticAt_id.prod hx1A) (Prod.ext rfl hx1_0)
    exact (ft14_jetTrunc_eq_iff_sub_zero h_hom M hLx1 hRx1).2 hzero
  have hstar2 : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (gi ε (x1 ε)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m) := by
    intro m
    let F2L : ℂ × ℂ → ℂ := fun p => k5Jet1 (gi p.1 (x p.1 p.2)) ![z 2, z 4] m
    have hF2LA : AnalyticAt ℂ F2L ((0 : ℂ), t0) :=
      AnalyticAt.comp_of_eq
        (g := fun u : ℂ × MPt => k5Jet1 (gi u.1 u.2) ![z 2, z 4] m)
        (f := fun p : ℂ × ℂ => (p.1, x p.1 p.2))
        (analyticAt_pi_iff.1 hJiA m) (analyticAt_fst.prod hx) (Prod.ext rfl h0)
    have hF2A : AnalyticAt ℂ (fun p : ℂ × ℂ => F2L p - z m) ((0 : ℂ), τ 0) := by
      rw [hτ0']
      exact hF2LA.sub analyticAt_const
    have hF2jet : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => F2L (ε, t) - z m) = 0 := by
      rw [hτ0']
      filter_upwards [hinc_i, ft14_eventually_slice_analytic hF2LA] with t ht hLt
      exact (ft14_jetTrunc_eq_iff_sub_zero h_hom M hLt analyticAt_const).1 (ht m)
    have hzero := h_ft8.2.1 M (fun p : ℂ × ℂ => F2L p - z m) τ hF2A hτA hF2jet
    have hLτ : AnalyticAt ℂ (fun ε => F2L (ε, τ ε)) 0 :=
      AnalyticAt.comp_of_eq (g := F2L) (f := fun ε : ℂ => ((ε, τ ε) : ℂ × ℂ))
        hF2LA (analyticAt_id.prod hτA) (Prod.ext rfl hτ0')
    exact (ft14_jetTrunc_eq_iff_sub_zero h_hom M hLτ analyticAt_const).2 hzero
  have hstar3 : ∀ m : Fin 5,
      jetTrunc M (fun ε => φ ε (k5Jet1 (gi ε (x1 ε)) ![z 2, z 4]) m) =
        jetTrunc M (fun ε => φ ε z m) := by
    intro m
    have huA : AnalyticAt ℂ (fun ε => k5Jet1 (gi ε (x1 ε)) ![z 2, z 4]) 0 :=
      AnalyticAt.comp_of_eq (g := fun p : ℂ × MPt => k5Jet1 (gi p.1 p.2) ![z 2, z 4])
        (f := fun ε : ℂ => ((ε, x1 ε) : ℂ × MPt)) hJiA (analyticAt_id.prod hx1A)
        (Prod.ext rfl hx1_0)
    have hu0 : k5Jet1 (gi 0 (x1 0)) ![z 2, z 4] = z := by
      rw [hx1_0, hinc_i0]
    exact ft14_jetTrunc_comp h_jvf h_cong M (fun p : ℂ × P9Pt => φ p.1 p.2 m)
      (fun ε => k5Jet1 (gi ε (x1 ε)) ![z 2, z 4]) (fun _ => z)
      (analyticAt_pi_iff.1 hφ m) huA analyticAt_const hu0 hstar2
  have hstar4 : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (gj ε (x1 ε)) (k5DirProj (φ ε) (gi ε (x1 ε)) ![z 2, z 4]) m) =
        jetTrunc M (fun ε => k5Jet1 (gj ε (x1 ε)) (q ε) m) := by
    intro m
    have hFmA : AnalyticAt ℂ (fun p : ℂ × K5Dir => k5Jet1 (gj p.1 (x1 p.1)) p.2 m)
        ((0 : ℂ), q 0) :=
      AnalyticAt.comp_of_eq
        (g := fun u : ℂ × MPt × K5Dir => k5Jet1 (gj u.1 u.2.1) u.2.2 m)
        (f := fun p : ℂ × K5Dir => (p.1, x1 p.1, p.2))
        (analyticAt_pi_iff.1 hGjJetA m)
        (analyticAt_fst.prod
          ((AnalyticAt.comp (g := x1) (f := fun p : ℂ × K5Dir => p.1) hx1A analyticAt_fst).prod
            analyticAt_snd))
        (Prod.ext rfl (Prod.ext hx1_0 rfl))
    have hdirx1A : AnalyticAt ℂ (fun ε => k5DirProj (φ ε) (gi ε (x1 ε)) ![z 2, z 4]) 0 :=
      AnalyticAt.comp_of_eq
        (g := fun p : ℂ × MPt => k5DirProj (φ p.1) (gi p.1 p.2) ![z 2, z 4])
        (f := fun ε : ℂ => ((ε, x1 ε) : ℂ × MPt)) hdirA (analyticAt_id.prod hx1A)
        (Prod.ext rfl hx1_0)
    have hdirx1_0 : k5DirProj (φ 0) (gi 0 (x1 0)) ![z 2, z 4] = q 0 := by
      rw [hx1_0]
      exact hdir0
    have hdir_jet : ∀ a : Fin 2,
        jetTrunc M (fun ε => k5DirProj (φ ε) (gi ε (x1 ε)) ![z 2, z 4] a) =
          jetTrunc M (fun ε => q ε a) := by
      intro a
      fin_cases a
      · exact hstar3 2
      · exact hstar3 4
    exact ft14_jetTrunc_comp h_jvf h_cong M (fun p : ℂ × K5Dir => k5Jet1 (gj p.1 (x1 p.1)) p.2 m)
      (fun ε => k5DirProj (φ ε) (gi ε (x1 ε)) ![z 2, z 4]) q hFmA hdirx1A hqA hdirx1_0 hdir_jet
  have hinc_match : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (gj ε (x1 ε)) (q ε) m) =
        jetTrunc M (fun ε => k5Jet1 (gj ε (y ε)) (q ε) m) := fun m =>
    ((hstar4 m).symm.trans (hstar1 m).symm).trans ((hstar3 m).trans (hinc_j m).symm)
  exact ft14_incidence_jet_unique h_jvf h_cong h_osg h_part M j gj x1 y q hx1_0 hx1A hy hqA
    hGj hflat_j hinc_match (hmatch4 M)

theorem S_5_ft14_time_zero_incidence_v1_v1
    (h_ft8 : T_5_ft8_eikonal_incidence_v1)
    (h_jvf : T_6_2_jet_vanishing_factor)
    (h_cong : T_6_jet_trunc_eq_iff_congruent)
    (h_hom : T_6_jet_trunc_ring_hom)
    (h_osg : T_holo_osgood)
    (h_part : T_holo_partial_differentiable)
    (h_coc : T_5_flat_charts_cocycle) :
    T_5_ft14_time_zero_incidence_v1 :=
  ⟨ft14_initPoint_analytic_and_incidence_proof h_osg h_part,
   ft14_flatScalar_fderiv_proof,
   ft14_flat_vel_coord4_ne_zero_proof,
   ft14_flatBase_eq_ft2RayBase_proof,
   ft14_flat_incidence_proof,
   ft14_flat_hit_proof h_coc,
   ft14_flat_ray_coord4_deriv_proof,
   ft14_flat_vel_eq_ft2RayDir_proof,
   ft14_landing_congruence_proof h_ft8 h_jvf h_cong h_hom h_osg h_part⟩

end ProjectiveTwistorEinsteinGerms.Cards
