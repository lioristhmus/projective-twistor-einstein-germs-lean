module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_transport_bc_of_exp_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_transport_c_cartan
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section JetTruncHelpers

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

theorem S_6_2_transport_bc_of_exp_flow_v1.amplitudeCoeff_congr_germ (k : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : ampTaylorCoeff f k = ampTaylorCoeff g k := by
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

theorem S_6_2_transport_bc_of_exp_flow_v1.jetTrunc_congr_germ (N : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [amplitudeCoeff_congr_germ k h]

theorem S_6_2_transport_bc_of_exp_flow_v1.gfJetTrunc_const (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (N : ℕ) (c : ℂ) :
    jetTrunc N (fun _ => c) = algebraMap ℂ (JetAlgebra N) c :=
  (C_6_jet_trunc_ring_hom N (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c

end JetTruncHelpers

section TransportBC

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- The jet clauses of (b) that only involve `χ` and `ψ`. -/
theorem S_6_2_transport_bc_of_exp_flow_v1.fnc_transport_b_rest
    (gfJetTrunc_const : ∀ (N : ℕ) (c : ℂ), jetTrunc N (fun _ => c) = algebraMap ℂ (JetAlgebra N) c)
    (N : ℕ) (χ ψ : ℂ × Point → Point)
    (init : ∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧ ψ (e, 0) = 0 ∧
      HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      HasFDerivAt (fun x => ψ (e, x)) (ContinuousLinearMap.id ℂ Point) 0)
    (inv : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ψ (z.1, χ z) = z.2 ∧ χ (z.1, ψ z) = z.2) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.ball (0 : Point) r, ∀ q : Index,
        jetTrunc N (fun ε => ψ (ε, χ (ε, x)) q) = algebraMap ℂ _ (x q) ∧
        jetTrunc N (fun ε => χ (ε, ψ (ε, x)) q) = algebraMap ℂ _ (x q)) ∧
      (∀ q : Index, jetTrunc N (fun ε => χ (ε, 0) q) = 0 ∧
        jetTrunc N (fun ε => ψ (ε, 0) q) = 0) ∧
      ∀ v : Point, ∀ q : Index,
        jetTrunc N (fun ε => fderiv ℂ (fun x => χ (ε, x)) 0 v q) = algebraMap ℂ _ (v q) ∧
        jetTrunc N (fun ε => fderiv ℂ (fun x => ψ (ε, x)) 0 v q) = algebraMap ℂ _ (v q) := by
  obtain ⟨r, hr, box⟩ := Metric.eventually_nhds_iff.mp inv
  have h0 : jetTrunc N (fun _ : ℂ => (0 : ℂ)) = 0 := by
    rw [gfJetTrunc_const, map_zero]
  refine ⟨r, hr, fun x hx q => ⟨?_, ?_⟩, fun q => ⟨?_, ?_⟩, fun v q => ⟨?_, ?_⟩⟩
  · have inBox {e : ℂ} (he : e ∈ Metric.ball (0 : ℂ) r) :
        dist ((e, x) : ℂ × Point) ((0 : ℂ), (0 : Point)) < r := by
      rw [Prod.dist_eq]
      exact max_lt he hx
    rw [← gfJetTrunc_const]
    apply jetTrunc_congr_germ
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε he
    exact congrFun (box (inBox he)).1 q
  · have inBox {e : ℂ} (he : e ∈ Metric.ball (0 : ℂ) r) :
        dist ((e, x) : ℂ × Point) ((0 : ℂ), (0 : Point)) < r := by
      rw [Prod.dist_eq]
      exact max_lt he hx
    rw [← gfJetTrunc_const]
    apply jetTrunc_congr_germ
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε he
    exact congrFun (box (inBox he)).2 q
  · rw [← h0]
    apply jetTrunc_congr_germ
    filter_upwards [init] with ε h
    exact congrFun h.1 q
  · rw [← h0]
    apply jetTrunc_congr_germ
    filter_upwards [init] with ε h
    exact congrFun h.2.1 q
  · rw [← gfJetTrunc_const]
    apply jetTrunc_congr_germ
    filter_upwards [init] with ε h
    exact congrArg (fun l : Point →L[ℂ] Point => l v q) h.2.2.1.fderiv
  · rw [← gfJetTrunc_const]
    apply jetTrunc_congr_germ
    filter_upwards [init] with ε h
    exact congrArg (fun l : Point →L[ℂ] Point => l v q) h.2.2.2.fderiv

/-- **Parts (b)(c) of the metric transport** from the raw exponential-flow interface. -/
theorem S_6_2_transport_bc_of_exp_flow_v1.fnc_transportBC_of_expFlow
    (fnc_transport_c_cartan : T_6_2_transport_c_cartan)
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (hExp : FNCExpFlowSupply) :
    ∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
      (W : CartanGenerationWitness k) (J : CartanMetricJets k),
      HasSec5ExecutionTranscript P a E → HasMarkedReadoutMetrics a E →
      IsCartanGenerationWitness P a W → IsCartanMetricJets a W J → FNCTransportBCSupply a E W := by
  intro P k a E W J hE hM hW hJ N p hp
  obtain ⟨χ, ψ, aχ, aψ, init, inv, radial, rc, hrc, hc⟩ :=
    fnc_transport_c_cartan hE hM hW hJ p hp N
  have hR : IsSourceStageReadout (E.stage N p) (E.readout N p) := (hE.2 p hp N).1.1
  have hol : ∀ i j, AnalyticAt ℂ
      (fun z : ℂ × Point => (E.readout N p).lift.rawMetric z.1 z.2 i j) (0, 0) :=
    (hR.2.2.2.1 0 (Metric.mem_ball_self hR.1)).2
  obtain ⟨hsym, hmark⟩ := hM p hp N
  obtain ⟨γ, ρ, K, T, hρ, hK, hT, hflow, hγχ⟩ :=
    hExp N (fun e => (E.readout N p).lift.rawMetric e) χ ψ hol hsym hmark aχ aψ init inv radial
  obtain ⟨rb, hrb, hinv, hmk, hder⟩ :=
    fnc_transport_b_rest (gfJetTrunc_const C_6_jet_trunc_ring_hom) N χ ψ init inv
  let L : FiniteSourceMetricLift :=
    { (E.readout N p).lift with
      metric := W.metric p
      rawGeodesic := γ
      fromNormal := fun ε x => χ (ε, x)
      toNormal := fun ε x => ψ (ε, x)
      chartToPhysical := fun _ _ z => z
      chartToSource := fun _ _ z => z
      bundleToPhysical := fun _ _ _ => 1
      affineOrigin := fun _ _ _ => 0
      affineSlope := fun _ _ _ => 0
      projectedVelocityScale := fun _ _ _ => 0
      physicalHitTime := fun _ _ _ => 0 }
  refine ⟨min rc (min rb K), lt_min hrc (lt_min hrb hK), L, rfl, rfl, fun t ht => ⟨?_, ?_⟩⟩
  · have htK : t ≤ K := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    have htb : t ≤ rb := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    refine ⟨ρ, K, T, hρ, htK, hT, hflow, fun x hx q => ⟨?_, ?_⟩, hmk, hder⟩
    · apply jetTrunc_congr_germ
      filter_upwards [hγχ x (Metric.ball_subset_ball htK hx)] with ε h
      exact (congrFun h q).symm
    · exact hinv x (Metric.ball_subset_ball htb hx) q
  · intro x hx a b
    have htc : t ≤ rc := ht.trans (min_le_left _ _)
    exact hc x (Metric.ball_subset_ball htc hx) a b

end TransportBC

theorem S_6_2_transport_bc_of_exp_flow_v1
    (fnc_transport_c_cartan : T_6_2_transport_c_cartan)
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) :
    T_6_2_transport_bc_of_exp_flow :=
  S_6_2_transport_bc_of_exp_flow_v1.fnc_transportBC_of_expFlow fnc_transport_c_cartan C_6_jet_trunc_ring_hom

end ProjectiveTwistorEinsteinGerms.Cards
