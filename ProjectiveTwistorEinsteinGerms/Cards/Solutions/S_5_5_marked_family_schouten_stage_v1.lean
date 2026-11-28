module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_family_schouten_stage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_stage_partial
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent PlaneWaves Amplitude MvPowerSeries Set Filter MarkedTrial
open scoped BigOperators Topology

theorem S_5_5_marked_family_schouten_stage_v1.trunc_sum
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (N : ℕ) :
    jetTrunc N (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, jetTrunc N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (C_6_jet_trunc_ring_hom N _ _ (analyticAt_const (v := (0:ℂ)))
      (analyticAt_const (v := (0:ℂ)))).2.2 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [(C_6_jet_trunc_ring_hom N _ _ (h i (Finset.mem_insert_self _ _))
      (Finset.analyticAt_fun_sum _ fun j hj => h j (Finset.mem_insert_of_mem hj))).1,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

theorem S_5_5_marked_family_schouten_stage_v1.coeff_assemble (N : ℕ) (F : ℂ → SSeries)
    (α : Index →₀ ℕ) :
    coeff α (assemble N F) = jetTrunc (N+1) (fun e => coeff α (F e)) := rfl

/-- Amplitude truncation of analytic series families as a ring homomorphism. -/
def S_5_5_marked_family_schouten_stage_v1.toStage (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (N : ℕ) : analyticSeries →+* MarkedTrial.Field N where
  toFun F := assemble N F.val
  map_zero' := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N+1) (fun _ => coeff α (0 : SSeries)) = _
    simpa using (C_6_jet_trunc_ring_hom (N+1) _ _ (analyticAt_const (v := (0:ℂ)))
      (analyticAt_const (v := (0:ℂ)))).2.2 0
  map_one' := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N+1) (fun _ => coeff α (1 : SSeries)) = _
    rw [(C_6_jet_trunc_ring_hom (N+1) _ _ (analyticAt_const (v := (0:ℂ)))
      (analyticAt_const (v := (0:ℂ)))).2.2]
    simp [coeff_one]
  map_add' F G := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N+1) (fun e => coeff α (F.val e + G.val e)) = _
    simp only [map_add]
    exact (C_6_jet_trunc_ring_hom _ _ _ (F.property α) (G.property α)).1
  map_mul' F G := by
    apply MvPowerSeries.ext
    intro α
    change jetTrunc (N+1) (fun e => coeff α (F.val e * G.val e)) = _
    simp only [coeff_mul, coeff_assemble]
    rw [trunc_sum C_6_jet_trunc_ring_hom _ _ (fun ij _ => (F.property ij.1).fun_mul (G.property ij.2))]
    apply Finset.sum_congr rfl
    intro ij _
    exact (C_6_jet_trunc_ring_hom _ _ _ (F.property ij.1) (G.property ij.2)).2.1

theorem S_5_5_marked_family_schouten_stage_v1.toStage_const
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (N : ℕ) (c : ℂ) :
    toStage C_6_jet_trunc_ring_hom N (seriesConst c) = sc N c := by
  apply MvPowerSeries.ext
  intro α
  change jetTrunc (N+1) (fun _ => coeff α (C c : SSeries)) = coeff α (C _)
  rw [(C_6_jet_trunc_ring_hom (N+1) _ _ (analyticAt_const (v := (0:ℂ)))
    (analyticAt_const (v := (0:ℂ)))).2.2]
  by_cases h : α = 0 <;> simp [coeff_C, h]

end

section
open FixedTangent Amplitude MvPowerSeries MarkedTrial
open scoped BigOperators

section
variable {K : Type*} [CommRing K] [Algebra ℂ K]
variable (φ : analyticSeries →+* MvPowerSeries Index K)
variable (hc : ∀ c, φ (seriesConst c) = C (algebraMap ℂ K c))
variable (hp : ∀ i f, φ (seriesPartial i f) = pderiv i (φ f))
variable (G I : AMatrix)
variable (hi : φ.mapMatrix I = (φ.mapMatrix G)⁻¹)

include hc hp hi

theorem S_5_5_marked_family_schouten_stage_v1.map_familyConnection (i j k : Index) :
    φ (familyConnection G I i j k) = FormalNormalMetric.christoffel (φ.mapMatrix G) i j k := by
  have eq a b : φ (I a b) = FormalNormalMetric.inverse (φ.mapMatrix G) a b :=
    congrArg (fun M : Matrix Index Index (MvPowerSeries Index K) => M a b) hi
  simp only [familyConnection, map_sum, map_mul, map_add, map_sub, hc, hp, eq,
    FormalNormalMetric.christoffel, FormalNormalMetric.christoffelLower, FormalNormalMetric.half]
  rfl

theorem S_5_5_marked_family_schouten_stage_v1.map_familyCurvature (a b c i : Index) :
    φ (familyCurvature G I a b c i) = FormalMetricCurvature.curvature (φ.mapMatrix G) a b c i := by
  simp only [familyCurvature, map_add, map_sub, map_sum, map_mul, hp,
    map_familyConnection φ hc hp G I hi, FormalMetricCurvature.curvature]

theorem S_5_5_marked_family_schouten_stage_v1.map_familyRicci (a b : Index) :
    φ (familyRicci G I a b) = ∑ i, FormalMetricCurvature.curvature (φ.mapMatrix G) i a b i := by
  simp only [familyRicci, map_sum, map_familyCurvature φ hc hp G I hi]

end

theorem S_5_5_marked_family_schouten_stage_v1.toStage_familyP
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (toStage_partial : T_5_5_marked_stage_partial)
    (N : ℕ) (G I : AMatrix)
    (hi : (toStage C_6_jet_trunc_ring_hom N).mapMatrix I =
      ((toStage C_6_jet_trunc_ring_hom N).mapMatrix G)⁻¹) (a b : Index) :
    toStage C_6_jet_trunc_ring_hom N (familyP G I a b) =
      trialP ((toStage C_6_jet_trunc_ring_hom N).mapMatrix G) a b := by
  have hm i j : toStage C_6_jet_trunc_ring_hom N (I i j) =
      ((toStage C_6_jet_trunc_ring_hom N).mapMatrix G)⁻¹ i j :=
    congrArg (fun M : MarkedTrial.Metric N => M i j) hi
  have r := map_familyRicci (toStage C_6_jet_trunc_ring_hom N)
    (toStage_const C_6_jet_trunc_ring_hom N) (toStage_partial N) G I hi
  simp only [familyP, familyTrace, map_mul, map_sub, map_sum, toStage_const C_6_jet_trunc_ring_hom,
    r, hm, trialP, traceIn, trialRicci]
  rfl

end

/-- Proof: amplitude truncation is a ring homomorphism commuting with constants and spatial
derivatives, so it carries the family connection, curvature, Ricci, trace and trace-free
Schouten tensor of `(G, I)` to those of the truncated metric. -/
theorem S_5_5_marked_family_schouten_stage_v1 (h₁ : T_5_5_marked_stage_partial)
    (h₂ : T_6_jet_trunc_ring_hom) : T_5_5_marked_family_schouten_stage := by
  unfold T_5_5_marked_family_schouten_stage
  intro N G I hi a b
  exact S_5_5_marked_family_schouten_stage_v1.toStage_familyP h₂ h₁ N G I hi a b

end ProjectiveTwistorEinsteinGerms.Cards
