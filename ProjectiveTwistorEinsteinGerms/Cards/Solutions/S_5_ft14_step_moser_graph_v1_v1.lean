module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_moser_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_trial_graph_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

/-!
# Proof of `T_5_ft14_step_moser_graph_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Matrix Filter Set
open scoped Topology BigOperators Classical

private class MoserGraphHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_ideal_calculus [MoserGraphHyp T_5_ideal_calculus] : T_5_ideal_calculus := MoserGraphHyp.out
private abbrev C_5_flat_charts_cocycle [MoserGraphHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := MoserGraphHyp.out
private abbrev C_5_flat_charts_contact [MoserGraphHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := MoserGraphHyp.out
private abbrev C_5_jet_coeff_basic [MoserGraphHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := MoserGraphHyp.out
private abbrev C_5_jet_lift [MoserGraphHyp T_5_jet_lift] : T_5_jet_lift := MoserGraphHyp.out
private abbrev C_6_amp_coeff_spatial_deriv [MoserGraphHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := MoserGraphHyp.out
private abbrev C_6_jet_coeff_trunc_formula [MoserGraphHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := MoserGraphHyp.out
private abbrev C_6_jet_multivariate_comp_inner [MoserGraphHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := MoserGraphHyp.out
private abbrev C_6_jet_multivariate_comp_lift [MoserGraphHyp T_6_jet_multivariate_comp_lift] : T_6_jet_multivariate_comp_lift := MoserGraphHyp.out
private abbrev C_6_jet_multivariate_comp_vec [MoserGraphHyp T_6_jet_multivariate_comp_vec] : T_6_jet_multivariate_comp_vec := MoserGraphHyp.out
private abbrev C_6_jet_trunc_lift [MoserGraphHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := MoserGraphHyp.out
private abbrev C_6_jet_trunc_residue [MoserGraphHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := MoserGraphHyp.out
private abbrev C_holo_osgood [MoserGraphHyp T_holo_osgood] : T_holo_osgood := MoserGraphHyp.out
private theorem ft14j_jetLift_zero [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) (a : JetAlgebra M), jetLift M a 0 = residue M a :=
  (MoserGraphHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.1
private theorem ft14j_jetTrunc_congr [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : f =ᶠ[𝓝 (0 : ℂ)] g), jetTrunc M f = jetTrunc M g :=
  (MoserGraphHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.1
private theorem ft14j_jetTrunc_add [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (MoserGraphHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.1
private theorem ft14j_jetTrunc_mul [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (MoserGraphHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_neg [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f : ℂ → ℂ} (_ : AnalyticAt ℂ f 0), jetTrunc M (fun ε => -f ε) = -jetTrunc M f :=
  (MoserGraphHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_sub [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g :=
  (MoserGraphHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.1
private theorem ft14_stage_point_residue [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] : ∀ {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r : ℝ} (_ : IsGenerationPresentation P)
    (_ : IsFiniteContactStage C)
    (_ : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (_ : 1 < r) (_ : FT4OverlapInAnnulus C r), (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z :=
  (MoserGraphHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.1

private def ft14MoserDirDomain (R : ℝ) : Set K5Dir :=
  {p | ‖p 0‖ < R ∧ ‖p 1‖ < R}


private def ft14MoserFourEval {N : ℕ} (f : K5Dir → JetAlgebra N) (i : Fin 2 × Fin 2) : JetAlgebra N :=
  let a := f ![0, 0]
  let b := f ![1, 0]
  let c := f ![0, 1]
  let d := f ![1, 1]
  if i.1 = 0 then (if i.2 = 0 then a else c - a)
  else if i.2 = 0 then b - a else d - b - c + a


private def ft14MoserScalarEval {N : ℕ} (f : K5Dir → JetAlgebra N) (α β : JetAlgebra N) : JetAlgebra N :=
  jetTrunc N (fun ε => jetLift N (f ![jetLift N α ε, jetLift N β ε]) ε)


private def ft14MoserStageBody (N : ℕ) (Z : Fin 5 → JetAlgebra N) : P9Pt :=
  fun d => residue N (Z d)


private def ft14MoserStageEval (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N)
    (Z : Fin 5 → JetAlgebra N) : Fin 5 → JetAlgebra N :=
  fun d => jetTrunc N (fun ε => jetLift N (f (fun s => jetLift N (Z s) ε) d) ε)


private def ft14MoserGraphPoint {N : ℕ} (f : K5Dir → JetAlgebra N) (p : ℂ × ℂ) : Fin 5 → JetAlgebra N :=
  jetTruncVec N (fun ε => k5Jet1 (fun q => jetLift N (f q) ε) ![p.1, p.2])


private def FT14MoserScalarActionAt {N : ℕ} (C : GenerationStage N)
    (f : K5Chart → K5Dir → JetAlgebra N) (σ τ : P1P1Chart) (p : ℂ × ℂ) : Prop :=
  let Z := ft14MoserGraphPoint (f σ.swap) p
  let W := ft14MoserStageEval N (C.point σ.swap τ.swap) Z
  ft14MoserStageBody N Z ∈ C.overlap σ.swap τ.swap ∧
    ft14MoserScalarEval (f τ.swap) (W 2) (W 4) = W 0 + W 2 * W 1


private def FT14MoserIsNormFamilyOn {N : ℕ} (C : GenerationStage N)
    (f : K5Chart → K5Dir → JetAlgebra N) (x : MPt) (R : ℝ) : Prop :=
  (∀ i, JetHolomorphicOn N (f i) (ft14MoserDirDomain R)) ∧
  (∀ σ τ p, p ∈ p1p1Overlap R σ τ → FT14MoserScalarActionAt C f σ τ p) ∧
  ft14MoserFourEval (f (false, false)) = (fun o => algebraMap ℂ (JetAlgebra N) (x o))


private def ft14MoserOfLower {n : ℕ} (f : K5Chart → K5Dir → JetAlgebra n) :
    K5Chart → ℂ × K5Dir → ℂ :=
  fun i v => jetLift n (f i v.2) v.1


private def ft14MoserTrialImage {N : ℕ} (C : GenerationStage N) (F : K5Chart → ℂ × K5Dir → ℂ)
    (i j : K5Chart) (v : ℂ × K5Dir) : P9Pt :=
  fun d => jetLift N (C.point i j (k5Jet1 (fun p => F i (v.1, p)) v.2) d) v.1


private def ft14MoserTrialTarget {N : ℕ} (C : GenerationStage N) (F : K5Chart → ℂ × K5Dir → ℂ)
    (i j : K5Chart) (v : ℂ × K5Dir) : P9Pt :=
  let img := ft14MoserTrialImage C F i j v
  k5Jet1 (fun p => F j (v.1, p)) ![img 2, img 4]


private def ft14MoserNativeQuad (N : ℕ) (F : P1P1Chart → ℂ × (MPt × K5Dir) → ℂ)
    (G : ℂ → MPt → Matrix Index Index ℂ) (x : MPt) (σ : P1P1Chart) (p : ℂ × ℂ) : JetAlgebra N :=
  jetTrunc N (fun e =>
    let cov : Index → ℂ :=
      fun a => fderiv ℂ (fun q : MPt × K5Dir => F σ (e, q)) (x, ![p.1, p.2]) (Pi.single a 1, 0)
    dotProduct cov ((G e x).mulVec cov))


private def FT14LocalTrialGraphAndNullMetricStepSpec : Prop :=
  ∀ (P : GenerationPresentation)
    (_orient : ∀ i j : K5Chart, i ≠ j → (P.independent i j ↔ ¬ P.independent j i))
    (n : ℕ) (B : GenerationStage n) (C : GenerationStage (n + 1))
    (_lowerStage : IsFiniteContactStage B) (_stage : IsFiniteContactStage C)
    (_nested : ∀ i j, C.overlap i j ⊆ B.overlap i j)
    (_newPoint : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog (n + 1) (C.logCoeff i j) i j z)
    (_oldPoint : ∀ i j, P.independent i j → ∀ z ∈ B.overlap i j,
      B.point i j z = generationPointFromLog n (B.logCoeff i j) i j z)
    (_logs : ∀ i j, P.independent i j → ∀ z ∈ C.overlap j i, ∀ t ≤ n,
      C.logCoeff i j t z = B.logCoeff i j t z)
    (_holLogs : ∀ i j, P.independent i j → ∀ m < n + 1, ∀ y ∈ C.overlap j i,
      AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (_flatB : ∀ i j z, z ∈ B.overlap i j → ft14MoserStageBody n (B.point i j z) = k5Transition i j z),
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 < R₀ ∧
      ∀ r R : ℝ, 1 < r → r < R → R ≤ R₀ →
        ∀ η : ℝ, 0 < η → η ≤ δ →
        let U := ball (0 : MPt) η
        ∀ f : K5Chart → MPt → K5Dir → JetAlgebra n,
          (∀ i, JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2)
            (U ×ˢ ft14MoserDirDomain R)) →
          (∀ x ∈ U, FT14MoserIsNormFamilyOn B (fun i => f i x) x R) →
          (∀ x ∈ U, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
            jetTruncVec n (fun ε => ft14MoserTrialImage B
              (ft14MoserOfLower (fun i => f i x)) σ.swap τ.swap (ε, ![p.1, p.2])) =
            jetTruncVec n (fun ε => ft14MoserTrialTarget B
              (ft14MoserOfLower (fun i => f i x)) σ.swap τ.swap (ε, ![p.1, p.2]))) →
          ∃ f' : K5Chart → MPt → K5Dir → JetAlgebra (n + 1),
            (∀ i, JetHolomorphicOn (n + 1) (fun y : MPt × K5Dir => f' i y.1 y.2)
              (U ×ˢ ft14MoserDirDomain r)) ∧
            (∀ x ∈ U,
              FT14MoserIsNormFamilyOn C (fun i => f' i x) x r ∧
              (∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
                f' (false, false) x q = jetCoeffLift n (f (false, false) x q)) ∧
              (∀ i q, restriction n (f' i x q) = f i x q) ∧
              ∀ σ τ p, p ∈ p1p1Overlap r σ τ →
                jetTruncVec (n + 1) (fun ε => ft14MoserTrialImage C
                  (ft14MoserOfLower (fun i => f' i x)) σ.swap τ.swap (ε, ![p.1, p.2])) =
                jetTruncVec (n + 1) (fun ε => ft14MoserTrialTarget C
                  (ft14MoserOfLower (fun i => f' i x)) σ.swap τ.swap (ε, ![p.1, p.2]))) ∧
            let F := fun (σ : P1P1Chart) (z : ℂ × (MPt × K5Dir)) => jetLift (n + 1) (f' σ.swap z.2.1 z.2.2) z.1
            let fNorth := fun e x q => jetLift (n + 1) (f' (false, false) x q) e
            let G := fun e x => (trialMetricOfGraph fNorth e x)⁻¹
            ∃ d : ℝ, 0 < d ∧ d ≤ η ∧ ∀ x ∈ ball (0 : MPt) d, ∀ σ p, p ∈ p1p1ChartDomain r →
              ft14MoserNativeQuad (n + 1) F G x σ p = 0


private theorem mg_k5Transition_2 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl


private theorem mg_k5Transition_4 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl


private theorem mg_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  have hlt : ∀ (d : Fin 5) (c : ℝ), IsOpen {x : P9Pt | ‖x d‖ < c} := fun d c =>
    isOpen_lt (continuous_apply d).norm continuous_const
  exact (hlt 0 δ).inter ((hlt 1 δ).inter ((hlt 3 δ).inter ((hlt 2 R).inter (hlt 4 R))))


private theorem mg_isOpen_k5Overlap (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have hne : ∀ (P : Prop) (d : Fin 5), IsOpen {x : P9Pt | P → x d ≠ 0} := fun P d => by
    by_cases h : P
    · simpa [h] using isOpen_ne.preimage (continuous_apply d)
    · simp [h]
  exact (hne (i.1 ≠ j.1) 4).inter (hne (i.2 ≠ j.2) 2)


private theorem mg_isOpen_supplementTubeOverlap [MoserGraphHyp T_5_flat_charts_contact] (δ R : ℝ) (i j : K5Chart) :
    IsOpen (supplementTubeOverlap δ R i j) := by
  have hcont : ContinuousOn (k5Transition i j) (k5Overlap i j) := fun z hz =>
    (C_5_flat_charts_contact.1 i j z hz).1.continuousAt.continuousWithinAt
  have hpre : IsOpen (k5Overlap i j ∩ k5Transition i j ⁻¹' k5Tube δ R) :=
    hcont.isOpen_inter_preimage (mg_isOpen_k5Overlap i j) (mg_isOpen_k5Tube δ R)
  have heq : supplementTubeOverlap δ R i j =
      k5Tube δ R ∩ (k5Overlap i j ∩ k5Transition i j ⁻¹' k5Tube δ R) := by
    ext z; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
  rw [heq]
  exact (mg_isOpen_k5Tube δ R).inter hpre


private theorem mg_tube_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂) :
    k5Tube δ₁ r₁ ⊆ k5Tube δ₂ r₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hr, hz.2.2.2.2.trans_le hr⟩


private theorem mg_overlap_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    supplementTubeOverlap δ₁ r₁ i j ⊆ supplementTubeOverlap δ₂ r₂ i j := fun _ hz =>
  ⟨mg_tube_sub hδ hr hz.1, hz.2.1, mg_tube_sub hδ hr hz.2.2⟩


private theorem mg_annulus_of_overlap {δ r : ℝ} (hr : 1 < r) (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ supplementTubeOverlap δ r i j) :
    (i.2 ≠ j.2 → r⁻¹ < ‖z 2‖) ∧ (i.1 ≠ j.1 → r⁻¹ < ‖z 4‖) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ⟨fun h2 => ?_, fun h1 => ?_⟩
  · have hinv : ‖(z 2)⁻¹‖ < r := by
      have h := hz.2.2.2.2.2.1
      rw [mg_k5Transition_2] at h
      simpa [h2] using h
    have hz2 : 0 < ‖z 2‖ := norm_pos_iff.mpr (hz.2.1.2 h2)
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz2] at hinv
    rw [inv_eq_one_div, div_lt_iff₀ hr0]
    linarith
  · have hinv : ‖(z 4)⁻¹‖ < r := by
      have h := hz.2.2.2.2.2.2
      rw [mg_k5Transition_4] at h
      simpa [h1] using h
    have hz4 : 0 < ‖z 4‖ := norm_pos_iff.mpr (hz.2.1.1 h1)
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz4] at hinv
    rw [inv_eq_one_div, div_lt_iff₀ hr0]
    linarith


private theorem mg_tube_of_finiteContactStage [MoserGraphHyp T_5_flat_charts_cocycle] {N : ℕ} {C : GenerationStage N}
    (hC : IsFiniteContactStage C) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      (∀ i, k5Tube δ R ⊆ C.chart i) ∧
      (∀ i j, supplementTubeOverlap δ R i j ⊆ C.overlap i j) := by
  obtain ⟨⟨δ₀, R₀, hδ₀, hR₀, hchart⟩, hov_open, _, hsky_ov, _, _, _⟩ := hC
  let R : ℝ := (1 + R₀) / 2
  have hR1 : 1 < R := by dsimp [R]; linarith
  have hRR₀ : R < R₀ := by dsimp [R]; linarith
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hpair_eps : ∀ i j : K5Chart, ∃ ε : ℝ, 0 < ε ∧
      supplementTubeOverlap ε R i j ⊆ C.overlap i j := by
    intro i j
    let K : Set P9Pt := {z : P9Pt | z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 ∧
      ‖z 2‖ ≤ R ∧ ‖z 4‖ ≤ R ∧ (i.2 ≠ j.2 → R⁻¹ ≤ ‖z 2‖) ∧ (i.1 ≠ j.1 → R⁻¹ ≤ ‖z 4‖)}
    have hK_closed : IsClosed K := by
      have h0 : IsClosed {z : P9Pt | z 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
      have h1 : IsClosed {z : P9Pt | z 1 = 0} := isClosed_eq (continuous_apply 1) continuous_const
      have h3 : IsClosed {z : P9Pt | z 3 = 0} := isClosed_eq (continuous_apply 3) continuous_const
      have h2 : IsClosed {z : P9Pt | ‖z 2‖ ≤ R} :=
        isClosed_le (continuous_apply 2).norm continuous_const
      have h4 : IsClosed {z : P9Pt | ‖z 4‖ ≤ R} :=
        isClosed_le (continuous_apply 4).norm continuous_const
      have hc2 : IsClosed {z : P9Pt | i.2 ≠ j.2 → R⁻¹ ≤ ‖z 2‖} := by
        by_cases h : i.2 ≠ j.2
        · simpa [h] using isClosed_le continuous_const (continuous_apply 2).norm
        · simp [h]
      have hc4 : IsClosed {z : P9Pt | i.1 ≠ j.1 → R⁻¹ ≤ ‖z 4‖} := by
        by_cases h : i.1 ≠ j.1
        · simpa [h] using isClosed_le continuous_const (continuous_apply 4).norm
        · simp [h]
      exact h0.inter (h1.inter (h3.inter (h2.inter (h4.inter (hc2.inter hc4)))))
    have hK_sub_ball : K ⊆ closedBall (0 : P9Pt) R := by
      intro z hz
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hR0.le).mpr fun d => ?_
      fin_cases d
      · simp [hz.1, hR0.le]
      · simp [hz.2.1, hR0.le]
      · exact hz.2.2.2.1
      · simp [hz.2.2.1, hR0.le]
      · exact hz.2.2.2.2.1
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : P9Pt) R).of_isClosed_subset hK_closed hK_sub_ball
    have hK_sub_ov : K ⊆ C.overlap i j := by
      intro z hz
      have hz_sky : z ∈ k5Sky := ⟨hz.1, hz.2.1, hz.2.2.1⟩
      have hz_tube : z ∈ k5Tube δ₀ R₀ :=
        ⟨by simp [hz.1, hδ₀], by simp [hz.2.1, hδ₀], by simp [hz.2.2.1, hδ₀],
         hz.2.2.2.1.trans_lt hRR₀, hz.2.2.2.2.1.trans_lt hRR₀⟩
      have hz_ov : z ∈ k5Overlap i j := by
        have hpos : 0 < R⁻¹ := inv_pos.mpr hR0
        exact ⟨fun h => norm_pos_iff.mp (hpos.trans_le (hz.2.2.2.2.2.2 h)),
               fun h => norm_pos_iff.mp (hpos.trans_le (hz.2.2.2.2.2.1 h))⟩
      have htz_sky : k5Transition i j z ∈ k5Sky :=
        C_5_flat_charts_cocycle.2.2.2.1 i j z hz_ov hz_sky
      have htz2 : ‖k5Transition i j z 2‖ < R₀ := by
        rw [mg_k5Transition_2]
        by_cases h : i.2 = j.2
        · simp only [h, ↓reduceIte]; exact hz.2.2.2.1.trans_lt hRR₀
        · simp only [h, ↓reduceIte, norm_inv]
          have hinv : ‖z 2‖⁻¹ ≤ R := by
            simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hR0) (hz.2.2.2.2.2.1 h)
          exact hinv.trans_lt hRR₀
      have htz4 : ‖k5Transition i j z 4‖ < R₀ := by
        rw [mg_k5Transition_4]
        by_cases h : i.1 = j.1
        · simp only [h, ↓reduceIte]; exact hz.2.2.2.2.1.trans_lt hRR₀
        · simp only [h, ↓reduceIte, norm_inv]
          have hinv : ‖z 4‖⁻¹ ≤ R := by
            simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hR0) (hz.2.2.2.2.2.2 h)
          exact hinv.trans_lt hRR₀
      exact hsky_ov i j z (hchart i hz_tube) hz_sky hz_ov
        (hchart j ⟨by simp [htz_sky.1, hδ₀], by simp [htz_sky.2.1, hδ₀], by simp [htz_sky.2.2, hδ₀],
          htz2, htz4⟩)
    obtain ⟨ρ, hρ, hthick⟩ := hK_compact.exists_thickening_subset_open (hov_open i j).1 hK_sub_ov
    refine ⟨ρ, hρ, fun x hx => hthick ?_⟩
    let z : P9Pt := ![0, 0, x 2, 0, x 4]
    have hzK : z ∈ K := by
      have hann := mg_annulus_of_overlap hR1 i j hx
      exact ⟨rfl, rfl, rfl, hx.1.2.2.2.1.le, hx.1.2.2.2.2.le,
        fun h => (hann.1 h).le, fun h => (hann.2 h).le⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨z, hzK, ?_⟩
    rw [dist_eq_norm]
    refine (pi_norm_lt_iff hρ).2 fun d => ?_
    fin_cases d
    · simpa [z] using hx.1.1
    · simpa [z] using hx.1.2.1
    · simp [z, hρ]
    · simpa [z] using hx.1.2.2.1
    · simp [z, hρ]
  choose ε_fn hε_pos hε_sub using hpair_eps
  let S_vals : Finset ℝ := Finset.univ.image (fun p : K5Chart × K5Chart => ε_fn p.1 p.2)
  have hS_ne : S_vals.Nonempty := ⟨ε_fn (false, false) (false, false),
    Finset.mem_image.mpr ⟨((false, false), (false, false)), Finset.mem_univ _, rfl⟩⟩
  let δ := min δ₀ (S_vals.min' hS_ne)
  have hmin_pos : 0 < S_vals.min' hS_ne := by
    rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    exact hε_pos p.1 p.2
  have hδ_pos : 0 < δ := lt_min hδ₀ hmin_pos
  refine ⟨δ, R, hδ_pos, hR1, fun i => (mg_tube_sub (min_le_left _ _) hRR₀.le).trans (hchart i),
    fun i j => ?_⟩
  have hle : δ ≤ ε_fn i j := (min_le_right _ _).trans
    (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  exact (mg_overlap_sub hle le_rfl i j).trans (hε_sub i j)


private theorem mg_shrink_finiteContactStage [MoserGraphHyp T_5_flat_charts_cocycle] [MoserGraphHyp T_5_flat_charts_contact] {M : ℕ} {S : GenerationStage M}
    {δ r δ' r' : ℝ} (hδ' : 0 < δ') (hδ_le : δ' ≤ δ) (hr' : 1 < r') (hr_le : r' ≤ r)
    (hch : S.chart = fun _ => k5Tube δ r) (hov : S.overlap = supplementTubeOverlap δ r)
    (hfin : IsFiniteContactStage S)
    (hflat : ∀ i j, ∀ z ∈ S.overlap i j, (fun q => residue M (S.point i j z q)) = k5Transition i j z)
    (g' : K5Chart → MPt → K5Dir → JetAlgebra M) :
    IsFiniteContactStage
      { S with chart := fun _ => k5Tube δ' r', overlap := supplementTubeOverlap δ' r', graph := g' } := by
  have hch_sub : ∀ i, k5Tube δ' r' ⊆ S.chart i := fun i => by
    rw [hch]; exact mg_tube_sub hδ_le hr_le
  have hov_sub : ∀ i j, supplementTubeOverlap δ' r' i j ⊆ S.overlap i j := fun i j => by
    rw [hov]; exact mg_overlap_sub hδ_le hr_le i j
  refine ⟨⟨δ', r', hδ', hr', fun _ => Subset.rfl⟩,
    fun i j => ⟨mg_isOpen_supplementTubeOverlap δ' r' i j, fun _ hz => hz.1⟩,
    fun i => ⟨?_, fun z hz q => (hfin.2.2.1 i).2 z (hch_sub i hz) q⟩,
    fun i j z hz _ hkov htr => ⟨hz, hkov, htr⟩,
    fun i j q m => (hfin.2.2.2.2.1 i j q m).mono (hov_sub i j),
    fun i j z hz => ?_,
    fun i j l z hz hjl => ?_⟩
  · ext z
    have hid := C_5_flat_charts_cocycle.1 i z
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, hid.1, hid.2.1.symm ▸ h⟩
  · have hres := hflat i j z (hov_sub i j hz)
    have hback := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
    refine ⟨?_, (hfin.2.2.2.2.2.1 i j z (hov_sub i j hz)).2⟩
    rw [hres]
    exact ⟨hz.2.2, hback.1, hback.2.symm ▸ hz.1⟩
  · have hres := hflat i j z (hov_sub i j hz)
    rw [hres] at hjl
    have hcoc := C_5_flat_charts_cocycle.2.2.1 i j l z hz.2.1 hjl.2.1
    have hmem_il : z ∈ supplementTubeOverlap δ' r' i l :=
      ⟨hz.1, hcoc.1, hcoc.2.1 ▸ hjl.2.2⟩
    refine ⟨hmem_il, ?_⟩
    have hjl_old : (fun q => residue M (S.point i j z q)) ∈ S.overlap j l := by
      rw [hres]; exact hov_sub j l hjl
    exact (hfin.2.2.2.2.2.2 i j l z (hov_sub i j hz) hjl_old).2


private theorem mg_ft2FlatScalar_jet (i : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar i x) q =
      ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
        x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1), q 0,
        -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)), q 1] := by
  let a := x (p1Hat i.2, p1Hat i.1)
  let b := x (p1Other i.2, p1Hat i.1)
  let c := x (p1Hat i.2, p1Other i.1)
  let d := x (p1Other i.2, p1Other i.1)
  let π₀ := (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ)
  let π₁ := (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ)
  have h := (((hasFDerivAt_const (𝕜 := ℂ) a q).add (π₀.hasFDerivAt.mul_const b)).add
    (π₁.hasFDerivAt.mul_const c)).add ((π₀.hasFDerivAt.mul π₁.hasFDerivAt).mul_const d)
  unfold k5Jet1
  have eqd : fderiv ℂ (ft2FlatScalar i x) q = _ := h.fderiv
  rw [eqd]
  funext l
  fin_cases l <;> simp [ft2FlatScalar, π₀, π₁, b, c, d] <;> ring


private theorem mg_ft2_change (i j : K5Chart) (x : MPt) (q : K5Dir)
    (valid : k5Jet1 (ft2FlatScalar i x) q ∈ k5Overlap i j) :
    k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) =
      k5Jet1 (ft2FlatScalar j x) ![if i.2 = j.2 then q 0 else (q 0)⁻¹,
        if i.1 = j.1 then q 1 else (q 1)⁻¹] := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  obtain ⟨h₁, h₀⟩ := valid
  rw [mg_ft2FlatScalar_jet, mg_ft2FlatScalar_jet]
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
    simp_all [k5Jet1, k5Transition, k5FlipPi, k5FlipKappa, p1Hat, p1Other]
  all_goals repeat' apply And.intro
  all_goals field_simp [*]
  all_goals ring


private theorem mg_flatJet_in_tubeOverlap {δ_C R_C R_hi η : ℝ}
    (hR_hi : 1 < R_hi) (hR_lt : R_hi < R_C) (_hη : 0 < η) (hbd : (1 + R_hi) * η < δ_C)
    {x : MPt} (hx : x ∈ ball (0 : MPt) η) (σ τ : P1P1Chart) {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap R_hi σ τ) :
    k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ supplementTubeOverlap δ_C R_C σ.swap τ.swap := by
  have hR_hi0 : 0 < R_hi := zero_lt_one.trans hR_hi
  have hx_entry : ∀ u : Index, ‖x u‖ < η := fun u =>
    (norm_le_pi_norm x u).trans_lt (mem_ball_zero_iff.mp hx)
  have hjet_in : ∀ (m : K5Chart) (q : K5Dir), ‖q 0‖ < R_hi → ‖q 1‖ < R_hi →
      k5Jet1 (ft2FlatScalar m x) q ∈ k5Tube δ_C R_C := by
    intro m q hq0 hq1
    rw [mg_ft2FlatScalar_jet]
    have hb0 : ‖x (p1Hat m.2, p1Hat m.1) + q 1 * x (p1Hat m.2, p1Other m.1)‖ < δ_C := by
      calc ‖x (p1Hat m.2, p1Hat m.1) + q 1 * x (p1Hat m.2, p1Other m.1)‖
          ≤ ‖x (p1Hat m.2, p1Hat m.1)‖ + ‖q 1 * x (p1Hat m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Hat m.2, p1Hat m.1)‖ + ‖q 1‖ * ‖x (p1Hat m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq1.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    have hb1 : ‖x (p1Other m.2, p1Hat m.1) + q 1 * x (p1Other m.2, p1Other m.1)‖ < δ_C := by
      calc ‖x (p1Other m.2, p1Hat m.1) + q 1 * x (p1Other m.2, p1Other m.1)‖
          ≤ ‖x (p1Other m.2, p1Hat m.1)‖ + ‖q 1 * x (p1Other m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Other m.2, p1Hat m.1)‖ + ‖q 1‖ * ‖x (p1Other m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq1.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    have hb3 : ‖-(x (p1Hat m.2, p1Other m.1) + q 0 * x (p1Other m.2, p1Other m.1))‖ < δ_C := by
      rw [norm_neg]
      calc ‖x (p1Hat m.2, p1Other m.1) + q 0 * x (p1Other m.2, p1Other m.1)‖
          ≤ ‖x (p1Hat m.2, p1Other m.1)‖ + ‖q 0 * x (p1Other m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Hat m.2, p1Other m.1)‖ + ‖q 0‖ * ‖x (p1Other m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq0.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    exact ⟨hb0, hb1, hb3, hq0.trans hR_lt, hq1.trans hR_lt⟩
  have hkov : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ k5Overlap σ.swap τ.swap := by
    have hpos : 0 < R_hi⁻¹ := inv_pos.mpr hR_hi0
    exact ⟨fun h1 => norm_pos_iff.mp (hpos.trans (hp.2.2 h1)),
      fun h2 => norm_pos_iff.mp (hpos.trans (hp.1.2 h2))⟩
  have hq0' : ‖if σ.swap.2 = τ.swap.2 then p.1 else p.1⁻¹‖ < R_hi := by
    split_ifs with h
    · exact hp.1.1
    · have hgt : R_hi⁻¹ < ‖p.1‖ := hp.1.2 h
      have hp1_pos : 0 < ‖p.1‖ := (inv_pos.mpr hR_hi0).trans hgt
      rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp1_pos]
      have := mul_lt_mul_of_pos_right hgt hR_hi0
      rw [inv_mul_cancel₀ hR_hi0.ne'] at this
      linarith
  have hq1' : ‖if σ.swap.1 = τ.swap.1 then p.2 else p.2⁻¹‖ < R_hi := by
    split_ifs with h
    · exact hp.2.1
    · have hgt : R_hi⁻¹ < ‖p.2‖ := hp.2.2 h
      have hp2_pos : 0 < ‖p.2‖ := (inv_pos.mpr hR_hi0).trans hgt
      rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp2_pos]
      have := mul_lt_mul_of_pos_right hgt hR_hi0
      rw [inv_mul_cancel₀ hR_hi0.ne'] at this
      linarith
  refine ⟨hjet_in σ.swap ![p.1, p.2] hp.1.1 hp.2.1, hkov, ?_⟩
  rw [mg_ft2_change σ.swap τ.swap x ![p.1, p.2] hkov]
  exact hjet_in τ.swap _ hq0' hq1'



private theorem mg_dirDomain_eq_ball {R : ℝ} (hR : 0 < R) :
    ft14MoserDirDomain R = ball (0 : K5Dir) R := by
  ext q
  simp only [ft14MoserDirDomain, Set.mem_ofPred_eq, mem_ball_zero_iff, pi_norm_lt_iff hR,
    Fin.forall_fin_two]


private theorem mg_jetLift_eq_sum [MoserGraphHyp T_5_jet_coeff_basic] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk


private theorem mg_residue_restriction (N : ℕ) (a : JetAlgebra (N + 1)) :
    residue N (restriction N a) = residue (N + 1) a := by
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    change residue N (truncate (Nat.le_succ N) (AdjoinRoot.mk (vanishingPolynomial (N + 1)) p)) =
      residue (N + 1) (AdjoinRoot.mk (vanishingPolynomial (N + 1)) p)
    rw [truncate_mk, residue_mk, residue_mk]


private theorem mg_jetCoeffLift_algebraMap [MoserGraphHyp T_5_jet_coeff_basic] [MoserGraphHyp T_5_jet_lift] (N : ℕ) (c : ℂ) :
    jetCoeffLift N (algebraMap ℂ (JetAlgebra N) c) = algebraMap ℂ (JetAlgebra (N + 1)) c := by
  apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2
  intro k _
  rw [(C_5_jet_lift N).2.1, (C_5_jet_coeff_basic N).2.2.2.1, (C_5_jet_coeff_basic (N + 1)).2.2.2.1]


private theorem mg_polyLift_analyticAt [MoserGraphHyp T_5_jet_coeff_basic] [MoserGraphHyp T_holo_osgood] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (0, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => mg_jetLift_eq_sum M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    C_holo_osgood E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  exact (AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := Prod.snd) hc
    analyticAt_snd).fun_mul (analyticAt_fst.pow l)


private theorem mg_lower_four {N : ℕ} (C_prev : GenerationStage N) (x : MPt)
    (h4 : ∀ a₁ b₁ : Bool,
      C_prev.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) :
    ft14MoserFourEval (C_prev.graph (false, false) x) = fun o => algebraMap ℂ (JetAlgebra N) (x o) := by
  have h00 : C_prev.graph (false, false) x ![0, 0] = algebraMap ℂ (JetAlgebra N) (x (0, 0)) := by
    simpa [ft2FlatScalar, p1Hat, p1Other] using h4 false false
  have h10 : C_prev.graph (false, false) x ![1, 0] =
      algebraMap ℂ (JetAlgebra N) (x (0, 0) + x (1, 0)) := by
    simpa [ft2FlatScalar, p1Hat, p1Other] using h4 true false
  have h01 : C_prev.graph (false, false) x ![0, 1] =
      algebraMap ℂ (JetAlgebra N) (x (0, 0) + x (0, 1)) := by
    simpa [ft2FlatScalar, p1Hat, p1Other] using h4 false true
  have h11 : C_prev.graph (false, false) x ![1, 1] =
      algebraMap ℂ (JetAlgebra N) (x (0, 0) + x (1, 0) + x (0, 1) + x (1, 1)) := by
    simpa [ft2FlatScalar, p1Hat, p1Other] using h4 true true
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · change C_prev.graph (false, false) x ![0, 0] = algebraMap ℂ (JetAlgebra N) (x (0, 0))
    exact h00
  · change C_prev.graph (false, false) x ![0, 1] - C_prev.graph (false, false) x ![0, 0] =
      algebraMap ℂ (JetAlgebra N) (x (0, 1))
    rw [h01, h00, ← map_sub]; congr 1; ring
  · change C_prev.graph (false, false) x ![1, 0] - C_prev.graph (false, false) x ![0, 0] =
      algebraMap ℂ (JetAlgebra N) (x (1, 0))
    rw [h10, h00, ← map_sub]; congr 1; ring
  · change C_prev.graph (false, false) x ![1, 1] - C_prev.graph (false, false) x ![1, 0] -
        C_prev.graph (false, false) x ![0, 1] + C_prev.graph (false, false) x ![0, 0] =
      algebraMap ℂ (JetAlgebra N) (x (1, 1))
    rw [h11, h10, h01, h00, ← map_sub, ← map_sub, ← map_add]; congr 1; ring


private theorem mg_lower_hol [MoserGraphHyp T_6_amp_coeff_spatial_deriv] [MoserGraphHyp T_6_jet_coeff_trunc_formula] {N : ℕ} (C_prev : GenerationStage N) (R_prev : SourceStageReadout)
    (hSR : IsSourceStageReadout C_prev R_prev) (hAn : IsAnalyticSourceReadout C_prev R_prev)
    {η R_hi : ℝ} (hη_le : η ≤ R_prev.pointRadius) (hR_pos : 0 < R_hi)
    (hR_le : R_hi ≤ R_prev.directionRadius) (i : K5Chart) :
    JetHolomorphicOn N (fun y : MPt × K5Dir => C_prev.graph i y.1 y.2)
      (ball (0 : MPt) η ×ˢ ft14MoserDirDomain R_hi) := by
  rw [mg_dirDomain_eq_ball hR_pos]
  intro k y hy
  have hy_pt : y.1 ∈ ball (0 : MPt) R_prev.pointRadius := ball_subset_ball hη_le hy.1
  have hy_dir : y.2 ∈ ball (0 : K5Dir) R_prev.directionRadius := ball_subset_ball hR_le hy.2
  have hA : AnalyticAt ℂ (fun p : ℂ × (MPt × K5Dir) => R_prev.lift.graph p.1 i p.2.1 p.2.2) (0, y) :=
    hAn.1 i y.1 hy_pt y.2 (mem_ball_zero_iff.mp hy_dir)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hA.eventually_analyticAt
  have hOn : AnalyticOnNhd ℂ (fun p : ℂ × (MPt × K5Dir) => R_prev.lift.graph p.1 i p.2.1 p.2.2)
      (ball (0 : ℂ) r ×ˢ ball y r) := fun p hp => hball (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2))
  have hcoeffA : AnalyticAt ℂ (fun w : MPt × K5Dir =>
      ampTaylorCoeff (fun ε => R_prev.lift.graph ε i w.1 w.2) k) y :=
    (C_6_amp_coeff_spatial_deriv (MPt × K5Dir) (ball y r) r
      (fun p => R_prev.lift.graph p.1 i p.2.1 p.2.2) isOpen_ball hr hOn).1 k y (mem_ball_self hr)
  have heq : (fun w : MPt × K5Dir => jetCoeff N (C_prev.graph i w.1 w.2) k) =ᶠ[𝓝 y]
      fun w => if k ≤ N then ampTaylorCoeff (fun ε => R_prev.lift.graph ε i w.1 w.2) k else 0 := by
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds (Set.mk_mem_prod hy_pt hy_dir)] with w hw
    rw [hSR.2.2.1.1 i w.1 hw.1 w.2 (mem_ball_zero_iff.mp hw.2), C_6_jet_coeff_trunc_formula]
  have hdiff : DifferentiableAt ℂ (fun w : MPt × K5Dir => jetCoeff N (C_prev.graph i w.1 w.2) k) y := by
    by_cases hk : k ≤ N
    · exact (hcoeffA.differentiableAt.congr_of_eventuallyEq (heq.mono fun w hw => by simpa [hk] using hw))
    · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (heq.mono fun w hw => by simpa [hk] using hw)
  exact hdiff.differentiableWithinAt


private theorem mg_partial_analyticAt {F : ℂ × K5Dir → ℂ} {p : ℂ × K5Dir}
    (hF : AnalyticAt ℂ F p) (v : K5Dir) :
    AnalyticAt ℂ (fun u : ℂ × K5Dir => fderiv ℂ (fun q => F (u.1, q)) u.2 v) p := by
  have hfull : AnalyticAt ℂ (fun u : ℂ × K5Dir => fderiv ℂ F u ((0 : ℂ), v)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp
      (f := fun u => fderiv ℂ F u) hF.fderiv
  refine hfull.congr ?_
  filter_upwards [hF.eventually_analyticAt] with u hu
  have hc : HasFDerivAt (fun q : K5Dir => F (u.1, q))
      ((fderiv ℂ F u).comp (ContinuousLinearMap.inr ℂ ℂ K5Dir)) u.2 :=
    hu.differentiableAt.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2)
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]


private theorem mg_k5Jet1_analyticAt {F : ℂ × K5Dir → ℂ} {p : ℂ × K5Dir}
    (hF : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (fun u : ℂ × K5Dir => k5Jet1 (fun q => F (u.1, q)) u.2) p := by
  have hq : ∀ l : Fin 2, AnalyticAt ℂ (fun u : ℂ × K5Dir => u.2 l) p :=
    fun l => (analyticAt_pi_iff.mp analyticAt_snd) l
  have hd0 := mg_partial_analyticAt hF (Pi.single 0 1)
  have hd1 := mg_partial_analyticAt hF (Pi.single 1 1)
  refine analyticAt_pi_iff.mpr fun m => ?_
  fin_cases m
  · exact hF.fun_sub ((hq 0).fun_mul hd0)
  · exact hd0
  · exact hq 0
  · exact hd1.fun_neg
  · exact hq 1


private theorem mg_k5Jet1_trunc_congr [MoserGraphHyp T_5_jet_coeff_basic] [MoserGraphHyp T_6_amp_coeff_spatial_deriv] [MoserGraphHyp T_6_jet_coeff_trunc_formula] [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) {F G : ℂ × K5Dir → ℂ} {q₀ : K5Dir}
    (hF : AnalyticAt ℂ F (0, q₀)) (hG : AnalyticAt ℂ G (0, q₀))
    (hEq : ∀ᶠ q in 𝓝 q₀, jetTrunc N (fun ε => F (ε, q)) = jetTrunc N (fun ε => G (ε, q))) :
    ∀ᶠ q in 𝓝 q₀,
      jetTruncVec N (fun ε => k5Jet1 (fun u => F (ε, u)) q) =
        jetTruncVec N (fun ε => k5Jet1 (fun u => G (ε, u)) q) := by
  obtain ⟨r₁, hr₁, hbF⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  obtain ⟨r₂, hr₂, hbG⟩ := Metric.mem_nhds_iff.mp hG.eventually_analyticAt
  obtain ⟨r₃, hr₃, hbEq⟩ := Metric.mem_nhds_iff.mp hEq
  let r := min (min r₁ r₂) r₃
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) hr₃
  have hOnF : AnalyticOnNhd ℂ F (ball (0 : ℂ) r ×ˢ ball q₀ r) := fun p hp => hbF (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hp.1).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      ((Metric.mem_ball.mp hp.2).trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have hOnG : AnalyticOnNhd ℂ G (ball (0 : ℂ) r ×ˢ ball q₀ r) := fun p hp => hbG (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hp.1).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      ((Metric.mem_ball.mp hp.2).trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hCF := C_6_amp_coeff_spatial_deriv K5Dir (ball q₀ r) r F isOpen_ball hr hOnF
  have hCG := C_6_amp_coeff_spatial_deriv K5Dir (ball q₀ r) r G isOpen_ball hr hOnG
  refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun q hq => ?_
  have hEq_q : jetTrunc N (fun ε => F (ε, q)) = jetTrunc N (fun ε => G (ε, q)) :=
    hbEq (ball_subset_ball (min_le_right _ _) hq)
  have hder_eq : ∀ v : K5Dir,
      jetTrunc N (fun ε => fderiv ℂ (fun u => F (ε, u)) q v) =
        jetTrunc N (fun ε => fderiv ℂ (fun u => G (ε, u)) q v) := by
    intro v
    apply (C_5_jet_coeff_basic N).2.2.2.2.2
    intro k hk
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula]
    simp only [hk, ↓reduceIte]
    have hF1 : (fun ε => fderiv ℂ (fun u => F (ε, u)) q v) =
        fun ε => iteratedFDeriv ℂ 1 (fun u => F (ε, u)) q ![v] :=
      funext fun ε => (iteratedFDeriv_one_apply (𝕜 := ℂ) (f := fun u => F (ε, u)) (x := q) ![v]).symm
    have hG1 : (fun ε => fderiv ℂ (fun u => G (ε, u)) q v) =
        fun ε => iteratedFDeriv ℂ 1 (fun u => G (ε, u)) q ![v] :=
      funext fun ε => (iteratedFDeriv_one_apply (𝕜 := ℂ) (f := fun u => G (ε, u)) (x := q) ![v]).symm
    rw [hF1, hG1, ← hCF.2 k 1 q hq ![v], ← hCG.2 k 1 q hq ![v]]
    have hcoeff_ev : (fun u => ampTaylorCoeff (fun ε => F (ε, u)) k) =ᶠ[𝓝 q]
        fun u => ampTaylorCoeff (fun ε => G (ε, u)) k := by
      filter_upwards [isOpen_ball.mem_nhds hq] with u hu
      have hju := congrArg (fun a => jetCoeff N a k) (hbEq (ball_subset_ball (min_le_right _ _) hu))
      rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at hju
      simpa only [hk, ↓reduceIte] using hju
    rw [(hcoeff_ev.iteratedFDeriv ℂ 1).eq_of_nhds]
  have hFqA : AnalyticAt ℂ (fun ε => F (ε, q)) 0 :=
    (hOnF (0, q) ⟨mem_ball_self hr, hq⟩).comp (f := fun ε : ℂ => (ε, q))
      (analyticAt_id.prod analyticAt_const)
  have hGqA : AnalyticAt ℂ (fun ε => G (ε, q)) 0 :=
    (hOnG (0, q) ⟨mem_ball_self hr, hq⟩).comp (f := fun ε : ℂ => (ε, q))
      (analyticAt_id.prod analyticAt_const)
  have hFd0A : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => F (ε, u)) q (Pi.single 0 1)) 0 :=
    (mg_partial_analyticAt (hOnF (0, q) ⟨mem_ball_self hr, hq⟩) (Pi.single 0 1)).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have hGd0A : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => G (ε, u)) q (Pi.single 0 1)) 0 :=
    (mg_partial_analyticAt (hOnG (0, q) ⟨mem_ball_self hr, hq⟩) (Pi.single 0 1)).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have hFd1A : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => F (ε, u)) q (Pi.single 1 1)) 0 :=
    (mg_partial_analyticAt (hOnF (0, q) ⟨mem_ball_self hr, hq⟩) (Pi.single 1 1)).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have hGd1A : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => G (ε, u)) q (Pi.single 1 1)) 0 :=
    (mg_partial_analyticAt (hOnG (0, q) ⟨mem_ball_self hr, hq⟩) (Pi.single 1 1)).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  funext m
  fin_cases m
  · show jetTrunc N (fun ε => F (ε, q) - q 0 * fderiv ℂ (fun u => F (ε, u)) q (Pi.single 0 1)) =
      jetTrunc N (fun ε => G (ε, q) - q 0 * fderiv ℂ (fun u => G (ε, u)) q (Pi.single 0 1))
    rw [ft14j_jetTrunc_sub N hFqA (analyticAt_const.fun_mul hFd0A),
      ft14j_jetTrunc_sub N hGqA (analyticAt_const.fun_mul hGd0A),
      ft14j_jetTrunc_mul N (f := fun _ => q 0) analyticAt_const hFd0A,
      ft14j_jetTrunc_mul N (f := fun _ => q 0) analyticAt_const hGd0A,
      hEq_q, hder_eq (Pi.single 0 1)]
  · exact hder_eq (Pi.single 0 1)
  · rfl
  · show jetTrunc N (fun ε => -fderiv ℂ (fun u => F (ε, u)) q (Pi.single 1 1)) =
      jetTrunc N (fun ε => -fderiv ℂ (fun u => G (ε, u)) q (Pi.single 1 1))
    rw [ft14j_jetTrunc_neg N hFd1A, ft14j_jetTrunc_neg N hGd1A, hder_eq (Pi.single 1 1)]
  · rfl


private theorem mg_lower_fiveCoord_and_action [MoserGraphHyp T_5_jet_coeff_basic] [MoserGraphHyp T_6_amp_coeff_spatial_deriv] [MoserGraphHyp T_6_jet_coeff_trunc_formula] [MoserGraphHyp T_6_jet_multivariate_comp_inner] [MoserGraphHyp T_6_jet_multivariate_comp_lift] [MoserGraphHyp T_6_jet_multivariate_comp_vec] [MoserGraphHyp T_6_jet_trunc_lift] [MoserGraphHyp T_6_jet_trunc_residue] [MoserGraphHyp T_holo_osgood] [MoserGraphHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ}
    (C_prev : GenerationStage N) (R_prev : SourceStageReadout)
    (hSR : IsSourceStageReadout C_prev R_prev) (hAn : IsAnalyticSourceReadout C_prev R_prev)
    (hfin : IsFiniteContactStage C_prev)
    (hFlatPt : ∀ i j, ∀ z ∈ C_prev.overlap i j,
      (fun q => residue N (C_prev.point i j z q)) = k5Transition i j z)
    {δ_C R_C R_hi η : ℝ} (hR_hi : 1 < R_hi) (hR_lt : R_hi < R_C)
    (hR_le : R_hi ≤ R_prev.directionRadius) (hη : 0 < η) (hη_le : η ≤ R_prev.pointRadius)
    (hbd : (1 + R_hi) * η < δ_C)
    (hov_C : ∀ i j, supplementTubeOverlap δ_C R_C i j ⊆ C_prev.overlap i j)
    {x : MPt} (hx : x ∈ ball (0 : MPt) η)
    (hFlatG : ∀ i : K5Chart, ∀ q : K5Dir, residue N (C_prev.graph i x q) = ft2FlatScalar i x q)
    (hhol_x : ∀ i : K5Chart, JetHolomorphicOn N (C_prev.graph i x) (ball (0 : K5Dir) R_hi))
    (σ τ : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R_hi σ τ) :
    let F := ft14MoserOfLower (fun i => C_prev.graph i x)
    jetTruncVec N (fun ε => ft14MoserTrialImage C_prev F σ.swap τ.swap (ε, ![p.1, p.2])) =
      jetTruncVec N (fun ε => ft14MoserTrialTarget C_prev F σ.swap τ.swap (ε, ![p.1, p.2])) ∧
    FT14MoserScalarActionAt C_prev (fun i => C_prev.graph i x) σ τ p := by
  intro F
  let i := σ.swap
  let j := τ.swap
  let q : K5Dir := ![p.1, p.2]
  have hR_hi0 : 0 < R_hi := zero_lt_one.trans hR_hi
  have hxR : x ∈ ball (0 : MPt) R_prev.pointRadius := ball_subset_ball hη_le hx
  have hq_norm : ‖q‖ < R_hi :=
    (pi_norm_lt_iff hR_hi0).2 fun l => by fin_cases l; exact hp.1.1; exact hp.2.1
  have hq_ball : q ∈ ball (0 : K5Dir) R_hi := mem_ball_zero_iff.2 hq_norm
  have hq_dir : q ∈ ball (0 : K5Dir) R_prev.directionRadius := ball_subset_ball hR_le hq_ball
  let G_lift : K5Chart → ℂ × K5Dir → ℂ := fun m v => R_prev.lift.graph v.1 m x v.2
  have hG_A : ∀ m, ∀ u ∈ ball (0 : K5Dir) R_hi, AnalyticAt ℂ (G_lift m) (0, u) := fun m u hu =>
    AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => R_prev.lift.graph v.1 m v.2.1 v.2.2)
      (f := fun v : ℂ × K5Dir => (v.1, x, v.2))
      (hAn.1 m x hxR u (mem_ball_zero_iff.mp (ball_subset_ball hR_le hu)))
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
  have hF_A : ∀ m, ∀ u ∈ ball (0 : K5Dir) R_hi, AnalyticAt ℂ (F m) (0, u) := fun m u hu =>
    mg_polyLift_analyticAt isOpen_ball (C_prev.graph m x) (hhol_x m) hu
  have hFG_trunc : ∀ m, ∀ u ∈ ball (0 : K5Dir) R_hi,
      jetTrunc N (fun ε => F m (ε, u)) = jetTrunc N (fun ε => G_lift m (ε, u)) := fun m u hu => by
    have hL : jetTrunc N (fun ε => F m (ε, u)) = C_prev.graph m x u :=
      C_6_jet_trunc_lift N (C_prev.graph m x u)
    have hR : jetTrunc N (fun ε => G_lift m (ε, u)) = C_prev.graph m x u :=
      (hSR.2.2.1.1 m x hxR u (mem_ball_zero_iff.mp (ball_subset_ball hR_le hu))).symm
    exact hL.trans hR.symm
  have hF0_eq : ∀ m, (fun u => F m (0, u)) = ft2FlatScalar m x := fun m => funext fun u => by
    show jetLift N (C_prev.graph m x u) 0 = ft2FlatScalar m x u
    rw [ft14j_jetLift_zero, hFlatG m u]
  have hG0_ev : ∀ m, ∀ u ∈ ball (0 : K5Dir) R_hi, (fun u' => G_lift m (0, u')) =ᶠ[𝓝 u] ft2FlatScalar m x :=
    fun m u hu => Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun u' hu' => by
      have hr := congrArg (residue N) (hFG_trunc m u' hu')
      rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
      exact hr.symm.trans (congrFun (hF0_eq m) u')
  have hz0_eq : k5Jet1 (fun u => G_lift i (0, u)) q = k5Jet1 (ft2FlatScalar i x) q := by
    unfold k5Jet1
    rw [(hG0_ev i q hq_ball).self_of_nhds, (hG0_ev i q hq_ball).fderiv_eq]
  have hz0_ov : k5Jet1 (ft2FlatScalar i x) q ∈ C_prev.overlap i j :=
    hov_C i j (mg_flatJet_in_tubeOverlap hR_hi hR_lt hη hbd hx σ τ hp)
  have hz0_ov_G : k5Jet1 (R_prev.lift.graph 0 i x) q ∈ C_prev.overlap i j := by
    change k5Jet1 (fun u => G_lift i (0, u)) q ∈ C_prev.overlap i j
    rwa [hz0_eq]
  -- Extract raw transition `φ` from `R_prev.lift.raw`
  let φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
    fun ε a b w => match R_prev.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ a b w
  have hφ_A : AnalyticAt ℂ (fun v : ℂ × P9Pt => φ v.1 i j v.2) (0, k5Jet1 (ft2FlatScalar i x) q) :=
    analyticAt_pi_iff.mpr fun d => (hSR.2.2.2.2 i j _ hz0_ov d).1
  have hPt_A : AnalyticAt ℂ (fun v : ℂ × P9Pt => ft4PolyTransition C_prev.point v.1 i j v.2)
      (0, k5Jet1 (ft2FlatScalar i x) q) :=
    analyticAt_pi_iff.mpr fun d =>
      mg_polyLift_analyticAt (hfin.2.1 i j).1 (fun w => C_prev.point i j w d)
        (hfin.2.2.2.2.1 i j d) hz0_ov
  have hPt_φ_trunc : ∀ᶠ w in 𝓝 (k5Jet1 (ft2FlatScalar i x) q),
      jetTruncVec N (fun ε => ft4PolyTransition C_prev.point ε i j w) =
        jetTruncVec N (fun ε => φ ε i j w) :=
    Filter.eventually_of_mem ((hfin.2.1 i j).1.mem_nhds hz0_ov) fun w hw => funext fun d =>
      (C_6_jet_trunc_lift N (C_prev.point i j w d)).trans (hSR.2.2.2.2 i j w hw d).2
  let Xi : ℂ → P9Pt := fun ε => k5Jet1 (fun u => F i (ε, u)) q
  let Yi : ℂ → P9Pt := fun ε => k5Jet1 (fun u => G_lift i (ε, u)) q
  have hXi_A : AnalyticAt ℂ Xi 0 :=
    (mg_k5Jet1_analyticAt (hF_A i q hq_ball)).comp (f := fun ε : ℂ => (ε, q))
      (analyticAt_id.prod analyticAt_const)
  have hYi_A : AnalyticAt ℂ Yi 0 :=
    (mg_k5Jet1_analyticAt (hG_A i q hq_ball)).comp (f := fun ε : ℂ => (ε, q))
      (analyticAt_id.prod analyticAt_const)
  have hXi0 : Xi 0 = k5Jet1 (ft2FlatScalar i x) q := by
    show k5Jet1 (fun u => F i (0, u)) q = _; rw [hF0_eq i]
  have hXiYi : jetTruncVec N Xi = jetTruncVec N Yi :=
    (mg_k5Jet1_trunc_congr N (hF_A i q hq_ball) (hG_A i q hq_ball)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hq_ball) (hFG_trunc i))).self_of_nhds
  -- Step 1: LHS image truncation agrees with `R_prev` raw image truncation
  have hImg_eq : jetTruncVec N (fun ε => ft14MoserTrialImage C_prev F i j (ε, q)) =
      jetTruncVec N (fun ε => φ ε i j (Yi ε)) := by
    refine C_6_jet_multivariate_comp_vec (Fin 5) (Fin 5) N
      (fun v => ft4PolyTransition C_prev.point v.1 i j v.2)
      (fun v => φ v.1 i j v.2) Xi Yi hXi_A hYi_A ?_ ?_ ?_ hXiYi
    · rw [hXi0]; exact hPt_A
    · rw [hXi0]; exact hφ_A
    · rw [hXi0]; exact hPt_φ_trunc
  -- Step 2: `R_prev` transition clause gives raw image = raw target
  have hRaw_eq : jetTruncVec N (fun ε => φ ε i j (Yi ε)) =
      jetTruncVec N (fun ε => k5Jet1 (fun u => G_lift j (ε, u)) ![φ ε i j (Yi ε) 2, φ ε i j (Yi ε) 4]) := by
    funext m
    change jetTrunc N (fun ε => φ ε i j (Yi ε) m) =
      jetTrunc N (fun ε => k5Jet1 (fun u => G_lift j (ε, u)) ![φ ε i j (Yi ε) 2, φ ε i j (Yi ε) 4] m)
    have h := hSR.2.2.1.2.2.1 i j x hxR q (mem_ball_zero_iff.mp hq_dir) hz0_ov_G m
    have hR : (fun ε => match R_prev.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) =>
            k5Jet1 (R_prev.lift.graph ε j x) (k5DirProj (ψ i j) (R_prev.lift.graph ε i x) q) m) =
        fun ε => k5Jet1 (fun u => G_lift j (ε, u)) ![φ ε i j (Yi ε) 2, φ ε i j (Yi ε) 4] m := by
      funext ε
      dsimp only [φ, Yi, G_lift]
      rcases hraw : R_prev.lift.raw ε with ⟨_, _, ψ, _, _, _, _, _, _, _, _⟩
      rfl
    rw [← hR]
    exact h
  -- Step 3: Target angle at `ε = 0` lies in `ball 0 R_hi`
  let Q_F : ℂ → K5Dir := fun ε => ![ft14MoserTrialImage C_prev F i j (ε, q) 2,
    ft14MoserTrialImage C_prev F i j (ε, q) 4]
  let Q_G : ℂ → K5Dir := fun ε => ![φ ε i j (Yi ε) 2, φ ε i j (Yi ε) 4]
  have hQF_A : AnalyticAt ℂ Q_F 0 := by
    have hImgA : AnalyticAt ℂ (fun ε => ft14MoserTrialImage C_prev F i j (ε, q)) 0 :=
      (hXi0 ▸ hPt_A).comp (f := fun ε => (ε, Xi ε)) (analyticAt_id.prod hXi_A)
    exact analyticAt_pi_iff.mpr fun l => by
      fin_cases l
      · exact (analyticAt_pi_iff.mp hImgA) 2
      · exact (analyticAt_pi_iff.mp hImgA) 4
  have hQG_A : AnalyticAt ℂ Q_G 0 := by
    have hPhiA : AnalyticAt ℂ (fun ε => φ ε i j (Yi ε)) 0 :=
      (hz0_eq ▸ hφ_A).comp (f := fun ε => (ε, Yi ε)) (analyticAt_id.prod hYi_A)
    exact analyticAt_pi_iff.mpr fun l => by
      fin_cases l
      · exact (analyticAt_pi_iff.mp hPhiA) 2
      · exact (analyticAt_pi_iff.mp hPhiA) 4
  have hQF_QG : jetTruncVec N Q_F = jetTruncVec N Q_G := by
    funext l
    fin_cases l
    · exact congrFun hImg_eq 2
    · exact congrFun hImg_eq 4
  have hQF0_in : Q_F 0 ∈ ball (0 : K5Dir) R_hi := by
    have h0 : ft14MoserTrialImage C_prev F i j (0, q) = k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) := by
      funext d
      show jetLift N (C_prev.point i j (Xi 0) d) 0 = k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) d
      rw [hXi0, ft14j_jetLift_zero]
      exact congrFun (hFlatPt i j _ hz0_ov) d
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff hR_hi0).2 fun l => ?_
    have h2 : Q_F 0 0 = if i.2 = j.2 then p.1 else p.1⁻¹ := by
      show ft14MoserTrialImage C_prev F i j (0, q) 2 = _
      rw [h0, mg_k5Transition_2]; rfl
    have h4 : Q_F 0 1 = if i.1 = j.1 then p.2 else p.2⁻¹ := by
      show ft14MoserTrialImage C_prev F i j (0, q) 4 = _
      rw [h0, mg_k5Transition_4]; rfl
    fin_cases l
    · change ‖Q_F 0 0‖ < R_hi
      rw [h2]
      split_ifs with h
      · exact hp.1.1
      · have hgt : R_hi⁻¹ < ‖p.1‖ := hp.1.2 h
        have hp1_pos : 0 < ‖p.1‖ := (inv_pos.mpr hR_hi0).trans hgt
        rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp1_pos]
        have := mul_lt_mul_of_pos_right hgt hR_hi0
        rw [inv_mul_cancel₀ hR_hi0.ne'] at this; linarith
    · change ‖Q_F 0 1‖ < R_hi
      rw [h4]
      split_ifs with h
      · exact hp.2.1
      · have hgt : R_hi⁻¹ < ‖p.2‖ := hp.2.2 h
        have hp2_pos : 0 < ‖p.2‖ := (inv_pos.mpr hR_hi0).trans hgt
        rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp2_pos]
        have := mul_lt_mul_of_pos_right hgt hR_hi0
        rw [inv_mul_cancel₀ hR_hi0.ne'] at this; linarith
  -- Step 4: RHS target truncation agrees with `R_prev` raw target truncation
  have hTar_eq : jetTruncVec N (fun ε => ft14MoserTrialTarget C_prev F i j (ε, q)) =
      jetTruncVec N (fun ε => k5Jet1 (fun u => G_lift j (ε, u)) (Q_G ε)) :=
    C_6_jet_multivariate_comp_vec (Fin 2) (Fin 5) N
      (fun v => k5Jet1 (fun u => F j (v.1, u)) v.2)
      (fun v => k5Jet1 (fun u => G_lift j (v.1, u)) v.2) Q_F Q_G hQF_A hQG_A
      (mg_k5Jet1_analyticAt (hF_A j (Q_F 0) hQF0_in))
      (mg_k5Jet1_analyticAt (hG_A j (Q_F 0) hQF0_in))
      (mg_k5Jet1_trunc_congr N (hF_A j (Q_F 0) hQF0_in) (hG_A j (Q_F 0) hQF0_in)
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hQF0_in) (hFG_trunc j)))
      hQF_QG
  have hFive : jetTruncVec N (fun ε => ft14MoserTrialImage C_prev F i j (ε, q)) =
      jetTruncVec N (fun ε => ft14MoserTrialTarget C_prev F i j (ε, q)) :=
    hImg_eq.trans (hRaw_eq.trans hTar_eq.symm)
  refine ⟨hFive, ?_, ?_⟩
  · -- `ft14MoserStageBody N Z ∈ C_prev.overlap i j`
    have hZbody : ft14MoserStageBody N (ft14MoserGraphPoint (C_prev.graph i x) p) =
        k5Jet1 (ft2FlatScalar i x) q := by
      funext d
      show residue N (jetTrunc N (fun ε => Xi ε d)) = _
      rw [C_6_jet_trunc_residue, hXi0]
    rw [hZbody]
    exact hz0_ov
  · -- `ft14MoserScalarEval (C_prev.graph j x) (W 2) (W 4) = W 0 + W 2 * W 1`
    let Z := ft14MoserGraphPoint (C_prev.graph i x) p
    let W := ft14MoserStageEval N (C_prev.point i j) Z
    have hW_eq : W = jetTruncVec N (fun ε => ft14MoserTrialImage C_prev F i j (ε, q)) := by
      funext d
      have hcomp := C_6_jet_multivariate_comp_lift (Fin 5) N
        (fun v : ℂ × P9Pt => ft4PolyTransition C_prev.point v.1 i j v.2 d) Xi hXi_A
        ((analyticAt_pi_iff.mp (hXi0 ▸ hPt_A)) d)
      change jetTrunc N (fun ε => jetLift N (C_prev.point i j (fun s => jetLift N (Z s) ε) d) ε) =
        jetTrunc N (fun ε => ft4PolyTransition C_prev.point ε i j (Xi ε) d)
      rw [hcomp]
      congr 1
      funext ε
      exact congrArg (fun a => jetLift N a ε)
        (C_6_jet_trunc_lift N (C_prev.point i j (fun s => jetLift N (Z s) ε) d)).symm
    have hW_tar : W = jetTruncVec N (fun ε => ft14MoserTrialTarget C_prev F i j (ε, q)) :=
      hW_eq.trans hFive
    have hTarA : AnalyticAt ℂ (fun ε => ft14MoserTrialTarget C_prev F i j (ε, q)) 0 :=
      (mg_k5Jet1_analyticAt (hF_A j (Q_F 0) hQF0_in)).comp (f := fun ε => (ε, Q_F ε))
        (analyticAt_id.prod hQF_A)
    have hW_rhs : W 0 + W 2 * W 1 = jetTrunc N (fun ε => F j (ε, Q_F ε)) := by
      rw [hW_tar]
      have h0A := (analyticAt_pi_iff.mp hTarA) 0
      have h1A := (analyticAt_pi_iff.mp hTarA) 1
      have h2A := (analyticAt_pi_iff.mp hTarA) 2
      show jetTrunc N (fun ε => ft14MoserTrialTarget C_prev F i j (ε, q) 0) +
          jetTrunc N (fun ε => ft14MoserTrialTarget C_prev F i j (ε, q) 2) *
          jetTrunc N (fun ε => ft14MoserTrialTarget C_prev F i j (ε, q) 1) = _
      rw [← ft14j_jetTrunc_mul N h2A h1A, ← ft14j_jetTrunc_add N h0A (h2A.fun_mul h1A)]
      congr 1
      funext ε
      change (F j (ε, Q_F ε) - Q_F ε 0 * fderiv ℂ (fun p => F j (ε, p)) (Q_F ε) (Pi.single 0 1)) +
        Q_F ε 0 * fderiv ℂ (fun p => F j (ε, p)) (Q_F ε) (Pi.single 0 1) = F j (ε, Q_F ε)
      exact sub_add_cancel _ _
    have hEval_lhs : ft14MoserScalarEval (C_prev.graph j x) (W 2) (W 4) =
        jetTrunc N (fun ε => F j (ε, Q_F ε)) := by
      let Q_W : ℂ → K5Dir := fun ε => ![jetLift N (W 2) ε, jetLift N (W 4) ε]
      have hQW_A : AnalyticAt ℂ Q_W 0 := by
        refine analyticAt_pi_iff.mpr fun l => ?_
        fin_cases l
        · change AnalyticAt ℂ (fun ε => jetLift N (W 2) ε) 0
          have he : (fun ε => jetLift N (W 2) ε) =
              fun ε => ∑ m ∈ Finset.range (N + 1), jetCoeff N (W 2) m * ε ^ m :=
            funext (mg_jetLift_eq_sum N (W 2))
          rw [he]; exact Finset.analyticAt_fun_sum _ fun m _ => analyticAt_const.fun_mul (analyticAt_id.pow m)
        · change AnalyticAt ℂ (fun ε => jetLift N (W 4) ε) 0
          have he : (fun ε => jetLift N (W 4) ε) =
              fun ε => ∑ m ∈ Finset.range (N + 1), jetCoeff N (W 4) m * ε ^ m :=
            funext (mg_jetLift_eq_sum N (W 4))
          rw [he]; exact Finset.analyticAt_fun_sum _ fun m _ => analyticAt_const.fun_mul (analyticAt_id.pow m)
      have hQW_QF : jetTruncVec N Q_W = jetTruncVec N Q_F := by
        funext l
        fin_cases l
        · exact (C_6_jet_trunc_lift N (W 2)).trans (congrFun hW_eq 2)
        · exact (C_6_jet_trunc_lift N (W 4)).trans (congrFun hW_eq 4)
      have hQ0_eq : Q_W 0 = Q_F 0 := by
        funext l
        have hc := congrArg (residue N) (congrFun hQW_QF l)
        change residue N (jetTrunc N (fun ε => Q_W ε l)) =
          residue N (jetTrunc N (fun ε => Q_F ε l)) at hc
        rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hc
        exact hc
      exact C_6_jet_multivariate_comp_inner (Fin 2) N (F j) Q_W Q_F hQW_A hQF_A
        (hQ0_eq.symm ▸ hF_A j (Q_F 0) hQF0_in) hQW_QF
    exact hEval_lhs.trans hW_rhs.symm



private theorem mg_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]


private theorem mg_cutoff_eq_of_mem {M : ℕ} (r : ℝ)
    (f' : K5Chart → MPt → K5Dir → JetAlgebra M) (i : K5Chart) (x : MPt) {q : K5Dir}
    (hq : q ∈ ball (0 : K5Dir) r) :
    ft14MoserCutoffGraph r f' i x q = f' i x q := by
  simp only [ft14MoserCutoffGraph, hq, ite_true]


private theorem mg_cutoff_k5Jet1_eq {M : ℕ} (r : ℝ)
    (f' : K5Chart → MPt → K5Dir → JetAlgebra M) (ε : ℂ) (i : K5Chart) (x : MPt) {q : K5Dir}
    (hq : q ∈ ball (0 : K5Dir) r) :
    k5Jet1 (ft4GraphLift (ft14MoserCutoffGraph r f') ε i x) q = k5Jet1 (ft4GraphLift f' ε i x) q := by
  have hev : ft4GraphLift (ft14MoserCutoffGraph r f') ε i x =ᶠ[𝓝 q] ft4GraphLift f' ε i x :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun u hu => by
      show jetLift M (ft14MoserCutoffGraph r f' i x u) ε = jetLift M (f' i x u) ε
      rw [mg_cutoff_eq_of_mem r f' i x hu]
  unfold k5Jet1
  rw [hev.self_of_nhds, Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev]


private theorem mg_cutoff_trialMetric_eq {M : ℕ} {r : ℝ} (hr : 1 < r)
    (f' : K5Chart → MPt → K5Dir → JetAlgebra M) (ε : ℂ) (y : MPt) :
    trialMetricOfGraph (fun e => ft4GraphLift (ft14MoserCutoffGraph r f') e (false, false)) ε y =
      trialMetricOfGraph (fun e => ft4GraphLift f' e (false, false)) ε y := by
  have hcov : ∀ j : Fin 9,
      nineGraphCovectors (ft4GraphLift (ft14MoserCutoffGraph r f') ε (false, false)) y j =
        nineGraphCovectors (ft4GraphLift f' ε (false, false)) y j := by
    intro j
    have hqj : (![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈ ball (0 : K5Dir) r :=
      mem_ball_zero_iff.2 ((mg_grid_norm_le_one j).trans_lt hr)
    have hfun : (fun x' => ft4GraphLift (ft14MoserCutoffGraph r f') ε (false, false) x'
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =
        fun x' => ft4GraphLift f' ε (false, false) x'
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
      funext fun x' => by
        show jetLift M (ft14MoserCutoffGraph r f' (false, false) x' _) ε =
          jetLift M (f' (false, false) x' _) ε
        rw [mg_cutoff_eq_of_mem r f' (false, false) x' hqj]
    funext a
    show fderiv ℂ (fun x' => ft4GraphLift (ft14MoserCutoffGraph r f') ε (false, false) x' _) y
        (Pi.single a 1) =
      fderiv ℂ (fun x' => ft4GraphLift f' ε (false, false) x' _) y (Pi.single a 1)
    rw [hfun]
  unfold trialMetricOfGraph trialNineDirectionCoefficients trialNineDirectionSystem
  simp_rw [hcov]


private theorem mg_k5Jet1_continuous [MoserGraphHyp T_5_jet_coeff_basic] {M : ℕ} (f' : K5Chart → MPt → K5Dir → JetAlgebra M)
    {d r : ℝ} (i : K5Chart) {x : MPt} {q : K5Dir}
    (hx : x ∈ ball (0 : MPt) d) (hq : q ∈ ball (0 : K5Dir) r)
    (hhol : JetHolomorphicOn M (fun u : MPt × K5Dir => f' i u.1 u.2)
      (ball (0 : MPt) d ×ˢ ball (0 : K5Dir) r)) :
    Continuous fun ε : ℂ => k5Jet1 (ft4GraphLift f' ε i x) q := by
  have hd_l : ∀ l : ℕ, DifferentiableAt ℂ (fun u : K5Dir => jetCoeff M (f' i x u) l) q := by
    intro l
    have h1 : DifferentiableAt ℂ (fun p : MPt × K5Dir => jetCoeff M (f' i p.1 p.2) l) (x, q) :=
      (hhol l).differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds (Set.mk_mem_prod hx hq))
    exact DifferentiableAt.comp
      (g := fun p : MPt × K5Dir => jetCoeff M (f' i p.1 p.2) l)
      (f := fun u : K5Dir => (x, u)) q h1 ((differentiableAt_const x).prodMk differentiableAt_id)
  have hfd_eq : ∀ (ε : ℂ) (v : K5Dir),
      fderiv ℂ (ft4GraphLift f' ε i x) q v =
        ∑ l ∈ Finset.range (M + 1), fderiv ℂ (fun u : K5Dir => jetCoeff M (f' i x u) l) q v *
          ε ^ l := by
    intro ε v
    have hsum : HasFDerivAt (fun u : K5Dir => ∑ l ∈ Finset.range (M + 1),
          jetCoeff M (f' i x u) l * ε ^ l)
        (∑ l ∈ Finset.range (M + 1),
          (fderiv ℂ (fun u : K5Dir => jetCoeff M (f' i x u) l) q).smulRight (ε ^ l) |>.comp
            (ContinuousLinearMap.id ℂ K5Dir)) q := by
      refine HasFDerivAt.fun_sum fun l _ => ?_
      have h1 := ((hd_l l).hasFDerivAt.mul_const (ε ^ l))
      convert h1 using 1
      ext w
      simp [mul_comm]
    have hfun : ft4GraphLift f' ε i x =
        fun u => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f' i x u) l * ε ^ l :=
      funext fun u => mg_jetLift_eq_sum M (f' i x u) ε
    rw [hfun, hsum.fderiv]
    simp [mul_comm]
  have hval_cont : Continuous fun ε : ℂ => ft4GraphLift f' ε i x q := by
    have hfun : (fun ε : ℂ => ft4GraphLift f' ε i x q) =
        fun ε => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f' i x q) l * ε ^ l :=
      funext fun ε => mg_jetLift_eq_sum M (f' i x q) ε
    rw [hfun]
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_pow l)
  have hder_cont : ∀ v : K5Dir, Continuous fun ε : ℂ => fderiv ℂ (ft4GraphLift f' ε i x) q v := by
    intro v
    simp_rw [hfd_eq _ v]
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_pow l)
  refine continuous_pi fun m => ?_
  fin_cases m
  · show Continuous fun ε : ℂ =>
        ft4GraphLift f' ε i x q - q 0 * fderiv ℂ (ft4GraphLift f' ε i x) q (Pi.single 0 1)
    exact hval_cont.sub (continuous_const.mul (hder_cont (Pi.single 0 1)))
  · exact hder_cont (Pi.single 0 1)
  · exact continuous_const
  · exact (hder_cont (Pi.single 1 1)).neg
  · exact continuous_const


private theorem mg_sign_norm (i : K5Chart) : ‖ft2Sign i‖ = 1 := by
  unfold ft2Sign
  split_ifs <;> simp


private theorem mg_rayBase_norm_le {δ R' : ℝ} (hδ : 0 < δ) (hR' : 0 ≤ R')
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ R') :
    ‖ft2RayBase i z‖ ≤ (1 + R') * δ := by
  obtain ⟨h0, h1, h3, -, h4⟩ := hz
  have hbound : 0 ≤ (1 + R') * δ := by positivity
  refine (pi_norm_le_iff_of_nonneg hbound).2 fun u => ?_
  have hc0 : ‖z 0 + z 4 * z 3‖ ≤ (1 + R') * δ := by
    calc ‖z 0 + z 4 * z 3‖ ≤ ‖z 0‖ + ‖z 4 * z 3‖ := norm_add_le _ _
      _ = ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := by rw [norm_mul]
      _ ≤ δ + R' * δ := add_le_add h0.le (mul_le_mul h4.le h3.le (norm_nonneg _) hR')
      _ = (1 + R') * δ := by ring
  have hc1 : ‖z 1‖ ≤ (1 + R') * δ := by nlinarith
  have hc2 : ‖-z 3‖ ≤ (1 + R') * δ := by rw [norm_neg]; nlinarith
  have hc3 : ‖(0 : ℂ)‖ ≤ (1 + R') * δ := by rw [norm_zero]; exact hbound
  unfold ft2RayBase ft2Coord
  split_ifs <;> assumption


private theorem mg_rayDir_norm_le {δ R' : ℝ} (hR' : 1 ≤ R')
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ R') :
    ‖ft2RayDir i z‖ ≤ R' ^ 2 := by
  obtain ⟨-, -, -, h2, h4⟩ := hz
  have hR'0 : 0 ≤ R' := by linarith
  have hbound : 0 ≤ R' ^ 2 := by positivity
  unfold ft2RayDir
  rw [norm_smul, mg_sign_norm, one_mul]
  refine (pi_norm_le_iff_of_nonneg hbound).2 fun u => ?_
  have hc0 : ‖z 2 * z 4‖ ≤ R' ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul h2.le h4.le (norm_nonneg _) hR'0
  have hc1 : ‖-z 4‖ ≤ R' ^ 2 := by rw [norm_neg]; nlinarith
  have hc2 : ‖-z 2‖ ≤ R' ^ 2 := by rw [norm_neg]; nlinarith
  have hc3 : ‖(1 : ℂ)‖ ≤ R' ^ 2 := by rw [norm_one]; nlinarith
  unfold ft2Coord
  split_ifs <;> assumption



private theorem ft14_stepMoserGraphSupply_of_step [MoserGraphHyp T_5_ideal_calculus] [MoserGraphHyp T_5_flat_charts_cocycle] [MoserGraphHyp T_5_flat_charts_contact] [MoserGraphHyp T_5_jet_coeff_basic] [MoserGraphHyp T_5_jet_lift] [MoserGraphHyp T_6_amp_coeff_spatial_deriv] [MoserGraphHyp T_6_jet_coeff_trunc_formula] [MoserGraphHyp T_6_jet_multivariate_comp_inner] [MoserGraphHyp T_6_jet_multivariate_comp_lift] [MoserGraphHyp T_6_jet_multivariate_comp_vec] [MoserGraphHyp T_6_jet_trunc_lift] [MoserGraphHyp T_6_jet_trunc_residue] [MoserGraphHyp T_holo_osgood] [MoserGraphHyp T_5_ft14_step_jet_calculus_v1]
    (hMoserStep : FT14LocalTrialGraphAndNullMetricStepSpec)
    {P : GenerationPresentation} (hP : IsGenerationPresentation P) :
    FT14StepMoserGraphSupply P := by
  intro N C_prev R_prev r_cap hr_cap hSR hAn hfin_prev hpt_prev hFlatPt_prev
    hFlatGC_all hNorm4C δ r S hδ hr hS_ch hS_ov hS_sub hfin_S hpt_S hlog_S hcg_S
  -- Step 1: Call `hMoserStep` on `(C_prev, S)`
  have hholLogs : ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ S.overlap j i,
      AnalyticAt ℂ (S.logCoeff i j (m + 1)) y := by
    intro i j _ m _ y hy
    obtain ⟨hzero, hdown, _⟩ := C_5_ideal_calculus 5 k5NormalIdx (S.overlap j i) (hfin_S.2.1 j i).1
    exact (hzero _).1 (hdown 0 _ (hdown 1 _ (hdown 2 _ (hcg_S i j (m + 1))))) y hy
  obtain ⟨δ_M, R₀, hδ_M, hR₀, hNext⟩ := hMoserStep P hP.2.2.1 N C_prev S hfin_prev hfin_S hS_sub
    (fun i j hij z hz => funext fun q => hpt_S i j hij z hz q)
    (fun i j hij z hz => funext fun q => hpt_prev i j hij z hz q)
    hlog_S hholLogs hFlatPt_prev
  -- Step 2: Extract tube for `C_prev` and neighborhood for `hFlatGC_all` / `hNorm4C`
  obtain ⟨δ_C, R_C, hδ_C, hR_C, _, hov_C⟩ := mg_tube_of_finiteContactStage hfin_prev
  obtain ⟨η_flat, hη_flat, hflat_ball⟩ := Metric.mem_nhds_iff.mp (hFlatGC_all.and hNorm4C)
  -- Step 3: Choose `R_hi`, `r_dir`, `η` strictly inside all bounds
  have hR_prev_dir : 1 < R_prev.directionRadius := hSR.2.1
  have hR_prev_pt : 0 < R_prev.pointRadius := hSR.1
  let R_max : ℝ := min (min R₀ R_prev.directionRadius) (min R_C r)
  have hR_max : 1 < R_max := lt_min (lt_min hR₀ hR_prev_dir) (lt_min hR_C hr)
  let R_hi : ℝ := (1 + R_max) / 2
  have hR_hi1 : 1 < R_hi := by dsimp [R_hi]; linarith
  have hR_hi_lt_max : R_hi < R_max := by dsimp [R_hi]; linarith
  have hR_hi_le_R₀ : R_hi ≤ R₀ :=
    hR_hi_lt_max.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hR_hi_le_dir : R_hi ≤ R_prev.directionRadius :=
    hR_hi_lt_max.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hR_hi_lt_RC : R_hi < R_C :=
    hR_hi_lt_max.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hR_hi_lt_r : R_hi < r :=
    hR_hi_lt_max.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let r_dir : ℝ := (1 + R_hi) / 2
  have hr_dir1 : 1 < r_dir := by dsimp [r_dir]; linarith
  have hr_dir_lt_hi : r_dir < R_hi := by dsimp [r_dir]; linarith
  have hr_dir_le_r : r_dir ≤ r := (hr_dir_lt_hi.trans hR_hi_lt_r).le
  have hR_hi0 : 0 < R_hi := zero_lt_one.trans hR_hi1
  have hr_dir0 : 0 < r_dir := zero_lt_one.trans hr_dir1
  let η : ℝ := min (min δ_M r_cap) (min (min R_prev.pointRadius η_flat) (δ_C / (2 * (1 + R_hi))))
  have hη_pos : 0 < η :=
    lt_min (lt_min hδ_M hr_cap) (lt_min (lt_min hR_prev_pt hη_flat) (by positivity))
  have hη_le_M : η ≤ δ_M := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_cap : η ≤ r_cap := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_pt : η ≤ R_prev.pointRadius :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_le_flat : η ≤ η_flat :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη_bd : (1 + R_hi) * η < δ_C := by
    have hle : η ≤ δ_C / (2 * (1 + R_hi)) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : (1 + R_hi) * η ≤ δ_C / 2 := by
      have hpos : 0 < 1 + R_hi := by linarith
      calc (1 + R_hi) * η ≤ (1 + R_hi) * (δ_C / (2 * (1 + R_hi))) :=
            mul_le_mul_of_nonneg_left hle hpos.le
        _ = δ_C / 2 := by field_simp [hpos.ne']
    linarith
  -- Step 4: Verify lower-stage hypotheses and invoke `hNext`
  have hhol_prev : ∀ i, JetHolomorphicOn N (fun y : MPt × K5Dir => C_prev.graph i y.1 y.2)
      (ball (0 : MPt) η ×ˢ ft14MoserDirDomain R_hi) :=
    fun i => mg_lower_hol C_prev R_prev hSR hAn hη_le_pt hR_hi0 hR_hi_le_dir i
  have hhol_prev_x : ∀ x ∈ ball (0 : MPt) η, ∀ i : K5Chart,
      JetHolomorphicOn N (C_prev.graph i x) (ball (0 : K5Dir) R_hi) := by
    intro x hx i m q hq
    have hq_dom : q ∈ ft14MoserDirDomain R_hi := by rwa [mg_dirDomain_eq_ball hR_hi0]
    have hdiff := (hhol_prev i m).differentiableAt
      (((isOpen_ball.prod (by rw [mg_dirDomain_eq_ball hR_hi0]; exact isOpen_ball)).mem_nhds
        (Set.mk_mem_prod hx hq_dom)))
    exact (hdiff.comp q ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
  have hfive_act : ∀ x ∈ ball (0 : MPt) η, ∀ σ τ p, p ∈ p1p1Overlap R_hi σ τ →
      jetTruncVec N (fun ε => ft14MoserTrialImage C_prev
        (ft14MoserOfLower (fun i => C_prev.graph i x)) σ.swap τ.swap (ε, ![p.1, p.2])) =
      jetTruncVec N (fun ε => ft14MoserTrialTarget C_prev
        (ft14MoserOfLower (fun i => C_prev.graph i x)) σ.swap τ.swap (ε, ![p.1, p.2])) ∧
      FT14MoserScalarActionAt C_prev (fun i => C_prev.graph i x) σ τ p := by
    intro x hx σ τ p hp
    have hfx := hflat_ball (ball_subset_ball hη_le_flat hx)
    exact mg_lower_fiveCoord_and_action C_prev R_prev hSR hAn hfin_prev hFlatPt_prev
      hR_hi1 hR_hi_lt_RC hR_hi_le_dir hη_pos hη_le_pt hη_bd hov_C hx hfx.1 (hhol_prev_x x hx) σ τ hp
  have hnorm_prev : ∀ x ∈ ball (0 : MPt) η,
      FT14MoserIsNormFamilyOn C_prev (fun i => C_prev.graph i x) x R_hi := by
    intro x hx
    have hfx := hflat_ball (ball_subset_ball hη_le_flat hx)
    refine ⟨fun i => ?_, fun σ τ p hp => (hfive_act x hx σ τ p hp).2, mg_lower_four C_prev x hfx.2⟩
    rw [mg_dirDomain_eq_ball hR_hi0]
    exact hhol_prev_x x hx i
  obtain ⟨f', hf'_hol, hf'_step, d, hd_pos, hd_le, hnull⟩ :=
    hNext r_dir R_hi hr_dir1 hr_dir_lt_hi hR_hi_le_R₀ η hη_pos hη_le_M C_prev.graph
      hhol_prev hnorm_prev (fun x hx σ τ p hp => (hfive_act x hx σ τ p hp).1)
  -- Step 5: Shrink paired tube `(δ, r)` to `(δ', r_dir)` so chart fit holds
  let K_fit : ℝ := 1 + r_dir + 2 * (2 + r_dir) * r_dir ^ 2
  have hK_fit_pos : 0 < K_fit := by dsimp [K_fit]; positivity
  let δ' : ℝ := min δ (d / (2 * K_fit))
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hfit_ineq : (1 + r_dir) * δ' + 2 * ((2 + r_dir) * δ') * r_dir ^ 2 < d := by
    have hle : δ' ≤ d / (2 * K_fit) := min_le_right _ _
    have h1 : K_fit * δ' ≤ d / 2 := by
      calc K_fit * δ' ≤ K_fit * (d / (2 * K_fit)) := mul_le_mul_of_nonneg_left hle hK_fit_pos.le
        _ = d / 2 := by field_simp [hK_fit_pos.ne']
    have h2 : (1 + r_dir) * δ' + 2 * ((2 + r_dir) * δ') * r_dir ^ 2 = K_fit * δ' := by
      dsimp [K_fit]; ring
    linarith
  -- Step 6: Build cutoff graph `g_fin` and shrunk stage `S'`
  let g_fin := ft14MoserCutoffGraph r_dir f'
  let S' : GenerationStage (N + 1) :=
    { S with
      chart := fun _ => k5Tube δ' r_dir
      overlap := supplementTubeOverlap δ' r_dir
      graph := g_fin }
  have hS_ann : FT4OverlapInAnnulus S r := fun i j z hz => by
    rw [hS_ov] at hz; exact mg_annulus_of_overlap hr i j hz
  have hS_res := ft14_stage_point_residue S hP hfin_S hpt_S hr hS_ann
  have hS_flat : ∀ i j, ∀ z ∈ S.overlap i j,
      (fun q => residue (N + 1) (S.point i j z q)) = k5Transition i j z := by
    intro i j z hz
    rw [← hS_res.2 i j z hz]
    funext q
    exact (ft14j_jetLift_zero (N + 1) _).symm
  have hfin_S' : IsFiniteContactStage S' :=
    mg_shrink_finiteContactStage hδ' hδ'_le hr_dir1 hr_dir_le_r hS_ch hS_ov hfin_S hS_flat g_fin
  have hS'_ov_sub : ∀ i j, S'.overlap i j ⊆ S.overlap i j := fun i j => by
    show supplementTubeOverlap δ' r_dir i j ⊆ S.overlap i j
    rw [hS_ov]; exact mg_overlap_sub hδ'_le hr_dir_le_r i j
  have hpt_S' : ∀ i j, P.independent i j → ∀ z ∈ S'.overlap i j, ∀ q,
      S'.point i j z q = generationPointFromLog (N + 1) (S'.logCoeff i j) i j z q :=
    fun i j hij z hz q => hpt_S i j hij z (hS'_ov_sub i j hz) q
  have hS'_ann : FT4OverlapInAnnulus S' r_dir :=
    fun i j z hz => mg_annulus_of_overlap hr_dir1 i j hz
  have hf'_hol_ball : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => f' i u.1 u.2)
      (ball (0 : MPt) d ×ˢ ball (0 : K5Dir) r_dir) := fun i m => by
    have h := hf'_hol i m
    rw [mg_dirDomain_eq_ball hr_dir0] at h
    exact h.mono (Set.prod_mono (ball_subset_ball hd_le) Subset.rfl)
  have hhol_g : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => g_fin i u.1 u.2)
      (ball (0 : MPt) d ×ˢ ball (0 : K5Dir) r_dir) := fun i m =>
    (hf'_hol_ball i m).congr fun u hu => by
      show jetCoeff (N + 1) (ft14MoserCutoffGraph r_dir f' i u.1 u.2) m =
        jetCoeff (N + 1) (f' i u.1 u.2) m
      rw [mg_cutoff_eq_of_mem r_dir f' i u.1 hu.2]
  have hflat_g : ∀ i, ∀ y ∈ ball (0 : MPt) d, ∀ q : K5Dir,
      residue (N + 1) (g_fin i y q) = ft2FlatScalar i y q := by
    intro i y hy q
    dsimp only [g_fin, ft14MoserCutoffGraph]
    split_ifs with hq
    · rw [← mg_residue_restriction N (f' i y q), (hf'_step y (ball_subset_ball hd_le hy)).2.2.1 i q]
      exact (hflat_ball (ball_subset_ball (hd_le.trans hη_le_flat) hy)).1 i q
    · simpa using (residue (N + 1)).commutes (ft2FlatScalar i y q)
  -- Verify `FT4FiveCoordinateLaw S' g_fin (ball 0 d) r_dir` using `z0 ∈ S.overlap`!
  have hlaw_g : FT4FiveCoordinateLaw S' g_fin (ball (0 : MPt) d) r_dir := by
    intro x hx σ τ p hp m
    let i : K5Chart := σ.swap
    let j : K5Chart := τ.swap
    let q : K5Dir := ![p.1, p.2]
    have hq_norm : ‖q‖ < r_dir :=
      (pi_norm_lt_iff hr_dir0).2 fun l => by fin_cases l; exact hp.1.1; exact hp.2.1
    have hq_ball : q ∈ ball (0 : K5Dir) r_dir := mem_ball_zero_iff.2 hq_norm
    have hLHS : (fun ε => ft4PolyTransition S'.point ε i j (k5Jet1 (ft4GraphLift g_fin ε i x) q) m) =
        fun ε => ft4PolyTransition S.point ε i j (k5Jet1 (ft4GraphLift f' ε i x) q) m :=
      funext fun ε => by rw [mg_cutoff_k5Jet1_eq r_dir f' ε i x hq_ball]
    have hqtar_eq : ∀ ε, k5DirProj (ft4PolyTransition S'.point ε i j) (ft4GraphLift g_fin ε i x) q =
        k5DirProj (ft4PolyTransition S.point ε i j) (ft4GraphLift f' ε i x) q := fun ε => by
      unfold k5DirProj; rw [mg_cutoff_k5Jet1_eq r_dir f' ε i x hq_ball]
    let z0 : P9Pt := k5Jet1 (ft4GraphLift f' 0 i x) q
    have hz0_ov : z0 ∈ S.overlap i j := by
      have hact := ((hf'_step x (ball_subset_ball hd_le hx)).1.2.1 σ τ p hp).1
      have hbody : ft14MoserStageBody (N + 1) (ft14MoserGraphPoint (f' i x) p) = z0 := by
        funext l
        exact C_6_jet_trunc_residue (N + 1) _
      rwa [hbody] at hact
    have hφ0 : ft4PolyTransition S.point 0 i j z0 = k5Transition i j z0 := hS_res.2 i j z0 hz0_ov
    have hqtar0 : k5DirProj (ft4PolyTransition S.point 0 i j) (ft4GraphLift f' 0 i x) q ∈
        ball (0 : K5Dir) r_dir := by
      rw [mem_ball_zero_iff]
      refine (pi_norm_lt_iff hr_dir0).2 fun l => ?_
      have hdp : k5DirProj (ft4PolyTransition S.point 0 i j) (ft4GraphLift f' 0 i x) q =
          ![k5Transition i j z0 2, k5Transition i j z0 4] := by
        unfold k5DirProj; rw [hφ0]
      rw [hdp]
      fin_cases l
      · rw [mg_k5Transition_2]
        split_ifs with h2
        · exact hp.1.1
        · have hgt : r_dir⁻¹ < ‖p.1‖ := hp.1.2 h2
          have hp1_pos : 0 < ‖p.1‖ := (inv_pos.mpr hr_dir0).trans hgt
          show ‖(p.1)⁻¹‖ < r_dir
          rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp1_pos]
          have := mul_lt_mul_of_pos_right hgt hr_dir0
          rw [inv_mul_cancel₀ hr_dir0.ne'] at this; linarith
      · rw [mg_k5Transition_4]
        split_ifs with h4
        · exact hp.2.1
        · have hgt : r_dir⁻¹ < ‖p.2‖ := hp.2.2 h4
          have hp2_pos : 0 < ‖p.2‖ := (inv_pos.mpr hr_dir0).trans hgt
          show ‖(p.2)⁻¹‖ < r_dir
          rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp2_pos]
          have := mul_lt_mul_of_pos_right hgt hr_dir0
          rw [inv_mul_cancel₀ hr_dir0.ne'] at this; linarith
    have hcont_jet : Continuous fun ε : ℂ => k5Jet1 (ft4GraphLift f' ε i x) q :=
      mg_k5Jet1_continuous f' i hx hq_ball (hf'_hol_ball i)
    have hcont_pt : ∀ s : Fin 5, ContinuousAt
        (fun v : ℂ × P9Pt => ft4PolyTransition S.point v.1 i j v.2 s) (0, z0) := fun s =>
      (mg_polyLift_analyticAt (hfin_S.2.1 i j).1 (fun w => S.point i j w s)
        (hfin_S.2.2.2.2.1 i j s) hz0_ov).continuousAt
    have hpair : ContinuousAt (fun ε : ℂ => (ε, k5Jet1 (ft4GraphLift f' ε i x) q)) 0 :=
      (continuousAt_id : ContinuousAt (fun ε : ℂ => ε) 0).prodMk hcont_jet.continuousAt
    have hcont_qtar : ContinuousAt
        (fun ε : ℂ => k5DirProj (ft4PolyTransition S.point ε i j) (ft4GraphLift f' ε i x) q) 0 := by
      refine continuousAt_pi.2 fun l => ?_
      fin_cases l
      · change ContinuousAt (fun ε => ft4PolyTransition S.point ε i j (k5Jet1 (ft4GraphLift f' ε i x) q) 2) 0
        exact ContinuousAt.comp
          (g := fun v : ℂ × P9Pt => ft4PolyTransition S.point v.1 i j v.2 2)
          (f := fun ε : ℂ => (ε, k5Jet1 (ft4GraphLift f' ε i x) q)) (hcont_pt 2) hpair
      · change ContinuousAt (fun ε => ft4PolyTransition S.point ε i j (k5Jet1 (ft4GraphLift f' ε i x) q) 4) 0
        exact ContinuousAt.comp
          (g := fun v : ℂ × P9Pt => ft4PolyTransition S.point v.1 i j v.2 4)
          (f := fun ε : ℂ => (ε, k5Jet1 (ft4GraphLift f' ε i x) q)) (hcont_pt 4) hpair
    have hev_tar : ∀ᶠ ε in 𝓝 (0 : ℂ),
        k5DirProj (ft4PolyTransition S.point ε i j) (ft4GraphLift f' ε i x) q ∈
          ball (0 : K5Dir) r_dir :=
      hcont_qtar.eventually (isOpen_ball.mem_nhds hqtar0)
    have hRHS : jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift g_fin ε j x)
          (k5DirProj (ft4PolyTransition S'.point ε i j) (ft4GraphLift g_fin ε i x) q) m) =
        jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift f' ε j x)
          (k5DirProj (ft4PolyTransition S.point ε i j) (ft4GraphLift f' ε i x) q) m) := by
      refine ft14j_jetTrunc_congr (N + 1) (hev_tar.mono fun ε hε => ?_)
      dsimp only
      rw [hqtar_eq ε, mg_cutoff_k5Jet1_eq r_dir f' ε j x hε]
    rw [hLHS, hRHS]
    exact congrFun ((hf'_step x (ball_subset_ball hd_le hx)).2.2.2 σ τ p hp) m
  -- Verify eikonal vanishing `heik_g`
  have heik_g : ∀ i, ∀ y ∈ ball (0 : MPt) d, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift g_fin ε i u.1 u.2)
        (trialMetricOfGraph (fun e => ft4GraphLift g_fin e (false, false)) ε y)⁻¹ y q) = 0 := by
    intro i y hy q hq
    have hq_norm : ‖q‖ < r_dir := mem_ball_zero_iff.1 hq
    have hp_dom : (q 0, q 1) ∈ p1p1ChartDomain r_dir :=
      ⟨⟨(norm_le_pi_norm q 0).trans_lt hq_norm, False.elim⟩,
       ⟨(norm_le_pi_norm q 1).trans_lt hq_norm, False.elim⟩⟩
    have hq_eta : (![q 0, q 1] : K5Dir) = q := by funext l; fin_cases l <;> rfl
    have heq_fn : (fun ε => ft14LightStageEik
          (fun u : MPt × K5Dir => ft4GraphLift g_fin ε i u.1 u.2)
          (trialMetricOfGraph (fun e => ft4GraphLift g_fin e (false, false)) ε y)⁻¹ y q) =
        fun ε =>
          let cov : Index → ℂ := fun a =>
            fderiv ℂ (fun u : MPt × K5Dir => ft4GraphLift f' ε i.swap.swap u.1 u.2)
              (y, ![q 0, q 1]) (Pi.single a 1, 0)
          dotProduct cov
            (((trialMetricOfGraph (fun e => ft4GraphLift f' e (false, false)) ε y)⁻¹).mulVec cov) := by
      funext ε
      rw [mg_cutoff_trialMetric_eq hr_dir1 f' ε y, hq_eta, Prod.swap_swap]
      have hdiff_u : DifferentiableAt ℂ
          (fun u : MPt × K5Dir => ft4GraphLift f' ε i u.1 u.2) (y, q) := by
        have hsum : (fun u : MPt × K5Dir => ft4GraphLift f' ε i u.1 u.2) =
            fun u => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (f' i u.1 u.2) l * ε ^ l :=
          funext fun u => mg_jetLift_eq_sum (N + 1) (f' i u.1 u.2) ε
        rw [hsum]
        exact DifferentiableAt.fun_sum fun l _ =>
          ((hf'_hol_ball i l).differentiableAt
            ((isOpen_ball.prod isOpen_ball).mem_nhds (Set.mk_mem_prod hy hq))).mul_const (ε ^ l)
      have hfd_a : ∀ a : Index,
          fderiv ℂ (fun y' : MPt => ft4GraphLift g_fin ε i y' q) y (Pi.single a 1) =
            fderiv ℂ (fun u : MPt × K5Dir => ft4GraphLift f' ε i u.1 u.2) (y, q)
              (Pi.single a 1, 0) := by
        intro a
        have hslice : (fun y' : MPt => ft4GraphLift g_fin ε i y' q) =
            fun y' : MPt => ft4GraphLift f' ε i y' q :=
          funext fun y' => by
            show jetLift (N + 1) (ft14MoserCutoffGraph r_dir f' i y' q) ε =
              jetLift (N + 1) (f' i y' q) ε
            rw [mg_cutoff_eq_of_mem r_dir f' i y' hq]
        rw [hslice]
        have hcomp : HasFDerivAt (fun y' : MPt => ft4GraphLift f' ε i y' q)
            ((fderiv ℂ (fun u : MPt × K5Dir => ft4GraphLift f' ε i u.1 u.2) (y, q)).comp
              (ContinuousLinearMap.inl ℂ MPt K5Dir)) y :=
          HasFDerivAt.comp (g := fun u : MPt × K5Dir => ft4GraphLift f' ε i u.1 u.2)
            (f := fun y' : MPt => (y', q)) y hdiff_u.hasFDerivAt
            (hasFDerivAt_prodMk_left (𝕜 := ℂ) y q)
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      unfold ft14LightStageEik Matrix.mulVec
      simp only [dotProduct]
      simp_rw [hfd_a]
    rw [heq_fn]
    exact hnull y hy i.swap (q 0, q 1) hp_dom
  -- Verify `FT14LightStageChartFit S' d r_dir ((2 + r_dir) * δ')`
  have hfit : FT14LightStageChartFit S' d r_dir ((2 + r_dir) * δ') := by
    have hρ0 : 0 < (2 + r_dir) * δ' := by positivity
    refine ⟨hρ0, fun i z hz => ?_, fun i j z hz => ?_⟩
    · refine ⟨hz.2.2.2.1, hz.2.2.2.2, ?_⟩
      have hb := mg_rayBase_norm_le hδ' hr_dir0.le i hz
      have hdir_le := mg_rayDir_norm_le hr_dir1.le i hz
      have hmul : 2 * ((2 + r_dir) * δ') * ‖ft2RayDir i z‖ ≤ 2 * ((2 + r_dir) * δ') * r_dir ^ 2 :=
        mul_le_mul_of_nonneg_left hdir_le (by positivity)
      linarith
    · have hwt : k5Transition i j z ∈ k5Tube δ' r_dir := hz.2.2
      have hhit_eq : ft2HitTime i j z =
          ft2Sign i * ft2RayBase j (k5Transition i j z) (p1Other i.2, p1Other i.1) := by
        unfold ft2HitTime ft2RayPoint
        simp only [zero_smul, add_zero]
      rw [hhit_eq, norm_mul, mg_sign_norm, one_mul]
      have hle := (norm_le_pi_norm (ft2RayBase j (k5Transition i j z))
        (p1Other i.2, p1Other i.1)).trans (mg_rayBase_norm_le hδ' hr_dir0.le j hwt)
      linarith
  -- Step 7: Package all outputs!
  refine ⟨δ', r_dir, g_fin, d, r_dir, (2 + r_dir) * δ', hδ', hδ'_le, hr_dir1, hr_dir_le_r,
    hd_le.trans hη_le_cap,
    ⟨hfin_S', hpt_S', hd_pos, hr_dir1, hlaw_g, hS'_ann, hhol_g, hflat_g, heik_g, hfit⟩,
    ?_, ?_⟩
  · intro x hx i q hq
    dsimp only [g_fin]
    rw [mg_cutoff_eq_of_mem r_dir f' i x hq]
    exact (hf'_step x (ball_subset_ball hd_le hx)).2.2.1 i q
  · intro x hx a₁ b₁
    let q : K5Dir := ![if a₁ then 1 else 0, if b₁ then 1 else 0]
    have hq_norm : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by
      fin_cases l <;> cases a₁ <;> cases b₁ <;> norm_num [q]
    have hq_ball : q ∈ ball (0 : K5Dir) r_dir := mem_ball_zero_iff.2 (hq_norm.trans_lt hr_dir1)
    change ft14MoserCutoffGraph r_dir f' (false, false) x q =
      algebraMap ℂ (JetAlgebra (N + 1)) (ft2FlatScalar (false, false) x q)
    rw [mg_cutoff_eq_of_mem r_dir f' (false, false) x hq_ball,
      (hf'_step x (ball_subset_ball hd_le hx)).2.1 a₁ b₁,
      (hflat_ball (ball_subset_ball (hd_le.trans hη_le_flat) hx)).2 a₁ b₁,
      mg_jetCoeffLift_algebraMap]



private theorem mg_moser_step_from_card (hCard : T_5_moser_local_trial_graph_step_v1) :
    FT14LocalTrialGraphAndNullMetricStepSpec := by
  intro P orient n B C lowerStage stage nested newPoint oldPoint logs holLogs flatB
  obtain ⟨δ, R₀, hδ, hR₀, hstep⟩ :=
    hCard P orient n B C lowerStage stage nested newPoint oldPoint logs holLogs flatB
  refine ⟨δ, R₀, hδ, hR₀, fun r R hr1 hrR hRR₀ η hη hηδ f hhol hnorm hglue => ?_⟩
  obtain ⟨f', hf'hol, hf'step, d, hd0, hdη, hnull⟩ :=
    hstep r R hr1 hrR hRR₀ η hη hηδ f hhol
      (fun x hx => ⟨(hnorm x hx).1, (hnorm x hx).2.1, (hnorm x hx).2.2⟩) hglue
  refine ⟨f', hf'hol, fun x hx => ?_, d, hd0, hdη, hnull⟩
  obtain ⟨hn', h4, hres, hgl⟩ := hf'step x hx
  exact ⟨⟨hn'.hol, hn'.action, hn'.four⟩, h4, hres, hgl⟩

@[expose] public section

theorem S_5_ft14_step_moser_graph_v1_v1
    (h_moser : T_5_moser_local_trial_graph_step_v1)
    (h_jc : T_5_ft14_step_jet_calculus_v1)
    (h_id : T_5_ideal_calculus)
    (h_coc : T_5_flat_charts_cocycle)
    (h_con : T_5_flat_charts_contact)
    (h_jcb : T_5_jet_coeff_basic)
    (h_jl : T_5_jet_lift)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_tf : T_6_jet_coeff_trunc_formula)
    (h_mci : T_6_jet_multivariate_comp_inner)
    (h_mcl : T_6_jet_multivariate_comp_lift)
    (h_mcv : T_6_jet_multivariate_comp_vec)
    (h_lift : T_6_jet_trunc_lift)
    (h_res : T_6_jet_trunc_residue)
    (h_osg : T_holo_osgood) :
    T_5_ft14_step_moser_graph_v1 := by
  have : MoserGraphHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_jc⟩
  have : MoserGraphHyp T_5_ideal_calculus := ⟨h_id⟩
  have : MoserGraphHyp T_5_flat_charts_cocycle := ⟨h_coc⟩
  have : MoserGraphHyp T_5_flat_charts_contact := ⟨h_con⟩
  have : MoserGraphHyp T_5_jet_coeff_basic := ⟨h_jcb⟩
  have : MoserGraphHyp T_5_jet_lift := ⟨h_jl⟩
  have : MoserGraphHyp T_6_amp_coeff_spatial_deriv := ⟨h_amp⟩
  have : MoserGraphHyp T_6_jet_coeff_trunc_formula := ⟨h_tf⟩
  have : MoserGraphHyp T_6_jet_multivariate_comp_inner := ⟨h_mci⟩
  have : MoserGraphHyp T_6_jet_multivariate_comp_lift := ⟨h_mcl⟩
  have : MoserGraphHyp T_6_jet_multivariate_comp_vec := ⟨h_mcv⟩
  have : MoserGraphHyp T_6_jet_trunc_lift := ⟨h_lift⟩
  have : MoserGraphHyp T_6_jet_trunc_residue := ⟨h_res⟩
  have : MoserGraphHyp T_holo_osgood := ⟨h_osg⟩
  exact fun P hP => ft14_stepMoserGraphSupply_of_step (mg_moser_step_from_card h_moser) hP

end

end ProjectiveTwistorEinsteinGerms.Cards
