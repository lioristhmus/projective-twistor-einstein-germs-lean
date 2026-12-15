module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

/-- All three kinds of repeated triples based at either end of one
actual independent edge have exact identity units. The forward and inverse comparisons
are the ones using the same two selected finite vertex quantizations
and the fixed K5 analytic reference. -/
def T_9_7_actual_repeated_f7_exact_triple_v2 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (J : CartanMetricJets k)
    (Bn : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ)
    (N : ℕ) (p : GenerationParam k) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
    let C := E.stage N p
    let D := F.domain N p
    let Z := fun i ε w => storedMoser (Y ε) i true (L.chartToPhysical ε i w)
    let c := fun i ε w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z i ε w))
    IsGenerationInput a → IsGenerationPresentation P →
    IsCartanGenerationWitness P a W → IsCartanMetricJets a W J →
    HasFixedRuleSec5Transcript P a E →
    IsFullFiniteSourceNormalizationV2 P a E F →
    p ∈ a.retained →
    IsUniformAnalyticNormalization P a W Bn ℓ ℓMax K Cc → StoredTupleAgreementStrictV2 a F Bn →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    (∀ i, ∀ z ∈ C.chart i,
      let x := ft2RayBase i z
      z ∈ D.chart i ∧ x ∈ ball (0 : MPt) D.pointRadius ∧
      L.physicalHitTime 0 i z = 0 ∧
      L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
      L.toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
      L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false) →
    ∀ (Rs Re : ℝ), 1 < Rs → 1 < Re → Rs * Re < Bn.Tc →
    ∀ isFwd : K5Chart → K5Chart → Bool,
    (∀ i j, i ≠ j → isFwd i j = !isFwd j i) → (∀ i, isFwd i i = false) →
    let Eμ := ℂ × GenerationParam k
    let r := h5K5RefOp
    let A₀ := fun i j => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let A := fun (i j : K5Chart) (p : GenerationParam k) (a : ℂ) =>
      f1ContactSymplect (storedPoint (Bn.Y p a) i j) (Bn.Y p a (.multiplier i j false))
    let Φ_rel := fun i j (s : ℂ) (μ : Eμ) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
    let Ψ_rel := fun i j (s : ℂ) (μ : Eμ) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
    let H_rel := fun i j (s : ℂ) (μ : Eμ) (q : F1PhasePt) => ∑ r : Fin 3,
      (Φ_rel i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × Eμ × F1PhasePt => Φ_rel i j x.1 x.2.1 x.2.2)
        (s, μ, q) (1, 0, 0)).1 r
    let B_fwd := fun i j s μ => f1OfDrop 1 (f1SkewLift (H_rel i j s μ))
    let φ_an := fun i j s μ => f4OrientedOverlapMap isFwd h5K5RefOp
      (fun u v b => B_fwd u v b μ) (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j s
    let B_an := fun i j s μ => f4OrientedGen isFwd h5K5RefOp
      (fun u v b => B_fwd u v b μ) (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j s
    let μ : Eμ := (1,p)
    ∃ I : K5Chart → P9Pt → ℂ × P9Pt → P9Pt,
      let Φ := fun i ε => f1ContactSymplect (Z i ε) (c i ε)
      let Ψ := fun i z ε =>
        f1ContactSymplect (fun w => I i z (ε,w)) (fun w => (c i ε (I i z (ε,w)))⁻¹)
      let H := fun i z (x : ℂ × F1PhasePt) =>
        let w := Ψ i z x.1 x.2
        ∑ r : Fin 3, (Φ i x.1 w).2 r *
          (fderiv ℂ (fun y : ℂ × F1PhasePt => Φ i y.1 y.2) (x.1,w) (1,0)).1 r
      let V := fun i z => f4FiniteFundUnit N
        (fun r => f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => -H i z (a,w)) r)))
      let Admits := fun i z (D : Set F1PhasePt) (s : ℝ) =>
        IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
        (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D,
          Ψ i z a (Φ i a v) = v ∧ Φ i a (Ψ i z a v) = v) ∧
        (∀ v ∈ D, Φ i 0 v = v ∧ Ψ i z 0 v = v) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ i x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ i z x.1 x.2) (ball (0 : ℂ) s ×ˢ D)
      ∀ i j z, P.independent i j → CompactModelSkyOverlap i j z →
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
      let Old := fun i j => f1JetSkewOfLog N (C.logCoeff i j)
      let C_an := fun i j l a => f4NegUnitZ (fun τ =>
        f4TripleGen (φ_an i j τ μ 1) (φ_an j l τ μ 1) (φ_an l i τ μ 1)
          (B_an i j τ μ) (B_an j l τ μ) (B_an i l τ μ)) a
      let b := fun i j n d y p => ((n.factorial : ℂ))⁻¹ *
        iteratedDeriv n (fun a => B_an i j a μ d y p) 0
      let U_an := fun i j => f4FiniteFundUnit N (b i j)
      ∃ (U M Ui Uj : Set F1PhasePt) (X : F1JetSym N),
        let X_rev := f1JetNeg N (f1JetExtend N (r j i) X)
        let X_diag : F1JetSym N := fun _ _ _ => 0
        let old := f1FiniteOverlapMap N (r i j) X
        let old_rev := f1FiniteOverlapMap N (r j i) X_rev
        let W := f4FiniteEquivUnit N (U_an i j) X
        let W_rev := f4FiniteEquivUnit N (U_an j i) X_rev
        let W_ii := f4FiniteEquivUnit N (U_an i i) X_diag
        let W_jj := f4FiniteEquivUnit N (U_an j j) X_diag
        let Exact := fun D i j l r' X₁ X₂ X₃ W₁ W₂ W₃ =>
          let C_old := f1FiniteTripleUnit N r' X₁ X₂ X₃
          let changed :=  f4FiniteTripleChange N (f1FiniteOverlapMap N r' X₁ 0) W₁ W₂ W₃ C_old
          f1JetEqOn N D C_old (f1JetOne N) ∧
          f1JetEqOn N D (f4ParamJet N 0 (C_an i j l)) (f1JetOne N) ∧
          f1JetEqOn N D (f4ParamJet N 0 (C_an i j l)) changed
        IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ IsOpen M ∧ f1IsConic M ∧ A₀ i j q ∈ M ∧
        IsOpen Ui ∧ f1IsConic Ui ∧ U ⊆ Ui ∧ IsOpen Uj ∧ f1IsConic Uj ∧ M ⊆ Uj ∧
        MapsTo (A₀ i j) U M ∧ MapsTo (A₀ j i) M U ∧
        f1JetEqOn N U (f1JetExp N X) (f1JetProd N N N (V i z) (f1JetExtend N (r i j)
          (f1JetProd N N N (f1JetExp N (f1JetNeg N (Old i j)))
            (f1JetAdjoint N N (V j (k5Transition i j z)))))) ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X)) ∧ f1JetInIdeal N U X ∧
        (∃ (D₁ D₂ : Set F1PhasePt) (t₁ t₂ : ℝ),
          U ⊆ D₁ ∧ M ⊆ D₂ ∧ Admits i z D₁ t₁ ∧ Admits j (k5Transition i j z) D₂ t₂) ∧
        f1JetEqOn N M (f1JetExp N X_rev) (f1JetExtend N (r j i) (f1JetExp N (f1JetNeg N X))) ∧
        f1JetEqOn N U W_ii (f1JetOne N) ∧ f1JetEqOn N M W_jj (f1JetOne N) ∧
        f1JetIsNormalizedUnit N U W ∧ f1JetIsUnitary N 0 U W ∧
        f1JetIsNormalizedUnit N M W_rev ∧ f1JetIsUnitary N 0 M W_rev ∧
        (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n W)) ∧
        (∀ n ≤ N, f1ZIsAnalytic 0 M (f1JetCoeff N n W_rev)) ∧
        (let Affine := fun i j (D : Set F1PhasePt) =>
            ∀ s ∈ ball (0 : ℂ) Rs,
              let Y := Bn.Y p s
              let c := Y (.multiplier i j false)
              let b := fun z => -c z * (storedAffine Y i j (z,0)).2
              let Hg := f1UnitOfNeg1 (f1InvHomLift b)
              f1ZIsAnalytic 0 D Hg ∧ f1FirstUnitClass D Hg ∧
              EqOn (f1UnitLog Hg) (f1InvHomLift b) D ∧
              ∀ w ∈ D,
                let z := f1PhaseToContact w
                (∀ t ∈ ball (0 : ℂ) Bn.D.affineRadius, c z * (storedAffine Y i j (z,t)).2 + b z = t) ∧
                ∃ (si sj : P9Pt → P57State ℂ),
                  p57Column (si z) = (fun a => Y (.cauchy i a) z) ∧
                  p57Column (sj (storedPoint Y i j z)) = (fun a => Y (.cauchy j a) (storedPoint Y i j z)) ∧
                  b z = (p57Adapt ((Bn.ray p s).2.2.1 i j) sj si (storedOptical Y i j false) z) 0 1;
          Affine i j U ∧ Affine j i M) ∧
        (let Preserves := fun D (W : F1JetSym N) =>
            ∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 D (f1JetCoeff N n Q)) →
              ∀ n ≤ N, f1ModFNeg2 D (f1JetCoeff N n (f1JetAd N 0 0 W (f1JetAdjoint N 0 W) Q))
                (f1JetCoeff N n Q);
          Preserves U W ∧ Preserves M W_rev) ∧
        (∀ m Q, f1ZIsAnalytic m Uj Q →
          f1JetEqOn N U (f4ParamJet N 0 (fun a => φ_an i j a μ m Q))
            (f1JetAd N 0 m W (f1JetAdjoint N 0 W) (old m (f1JetOfCoeffs N fun n =>
              if n = 0 then Q else f1ZZero)))) ∧
        (∀ m Q, f1ZIsAnalytic m Ui Q →
          f1JetEqOn N M (f4ParamJet N 0 (fun a => φ_an j i a μ m Q))
            (f1JetAd N 0 m W_rev (f1JetAdjoint N 0 W_rev) (old_rev m (f1JetOfCoeffs N fun n =>
              if n = 0 then Q else f1ZZero)))) ∧
        Exact U i i j (r i i) X_diag X X W_ii W W ∧
        Exact U i j j (r i j) X X_diag X W W_jj W ∧
        Exact U i j i (r i j) X X_rev X_diag W W_rev W_ii ∧
        Exact M j j i (r j j) X_diag X_rev X_rev W_jj W_rev W_rev ∧
        Exact M j i i (r j i) X_rev X_diag X_rev W_rev W_ii W_rev ∧
        Exact M j i j (r j i) X_rev X X_diag W_rev W W_jj ∧
        f1JetEqOn N U (f1JetProd N 0 0 W (old 0 W_rev)) (f1JetOne N) ∧
        f1JetEqOn N U (old 0 W_rev) (f1JetAdjoint N 0 W)

end ProjectiveTwistorEinsteinGerms.Cards

end
