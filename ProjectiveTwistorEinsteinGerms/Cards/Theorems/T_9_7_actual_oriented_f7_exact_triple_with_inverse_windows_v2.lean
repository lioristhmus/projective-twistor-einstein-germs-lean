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

/-- The three actual oriented old operators have their F.7 comparison
units on compatible open cones, and the Taylor jet of the same F.6
analytic triple unit is the exact change of the old triple. Each old edge retains its independent representative and the two inverse windows used by its vertex units. -/
def T_9_7_actual_oriented_f7_exact_triple_with_inverse_windows_v2 : Prop :=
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
      ∀ i j l z, i ≠ j → j ≠ l → i ≠ l →
      CompactModelSkyOverlap i j z → CompactModelSkyOverlap i l z →
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
      let Old := fun i j => f1JetSkewOfLog N (C.logCoeff i j)
      let Unit := fun i j z => f1JetProd N N N (V i z)
        (f1JetExtend N (r i j) (f1JetProd N N N (f1JetExp N (f1JetNeg N (Old i j)))
          (f1JetAdjoint N N (V j (k5Transition i j z)))))
      let Admits := fun i z (D : Set F1PhasePt) (s : ℝ) =>
        IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
        (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D,
          Ψ i z a (Φ i a v) = v ∧ Φ i a (Ψ i z a v) = v) ∧
        (∀ v ∈ D, Φ i 0 v = v ∧ Ψ i z 0 v = v) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ i x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ i z x.1 x.2) (ball (0 : ℂ) s ×ˢ D)
      let Windows := fun i j z (U : Set F1PhasePt) =>
        ∃ (D₁ D₂ : Set F1PhasePt) (s₁ s₂ : ℝ),
          U ⊆ D₁ ∧ MapsTo (A₀ i j) U D₂ ∧
          Admits i z D₁ s₁ ∧ Admits j (k5Transition i j z) D₂ s₂
      let ComesFrom := fun (i j : K5Chart) (z : P9Pt) (q : F1PhasePt)
          (U : Set F1PhasePt) (B : F1JetSym N) =>
        (P.independent i j ∧ f1JetEqOn N U (f1JetExp N B) (Unit i j z) ∧ Windows i j z U) ∨
        (P.independent j i ∧ ∃ (V' : Set F1PhasePt) (B' : F1JetSym N),
          IsOpen V' ∧ f1IsConic V' ∧ A₀ i j q ∈ V' ∧
          B = f1JetNeg N (f1JetExtend N (r i j) B') ∧
          f1JetEqOn N V' (f1JetExp N B') (Unit j i (k5Transition i j z)) ∧
          (∀ n ≤ N, f1ZIsAnalytic 1 V' (f1JetCoeff N n B')) ∧ f1JetInIdeal N V' B' ∧
          Windows j i (k5Transition i j z) V')
      let C_an := fun i j l a => f4NegUnitZ (fun τ =>
        f4TripleGen (φ_an i j τ μ 1) (φ_an j l τ μ 1) (φ_an l i τ μ 1)
          (B_an i j τ μ) (B_an j l τ μ) (B_an i l τ μ)) a
      let b := fun i j n d y p => ((n.factorial : ℂ))⁻¹ *
        iteratedDeriv n (fun a => B_an i j a μ d y p) 0
      let U_an := fun i j => f4FiniteFundUnit N (b i j)
      ∃ (U M T V₁ V₂ V₃ : Set F1PhasePt) (X₁ X₂ X₃ : F1JetSym N),
        let W₁ := f4FiniteEquivUnit N (U_an i j) X₁
        let W₂ := f4FiniteEquivUnit N (U_an j l) X₂
        let W₃ := f4FiniteEquivUnit N (U_an i l) X₃
        let old₁ := f1FiniteOverlapMap N (r i j) X₁
        let old₂ := f1FiniteOverlapMap N (r j l) X₂
        let old₃ := f1FiniteOverlapMap N (r i l) X₃
        let C_old := f1FiniteTripleUnit N (r i j) X₁ X₂ X₃
        let C_fund := f1JetProd N ((N : ℤ) + N) N
          (f1JetProd N N N (U_an i j) (f1JetExtend N (r i j) (U_an j l)))
          (f1JetAdjoint N N (U_an i l))
        IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧
        IsOpen M ∧ f1IsConic M ∧ A₀ i j q ∈ M ∧
        IsOpen T ∧ f1IsConic T ∧ A₀ i l q ∈ T ∧
        M ⊆ V₁ ∧ T ⊆ V₂ ∧ T ⊆ V₃ ∧
        (∀ V ∈ ({V₁,V₂,V₃} : Set (Set F1PhasePt)),
          IsOpen V ∧ f1IsConic V ∧ V ⊆ f1ConicSector) ∧
        ComesFrom i j z q U X₁ ∧
        ComesFrom j l (k5Transition i j z) (A₀ i j q) M X₂ ∧
        ComesFrom i l z q U X₃ ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X₁)) ∧ f1JetInIdeal N U X₁ ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 M (f1JetCoeff N n X₂)) ∧ f1JetInIdeal N M X₂ ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X₃)) ∧ f1JetInIdeal N U X₃ ∧
        f1IsLocalOpMap M U (r i j) (fun f w => f (A₀ i j w)) ∧
        (∀ v ∈ U, A i j p 0 v ∈ M ∧ A i l p 0 v ∈ T ∧
          ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall 0 Bn.Tc ∧
            f1PhaseToContact v ∈ (Bn.ray p ε).2.1 i j ∧ A i j p ε v ∈ f1ConicSector ∧
            f1PhaseToContact (A i j p ε v) ∈ (Bn.ray p ε).2.1 j l) ∧
        f1JetIsNormalizedUnit N U C_old ∧ f1JetIsUnitary N 0 U C_old ∧
        f1JetIsNormalizedUnit N U W₁ ∧ f1JetIsUnitary N 0 U W₁ ∧
        f1JetIsNormalizedUnit N M W₂ ∧ f1JetIsUnitary N 0 M W₂ ∧
        f1JetIsNormalizedUnit N U W₃ ∧ f1JetIsUnitary N 0 U W₃ ∧
        (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n W₁)) ∧
        (∀ n ≤ N, f1ZIsAnalytic 0 M (f1JetCoeff N n W₂)) ∧
        (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n W₃)) ∧
        (let Preserves := fun D (W : F1JetSym N) =>
            ∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 D (f1JetCoeff N n Q)) →
              ∀ n ≤ N, f1ModFNeg2 D (f1JetCoeff N n (f1JetAd N 0 0 W (f1JetAdjoint N 0 W) Q))
                (f1JetCoeff N n Q);
          Preserves U W₁ ∧ Preserves M W₂ ∧ Preserves U W₃) ∧
        (let PreservesReadout := fun i j V D (φ_old : ℤ → F1JetSym N → F1JetSym N) =>
            ∀ Q, f1ZIsAnalytic 0 V Q →
              let Q₀ := f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero
              ∀ n ≤ N, f1ModFNeg2 D (f1JetCoeff N n (f4ParamJet N 0 (fun a => φ_an i j a μ 0 Q)))
                (f1JetCoeff N n (φ_old 0 Q₀));
          PreservesReadout i j V₁ U old₁ ∧ PreservesReadout j l V₂ M old₂ ∧ PreservesReadout i l V₃ U old₃) ∧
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
          Affine i j U ∧ Affine j l M ∧ Affine i l U) ∧
        f1JetEqOn N U C_fund (f4FiniteTripleChange N (old₁ 0) W₁ W₂ W₃ C_old) ∧
        f1JetEqOn N U (f4ParamJet N 0 (C_an i j l))
          (f4FiniteTripleChange N (old₁ 0) W₁ W₂ W₃ C_old) ∧
        (∀ m Q, f1ZIsAnalytic m V₁ Q →
          f1JetEqOn N U (f4ParamJet N 0 (fun a => φ_an i j a μ m Q))
            (f1JetAd N 0 m W₁ (f1JetAdjoint N 0 W₁) (old₁ m (f1JetOfCoeffs N fun n =>
              if n = 0 then Q else f1ZZero)))) ∧
        (∀ m Q, f1ZIsAnalytic m V₂ Q →
          f1JetEqOn N M (f4ParamJet N 0 (fun a => φ_an j l a μ m Q))
            (f1JetAd N 0 m W₂ (f1JetAdjoint N 0 W₂) (old₂ m (f1JetOfCoeffs N fun n =>
              if n = 0 then Q else f1ZZero)))) ∧
        (∀ m Q, f1ZIsAnalytic m V₃ Q →
          f1JetEqOn N U (f4ParamJet N 0 (fun a => φ_an i l a μ m Q))
            (f1JetAd N 0 m W₃ (f1JetAdjoint N 0 W₃) (old₃ m (f1JetOfCoeffs N fun n =>
              if n = 0 then Q else f1ZZero))))

end ProjectiveTwistorEinsteinGerms.Cards

end
