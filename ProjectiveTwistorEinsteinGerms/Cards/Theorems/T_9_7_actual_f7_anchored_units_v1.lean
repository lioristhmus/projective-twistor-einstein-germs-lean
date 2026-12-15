module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_option_b2_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- One family of actual F.7 comparison units indexed by degree and
marked edge. Its old logarithms have adjacent truncations, and every
other prescribed old representative gives the same comparison germ
on its actual forward or reverse domain. -/
def T_9_7_actual_f7_anchored_units_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E₀ E : Sec5ExecutionTranscript k) (U₀ : Set (GenerationParam k)) (δ R : ℕ → ℝ)
    (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (J : CartanMetricJets k)
    (Bn : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N))
    (p : GenerationParam k)
    (L : ℕ → FiniteSourceMetricLift) (Aphys : ℕ → FinitePhysicalRayFlow)
    (S : ℕ → ℂ → RayTuple K5Chart) (Y : ℕ → ℂ → StoredRayTuple ℂ),
    let Z := fun n i ε w => storedMoser (Y n ε) i true ((L n).chartToPhysical ε i w)
    let c := fun n i ε w => generationHilbertFrameSign i /
      ((L n).affineSlope ε i w * Y n ε (.moserMultiplier i false) (Z n i ε w))
    IsGenerationInput a → IsGenerationPresentation P →
    IsCartanGenerationWitness P a W → IsCartanMetricJets a W J →
    IsP59RepairPresentation P →
    HasCanonicalReadoutTranscriptOn P a U₀ E₀ →
    HasFixedRuleSec5Transcript P a E₀ → HasFixedRuleSec5Transcript P a E →
    E = p59ShrinkTranscriptTubes E₀ δ R → F.nearby ⊆ U₀ →
    IsFullFiniteSourceNormalizationV2 P a E F →
    IsUniformAnalyticNormalization P a W Bn ℓ ℓMax K Cc →
    IsStoredJetExtension F Bn X → p ∈ storedJetComparisonBase F Bn → p ∈ a.retained →
    (∀ n, IsFiniteSixComponentProlongationWitness P a E F n p (L n) (Aphys n) (S n) (Y n)) →
    (∀ n i, ∀ z ∈ (E.stage n p).chart i,
      let x := ft2RayBase i z
      z ∈ (F.domain n p).chart i ∧ x ∈ ball (0 : MPt) (F.domain n p).pointRadius ∧
      (L n).physicalHitTime 0 i z = 0 ∧
      (L n).chartToPhysical 0 i z = generationFlatToPhysical z ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => (L n).physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => (L n).chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => (L n).affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => (L n).projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => (L n).toNormal v.1 v.2) (0, x) ∧
      (L n).toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => (L n).metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => (Aphys n).frame v.1 v.2 b c) (0, x)) ∧
      (L n).chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y n 0) i false) →
    (∀ N, ∀ x ∈ ball (0 : MPt) (E.readout (N+1) p).pointRadius, ∀ i : K5Chart,
      ∀ q ∈ ball (0 : K5Dir) (E.readout (N+1) p).directionRadius,
        restriction N ((E.stage (N+1) p).graph i x q) = (E.stage N p).graph i x q) →
    (∀ N (x : MPt), restriction N ((E.stage (N+1) p).density x) = (E.stage N p).density x) →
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
    let B_an := fun i j s μ => f4OrientedGen isFwd h5K5RefOp
      (fun u v b => B_fwd u v b μ) (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j s
    let μ : Eμ := (1,p)
    let b := fun i j n d y p => ((n.factorial : ℂ))⁻¹ *
      iteratedDeriv n (fun a => B_an i j a μ d y p) 0
    let Comp := fun n i j (B : F1JetSym n) => f4FiniteEquivUnit n (f4FiniteFundUnit n (b i j)) B
    let Φ := fun n i ε => f1ContactSymplect (Z n i ε) (c n i ε)
    let Here := fun (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (D : Set F1PhasePt) (s : ℝ) =>
      IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
      (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D, Ψ a (Φ a v) = v ∧ Φ a (Ψ a v) = v) ∧
      (∀ v ∈ D, Ψ 0 v = v ∧ ContinuousAt (fun a : ℂ => Ψ a v) 0)
    let Vtx := fun n (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) =>
      f4FiniteFundUnit n (fun r => f1OfDrop 1 (f1SkewLift (fun w =>
        ampTaylorCoeff (fun a => -∑ k : Fin 3, (Φ a (Ψ a w)).2 k *
          (fderiv ℂ (fun x : ℂ × F1PhasePt => Φ x.1 x.2) (a,Ψ a w) (1,0)).1 k) r)))
    let WithWindow := fun n i j (U : Set F1PhasePt) (B : F1JetSym n) =>
      ∃ (Di Dj : Set F1PhasePt) (ti tj : ℝ) (Ψi Ψj : ℂ → F1PhasePt → F1PhasePt),
        U ⊆ Di ∧ MapsTo (A₀ i j) U Dj ∧ Here (Φ n i) Ψi Di ti ∧ Here (Φ n j) Ψj Dj tj ∧
        f1JetEqOn n U (f1JetExp n B) (f1JetProd n n n (Vtx n (Φ n i) Ψi)
          (f1JetExtend n (r i j) (f1JetProd n n n
            (f1JetExp n (f1JetNeg n (f1JetSkewOfLog n ((E.stage n p).logCoeff i j))))
            (f1JetAdjoint n n (Vtx n (Φ n j) Ψj)))))
    let From := fun n i j (q : F1PhasePt) (U : Set F1PhasePt) (B : F1JetSym n) =>
      (P.independent i j ∧ (∀ k ≤ n, f1ZIsAnalytic 1 U (f1JetCoeff n k B)) ∧
        f1JetInIdeal n U B ∧ WithWindow n i j U B) ∨
      (P.independent j i ∧ ∃ (D : Set F1PhasePt) (X : F1JetSym n),
        IsOpen D ∧ f1IsConic D ∧ A₀ i j q ∈ D ∧
        B = f1JetNeg n (f1JetExtend n (r i j) X) ∧
        (∀ k ≤ n, f1ZIsAnalytic 1 D (f1JetCoeff n k X)) ∧ f1JetInIdeal n D X ∧
        WithWindow n j i D X)
    ∃ W : (n : ℕ) → K5Chart → K5Chart → P9Pt → F1PhasePt → F1JetSym n,
      (∀ n i z q, W n i i z q = f1JetOne n) ∧
      (∀ i j z q, i ≠ j → CompactModelSkyOverlap i j z → q ∈ f1ConicSector → f1PhaseToContact q = z →
        ∀ n, ∃ U : Set F1PhasePt, IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧
          f1JetEqOn n U (f1JetTrunc n (W (n+1) i j z q)) (W n i j z q)) ∧
      ∀ n i j z q, i ≠ j → CompactModelSkyOverlap i j z → q ∈ f1ConicSector → f1PhaseToContact q = z →
        ∀ (U : Set F1PhasePt) (B : F1JetSym n), IsOpen U → f1IsConic U → q ∈ U →
          From n i j q U B →
          ∃ D : Set F1PhasePt, IsOpen D ∧ f1IsConic D ∧ q ∈ D ∧ D ⊆ U ∧
            f1JetEqOn n D (W n i j z q) (Comp n i j B)

end ProjectiveTwistorEinsteinGerms.Cards

end
