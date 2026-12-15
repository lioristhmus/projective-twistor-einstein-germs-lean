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

/-- The same actual F.7 units restrict to the same operators under
adjacent truncation and a change of the two certified local inverses.
Both directions are compared on their common mapped open cones. -/
def T_9_7_actual_adjacent_comparison_compatibility_v1 : Prop :=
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
    ∃ I : ℕ → K5Chart → P9Pt → ℂ × P9Pt → P9Pt,
      let Φ := fun n i ε => f1ContactSymplect (Z n i ε) (c n i ε)
      let Ψ := fun n i z ε =>
        f1ContactSymplect (fun w => I n i z (ε,w)) (fun w => (c n i ε (I n i z (ε,w)))⁻¹)
      let H := fun n i z (x : ℂ × F1PhasePt) =>
        let w := Ψ n i z x.1 x.2
        ∑ r : Fin 3, (Φ n i x.1 w).2 r *
          (fderiv ℂ (fun y : ℂ × F1PhasePt => Φ n i y.1 y.2) (x.1,w) (1,0)).1 r
      let V := fun n i z => f4FiniteFundUnit n
        (fun r => f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => -H n i z (a,w)) r)))
      let Here := fun (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (D : Set F1PhasePt) (s : ℝ) =>
        IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
        (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D, Ψ a (Φ a v) = v ∧ Φ a (Ψ a v) = v) ∧
        (∀ v ∈ D, Ψ 0 v = v ∧ ContinuousAt (fun a : ℂ => Ψ a v) 0)
      let FromOther := fun n (i j : K5Chart)
          (Ψi Ψj : ℂ → F1PhasePt → F1PhasePt) =>
        let Vtx := fun (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) =>
          f4FiniteFundUnit n (fun r => f1OfDrop 1 (f1SkewLift (fun w =>
            ampTaylorCoeff (fun a => -∑ k : Fin 3, (Φ a (Ψ a w)).2 k *
              (fderiv ℂ (fun x : ℂ × F1PhasePt => Φ x.1 x.2) (a,Ψ a w) (1,0)).1 k) r)))
        let Old := f1JetSkewOfLog n ((E.stage n p).logCoeff i j)
        f1JetProd n n n (Vtx (Φ n i) Ψi)
          (f1JetExtend n (r i j) (f1JetProd n n n (f1JetExp n (f1JetNeg n Old))
            (f1JetAdjoint n n (Vtx (Φ n j) Ψj))))
      let Admits := fun n i z (D : Set F1PhasePt) (s : ℝ) =>
        IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
        (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D, Ψ n i z a (Φ n i a v) = v ∧ Φ n i a (Ψ n i z a v) = v) ∧
        (∀ v ∈ D, Φ n i 0 v = v ∧ Ψ n i z 0 v = v) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ n i x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ n i z x.1 x.2) (ball (0 : ℂ) s ×ˢ D)
      let AdmitsEdge := fun n i j z (U M : Set F1PhasePt) =>
        ∃ (Ui Uj : Set F1PhasePt) (s t : ℝ), U ⊆ Ui ∧ M ⊆ Uj ∧
          Admits n i z Ui s ∧ Admits n j (k5Transition i j z) Uj t
      let Prescribed := fun (n : ℕ) i j z (U : Set F1PhasePt) (X : F1JetSym n) =>
        f1JetEqOn n U (f1JetExp n X) (f1JetProd n n n (V n i z)
          (f1JetExtend n (r i j) (f1JetProd n n n
            (f1JetExp n (f1JetNeg n (f1JetSkewOfLog n ((E.stage n p).logCoeff i j))))
            (f1JetAdjoint n n (V n j (k5Transition i j z))))))
      ∀ i j z, P.independent i j → CompactModelSkyOverlap i j z →
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
        ∃ Xold : (n : ℕ) → F1JetSym n, ∀ N,
          let X₀ := Xold N
          let X₁ := Xold (N+1)
          let X₀rev := f1JetNeg N (f1JetExtend N (r j i) X₀)
          let X₁rev := f1JetNeg (N+1) (f1JetExtend (N+1) (r j i) X₁)
          let Comp := fun n i j (X : F1JetSym n) => f4FiniteEquivUnit n (f4FiniteFundUnit n (b i j)) X
          let Diagonal := fun n i z D =>
            let X : F1JetSym n := fun _ _ _ => 0
            f1JetEqOn n D (f1JetExp n X)
              (f1JetProd n n n (V n i z) (f1JetExtend n (r i i) (f1JetAdjoint n n (V n i z)))) ∧
            f1JetEqOn n D (Comp n i i X) (f1JetOne n)
          ∃ U M : Set F1PhasePt,
          IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ IsOpen M ∧ f1IsConic M ∧ A₀ i j q ∈ M ∧
          U ⊆ f1ConicSector ∧ M ⊆ f1ConicSector ∧ MapsTo (A₀ i j) U M ∧ MapsTo (A₀ j i) M U ∧
          Prescribed N i j z U X₀ ∧ Prescribed (N+1) i j z U X₁ ∧
          (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X₀)) ∧ f1JetInIdeal N U X₀ ∧
          (∀ n ≤ N+1, f1ZIsAnalytic 1 U (f1JetCoeff (N+1) n X₁)) ∧ f1JetInIdeal (N+1) U X₁ ∧
          AdmitsEdge N i j z U M ∧ AdmitsEdge (N+1) i j z U M ∧
          Diagonal N i z U ∧ Diagonal (N+1) i z U ∧
          Diagonal N j (k5Transition i j z) M ∧ Diagonal (N+1) j (k5Transition i j z) M ∧
          f1JetEqOn N U (f1JetTrunc N X₁) X₀ ∧ f1JetEqOn N M (f1JetTrunc N X₁rev) X₀rev ∧
          f1JetEqOn N U (f1JetTrunc N (Comp (N+1) i j X₁)) (Comp N i j X₀) ∧
          f1JetEqOn N M (f1JetTrunc N (Comp (N+1) j i X₁rev)) (Comp N j i X₀rev) ∧
          ∀ (Ψi Ψj : ℂ → F1PhasePt → F1PhasePt) (Ui Uj U' M' : Set F1PhasePt) (s t : ℝ)
            (X' : F1JetSym N),
            Here (Φ N i) Ψi Ui s → Here (Φ N j) Ψj Uj t →
            IsOpen U' → f1IsConic U' → IsOpen M' → f1IsConic M' →
            U' ⊆ Ui → M' ⊆ Uj →
            (∀ n ≤ N, f1ZIsAnalytic 1 U' (f1JetCoeff N n X')) → f1JetInIdeal N U' X' →
            f1JetEqOn N U' (f1JetExp N X') (FromOther N i j Ψi Ψj) →
            f1JetEqOn N ((U ∩ U') ∩ (A₀ i j) ⁻¹' (M ∩ M')) (Comp N i j X₀) (Comp N i j X') ∧
            f1JetEqOn N ((M ∩ M') ∩ (A₀ j i) ⁻¹' (U ∩ U'))
              (Comp N j i X₀rev) (Comp N j i (f1JetNeg N (f1JetExtend N (r j i) X')))

end ProjectiveTwistorEinsteinGerms.Cards

end
