module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1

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

/-- One tower of actual F.7 comparison units realizes the prescribed
comparisons, every distinct triple and both directions of repeated triples.
The single-vertex diagonal uses the same tower even when no other chart
covers the marked point. -/
def T_9_7_shared_actual_f7_anchored_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E₀ E : Sec5ExecutionTranscript k) (U₀ : Set (GenerationParam k)) (δ R : ℕ → ℝ)
    (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (J : CartanMetricJets k)
    (Bn : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ)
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
    StoredTupleAgreementStrictV2 a F Bn → p ∈ a.retained →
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
    let φ_an := fun i j s μ => f4OrientedOverlapMap isFwd h5K5RefOp
      (fun u v b => B_fwd u v b μ) (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j s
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
      (∀ n i j z q, i ≠ j → CompactModelSkyOverlap i j z → q ∈ f1ConicSector → f1PhaseToContact q = z →
        ∀ (U : Set F1PhasePt) (B : F1JetSym n), IsOpen U → f1IsConic U → q ∈ U →
          From n i j q U B →
          ∃ D : Set F1PhasePt, IsOpen D ∧ f1IsConic D ∧ q ∈ D ∧ D ⊆ U ∧
            f1JetEqOn n D (W n i j z q) (Comp n i j B)) ∧
      let C_an := fun i j l a => f4NegUnitZ (fun τ =>
        f4TripleGen (φ_an i j τ μ 1) (φ_an j l τ μ 1) (φ_an l i τ μ 1)
          (B_an i j τ μ) (B_an j l τ μ) (B_an i l τ μ)) a
      let Affine := fun i j (D : Set F1PhasePt) =>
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
              b z = (p57Adapt ((Bn.ray p s).2.2.1 i j) sj si (storedOptical Y i j false) z) 0 1
      let Retains := fun n (D : Set F1PhasePt) (T : F1JetSym n) =>
        f1JetIsNormalizedUnit n D T ∧ f1JetIsUnitary n 0 D T ∧
        (∀ k ≤ n, f1ZIsAnalytic 0 D (f1JetCoeff n k T)) ∧
        ∀ Q : F1JetSym n, (∀ k ≤ n, f1ZIsAnalytic 0 D (f1JetCoeff n k Q)) →
          ∀ k ≤ n, f1ModFNeg2 D
            (f1JetCoeff n k (f1JetAd n 0 0 T (f1JetAdjoint n 0 T) Q)) (f1JetCoeff n k Q)
      let Repeated := fun n (D : Set F1PhasePt) i j l
          (X₁ X₂ X₃ W₁ W₂ W₃ : F1JetSym n) =>
        let Cold := f1FiniteTripleUnit n (r i j) X₁ X₂ X₃
        let Change := f4FiniteTripleChange n (f1FiniteOverlapMap n (r i j) X₁ 0) W₁ W₂ W₃ Cold
        f1JetEqOn n D Cold (f1JetOne n) ∧
        f1JetEqOn n D (f4ParamJet n 0 (C_an i j l)) (f1JetOne n) ∧
        f1JetEqOn n D (f4ParamJet n 0 (C_an i j l)) Change
      (∀ n i j l z, i ≠ j → j ≠ l → i ≠ l →
        CompactModelSkyOverlap i j z → CompactModelSkyOverlap i l z →
        ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
          let qj := A₀ i j q
          let zj := k5Transition i j z
          ∃ (U M : Set F1PhasePt) (X₁ X₂ X₃ : F1JetSym n),
            let Cold := f1FiniteTripleUnit n (r i j) X₁ X₂ X₃
            let W₁ := W n i j z q
            let W₂ := W n j l zj qj
            let W₃ := W n i l z q
            IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ IsOpen M ∧ f1IsConic M ∧ qj ∈ M ∧
            MapsTo (A₀ i j) U M ∧
            From n i j q U X₁ ∧ From n j l qj M X₂ ∧ From n i l q U X₃ ∧
            f1JetIsNormalizedUnit n U Cold ∧ f1JetIsUnitary n 0 U Cold ∧
            Retains n U W₁ ∧ Retains n M W₂ ∧ Retains n U W₃ ∧
            Affine i j U ∧ Affine j l M ∧ Affine i l U ∧
            f1JetEqOn n U (f4ParamJet n 0 (C_an i j l))
              (f4FiniteTripleChange n (f1FiniteOverlapMap n (r i j) X₁ 0) W₁ W₂ W₃ Cold)) ∧
      (∀ n i j z, i ≠ j → P.independent i j → CompactModelSkyOverlap i j z →
        ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
          let qj := A₀ i j q
          let zj := k5Transition i j z
          ∃ (U M : Set F1PhasePt) (X : F1JetSym n),
            let Xr := f1JetNeg n (f1JetExtend n (r j i) X)
            let Zd : F1JetSym n := fun _ _ _ => 0
            let W₁ := W n i j z q
            let W₂ := W n j i zj qj
            let Wi := W n i i z q
            let Wj := W n j j zj qj
            IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ IsOpen M ∧ f1IsConic M ∧ qj ∈ M ∧
            MapsTo (A₀ i j) U M ∧ MapsTo (A₀ j i) M U ∧
            From n i j q U X ∧ From n j i qj M Xr ∧
            Retains n U W₁ ∧ Retains n M W₂ ∧ Affine i j U ∧ Affine j i M ∧
            Repeated n U i i j Zd X X Wi W₁ W₁ ∧
            Repeated n U i j j X Zd X W₁ Wj W₁ ∧
            Repeated n U i j i X Xr Zd W₁ W₂ Wi ∧
            Repeated n M j j i Zd Xr Xr Wj W₂ W₂ ∧
            Repeated n M j i i Xr Zd Xr W₂ Wi W₂ ∧
            Repeated n M j i j Xr X Zd W₂ W₁ Wj ∧
            f1JetEqOn n U (f1FiniteOverlapMap n (r i j) X 0 W₂) (f1JetAdjoint n 0 W₁)) ∧
      ∀ n i z, CompactModelSky z →
        ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
          ∃ (I : ℂ × P9Pt → P9Pt) (U₀ U : Set F1PhasePt) (t : ℝ),
            let Ψ := fun ε =>
              f1ContactSymplect (fun w => I (ε,w)) (fun w => (c n i ε (I (ε,w)))⁻¹)
            let V := Vtx n (Φ n i) Ψ
            let Zd : F1JetSym n := fun _ _ _ => 0
            let Wi := W n i i z q
            IsOpen U₀ ∧ f1IsConic U₀ ∧ IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ U ⊆ U₀ ∧ 0 < t ∧
            AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ n i x.1 x.2) (ball (0 : ℂ) t ×ˢ U₀) ∧
            AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ x.1 x.2) (ball (0 : ℂ) t ×ˢ U₀) ∧
            (∀ a ∈ ball (0 : ℂ) t, ∀ v ∈ U₀, Ψ a (Φ n i a v) = v ∧ Φ n i a (Ψ a v) = v) ∧
            (∀ v ∈ U₀, Φ n i 0 v = v ∧ Ψ 0 v = v) ∧
            f1JetIsUnitary n n U₀ V ∧
            f1JetEqOn n U₀ (f1JetExp n Zd)
              (f1JetProd n n n V (f1JetExtend n (r i i) (f1JetAdjoint n n V))) ∧
            (∀ m Q, (∀ k ≤ n, f1ZIsAnalytic m U₀ (f1JetCoeff n k Q)) →
              f1JetEqOn n U₀ (f1FiniteOverlapMap n (r i i) Zd m Q) Q) ∧
            Repeated n U i i i Zd Zd Zd Wi Wi Wi

end ProjectiveTwistorEinsteinGerms.Cards

end
