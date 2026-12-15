module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_stored_affine_shift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

/-- H.1, H.4 and J.6. The mixed contact graph and both operator
directions have a joint affine lift in the same independent chart.
The forward and inverse affine maps carry the actual clock readings and
cancel at arbitrary affine values, with all joint finite jets on their
respective open products. At every retained direction in the smaller
product, the shift agrees with the original stored transition followed
by any compatible actual comparison. This last identification and its
jets are fibrewise, without analytic choices of comparison labels. -/
def T_9_12_mixed_affine_parent_v1 : Prop :=
  ∀ {m k : ℕ} {ι : Type} {P : GenerationPresentation} {a : GenerationInput m}
    {W : CartanGenerationWitness m} {B : AnalyticGenerationNormalization m}
    {ℓ ℓMax K Cc Tb Tin : ℝ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {Ω : Set (H1PassiveParameterV1 k)} {R T : ℝ}
    {G A : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ : H1PassiveParameterV1 k × Point → Point}
    {γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {center : H1PassiveParameterV1 k} {δ r : ℝ}
    {H : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι × P9Pt}
    {τH : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι → ℂ},
    IsGenerationInput a → IsGenerationPresentation P → IsProp61AnalyticWitness P a Tb Tin W →
    IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    Thm912ComplexSkyChartV1 O Ω R T G A φ γ center δ r H τH →
    ∀ (e : GenerationParam m ≃L[ℂ] H1PassiveParameterV1 k) (s₀ : H1PassiveParameterV1 k),
    let p := fun s => e.symm s
    let D := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
    let S := fun s => B.ray (p s) 1
    let Y := fun s => B.Y (p s) 1
    let E := fun s => storedEval (Y s) true
    let ψ := fun s x => φ (s,x)
    let agrees := fun s (C : CalibratedAffineTuple K5Chart) (h : CalibratedAffineHom K5Chart ι) =>
      IsCalibratedAffineObject (a.label (p s)) C ∧
      (∀ i j, C.O i j ⊆ (S s).2.1 i j) ∧ HasH5StoredSkyRestriction C (S s) ∧
      IsCalibratedAffineComparison C (D s) h ∧ h.base =ᶠ[𝓝 (0 : MPt)] ψ s ∘ E s
    let ready := fun s =>
      p s ∈ B.nearby ∧ s ∈ ball center δ ∧
      IsSkyIncidence (D s).U (D s).O (D s).phi (D s).alpha (D s).c (D s).Q ∧
      h4IsDarbouxCalibratedAffine (D s) ∧
      IsCalibratedAffineSkyLift (D s).O (D s).phi (D s).c (D s).Q (D s).a (D s).tau ∧
      IsFixedMarkIsometryVia (ψ s) (W.metric (p s) 1) (fun x => G (s,x)) ∧
      W.frame (p s) 1 =ᶠ[𝓝 (0 : Point)] (fun x => A (s,x)) ∧
      ∃ C h, agrees s C h
    (∀ᶠ s in 𝓝 s₀, ready s) →
    ∀ (I : K5Chart) (z₀ : P9Pt), CompactModelSky z₀ →
    let σ := P.physicalChart I
    ∀ j : ι, AtlasInChart (D s₀).O (H s₀ σ (generationFlatToPhysical z₀)) j →
    let M := fun s => storedMoser (Y s) I false
    let X := fun s => launchRayStart P (Y s) I
    let q := fun s z => (-M s z 3,-M s z 4)
    let U := fun s z => H s σ (M s z)
    let f := fun s z => atlasCoord (D s).phi (U s z) j
    let τ := fun s z => τH s σ (M s z) j
    let c := fun s z => p81ContactForm (f s z) (fderiv ℂ (f s) z (Pi.single 0 1))
    ∃ (ρ : ℝ) (g : H1PassiveParameterV1 k → P9Pt → P9Pt),
    let N := ball s₀ ρ
    let Z := ball z₀ ρ
    let Z' := ball (f s₀ z₀) ρ
    0 < ρ ∧ (∀ s ∈ N, ready s) ∧
    AnalyticOnNhd ℂ (fun t : H1PassiveParameterV1 k × P9Pt => f t.1 t.2) (N ×ˢ Z) ∧
    AnalyticOnNhd ℂ (fun t : H1PassiveParameterV1 k × P9Pt => g t.1 t.2) (N ×ˢ Z') ∧
    AnalyticOnNhd ℂ (fun t : H1PassiveParameterV1 k × P9Pt => c t.1 t.2) (N ×ˢ Z) ∧
    AnalyticOnNhd ℂ (fun t : H1PassiveParameterV1 k × P9Pt => τ t.1 t.2) (N ×ˢ Z) ∧
    (∀ s ∈ N, ∀ z ∈ Z, AtlasInChart (D s).O (U s z) j ∧
      g s (f s z) = z ∧ c s z ≠ 0 ∧ ∀ v : P9Pt,
        p81ContactForm (f s z) (fderiv ℂ (f s) z v) = c s z * p81ContactForm z v) ∧
    (∀ s ∈ N, ∀ w ∈ Z', f s (g s w) = w ∧
      (g s w ∈ Z → ∀ v : P9Pt,
        p81ContactForm (g s w) (fderiv ℂ (g s) w v) = (c s (g s w))⁻¹ * p81ContactForm w v)) ∧
    (∀ s ∈ N, ∀ z₁ ∈ Z, CompactModelSky z₁ →
      X s z₁ = 0 ∧ M s z₁ = generationFlatToPhysical z₁ ∧ q s z₁ = (z₁ 2,z₁ 4) ∧
      ∀ C h, agrees s C h →
      let Q := fun z => C.Q (X s z) I.2 I.1 (q s z)
      let y := fun l z => storedPoint (Y s) I l z
      let valid := fun l z => AtlasInChart C.O (Q z) l ∧ atlasCoord C.phi (Q z) l ∈ h.Vsrc l
      (∃ (i l : K5Chart) (j' : ι), valid l z₁ ∧ AtlasInChart (D s).O (U s z₁) j' ∧
        ∀ᶠ z in 𝓝 z₁,
          E s (X s z) = hitBase σ (M s z) ∧ h.base (X s z) = ψ s (hitBase σ (M s z)) ∧
          Thm912SliceMatchV1 C (D s) h I.2 I.1 i l j' (X s z) (q s z) ∧
          AtlasMapsTo C.O C.phi (D s).O (D s).phi h.Vsrc h.f (Q z) (U s z) ∧
          AtlasMapsTo (D s).O (D s).phi C.O C.phi h.Vtgt h.fInv (U s z) (Q z)) ∧
      ∀ l, valid l z₁ →
        Function.Injective (fderiv ℂ (f s) z₁) ∧
        ∀ᶠ z in 𝓝 z₁, valid l z ∧ AtlasInChart (D s).O (U s z) j ∧
          z ∈ (S s).2.1 I l ∧ (S s).2.2.1 I l z = y l z ∧
          atlasCoord C.phi (Q z) l = y l z ∧ y l z ∈ h.Vsrc l ∧
          AtlasSame (D s).O (D s).phi (h.f (l,y l z)) (U s z) ∧
          AtlasInChart (D s).O (h.f (l,y l z)) j ∧
          atlasCoord (D s).phi (h.f (l,y l z)) j = f s z ∧
          g s (atlasCoord (D s).phi (h.f (l,y l z)) j) = z ∧
          τ s z = (h.unit l j (y l z))⁻¹ * C.tau (X s z) I.2 I.1 (q s z) l +
            h.shift l j (y l z) ∧
          c s z = h.unit l j (y l z) * Y s (.multiplier I l false) z ∧ c s z ≠ 0) ∧
    ∃ (Δ : Set (H1PassiveParameterV1 k)) (a₀ b₀ : ℝ)
      (L Tgt V W' : Set F1PhasePt) (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
      let F := fun s => f1ContactSymplect (f s) (c s)
      let J := fun s => f1ContactSymplect (g s) (fun w => (c s (g s w))⁻¹)
      (IsOpen Δ ∧ s₀ ∈ Δ ∧ Δ ⊆ N ∧ 0 < a₀ ∧ a₀ ≤ ρ ∧ 0 < b₀ ∧ b₀ ≤ ρ ∧
      L ⊆ h2ConicTube (p9ToH2Pt (f s₀ z₀)) ρ ∧ Tgt ⊆ h2ConicTube (p9ToH2Pt z₀) ρ ∧
      h2ConicTube (p9ToH2Pt (f s₀ z₀)) b₀ ⊆ V ∧ h2ConicTube (p9ToH2Pt z₀) a₀ ⊆ W' ∧
      h912InverseEdgeV1 Δ L Tgt V W' F J kQ kInv ∧
      (∀ s ∈ Δ, ∀ u ∈ V, F s (J s u) = u) ∧
      AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => F u.1 u.2) (Δ ×ˢ Tgt) ∧
      AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => J u.1 u.2) (Δ ×ˢ V) ∧
      (∀ u ∈ Tgt, u.2 0 ≠ 0 ∧ f1PhaseToContact u ∈ Z ∧
        f1ContactToPhase (f1PhaseToContact u) (u.2 0) = u) ∧
      (∀ s ∈ Δ, ∀ z ∈ ball z₀ a₀, f s z ∈ Z' ∧
        ∀ d : ℂ, d ≠ 0 →
          let x := f1ContactToPhase z d
          let y := f1ContactToPhase (f s z) ((c s z)⁻¹ * d)
          x ∈ W' ∧ F s x = y ∧ y ∈ V ∧ J s y = x ∧
          f1ContactToPhase (f s z) d ∈ V ∧
          J s (f1ContactToPhase (f s z) d) = f1ContactToPhase z (c s z * d) ∧
          f1ContactToPhase z (c s z * d) ∈ W') ∧
      ∀ s ∈ Δ, ∀ u ∈ W',
        F s u ∈ V ∧ J s (F s u) = u ∧
        ∃ Δ' D', IsOpen Δ' ∧ s ∈ Δ' ∧ Δ' ⊆ Δ ∧ IsOpen D' ∧ f1IsConic D' ∧
          F s u ∈ D' ∧ D' ⊆ V ∧ (∀ t ∈ Δ', MapsTo (J t) D' W') ∧
          h912InverseEdgeV1 Δ' Tgt V W' D' J F kInv kQ) ∧
      ∃ (η ε : ℝ) (t : GenerationParam m × P9Pt → ℂ),
        let Ns := ball s₀ η
        let Z₁ := ball z₀ ε
        let Z₂ := ball (f s₀ z₀) η
        let clock := fun s z => t (p s,z)
        let d := fun s z => τ s z - (c s z)⁻¹ * clock s z
        let dInv := fun s w => -(c s (g s w)) * d s (g s w)
        let fw := fun s z (u : ℂ) => (c s z)⁻¹ * u + d s z
        let bw := fun s w (u : ℂ) => c s (g s w) * u + dInv s w
        0 < η ∧ η ≤ ε ∧ ε ≤ a₀ ∧ Ns ⊆ Δ ∧
        (∀ s ∈ Ns, MapsTo (g s) Z₂ Z₁) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => clock x.1 x.2) (Ns ×ˢ Z₁) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => d x.1 x.2) (Ns ×ˢ Z₁) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => dInv x.1 x.2) (Ns ×ˢ Z₂) ∧
        AnalyticOnNhd ℂ (fun x : (H1PassiveParameterV1 k × P9Pt) × ℂ =>
          fw x.1.1 x.1.2 x.2) ((Ns ×ˢ Z₁) ×ˢ univ) ∧
        AnalyticOnNhd ℂ (fun x : (H1PassiveParameterV1 k × P9Pt) × ℂ =>
          bw x.1.1 x.1.2 x.2) ((Ns ×ˢ Z₂) ×ˢ univ) ∧
        (∀ s ∈ Ns, ∀ z ∈ Z₁,
          fw s z (clock s z) = τ s z ∧ bw s (f s z) (τ s z) = clock s z ∧
          (∀ u, bw s (f s z) (fw s z u) = u) ∧
          ∀ n, h5JetEq n (s,z) (fun x => fw x.1 x.2 (clock x.1 x.2)) (fun x => τ x.1 x.2) ∧
            h5JetEq n (s,z) (fun x => bw x.1 (f x.1 x.2) (τ x.1 x.2)) (fun x => clock x.1 x.2) ∧
            ∀ u : ℂ, h5JetEq n ((s,z),u)
              (fun x => bw x.1.1 (f x.1.1 x.1.2) (fw x.1.1 x.1.2 x.2)) Prod.snd) ∧
        (∀ s ∈ Ns, ∀ w ∈ Z₂,
          bw s w (τ s (g s w)) = clock s (g s w) ∧
          (∀ u, fw s (g s w) (bw s w u) = u) ∧
          ∀ n, h5JetEq n (s,w) (fun x => bw x.1 x.2 (τ x.1 (g x.1 x.2)))
              (fun x => clock x.1 (g x.1 x.2)) ∧
            ∀ u : ℂ, h5JetEq n ((s,w),u)
              (fun x => fw x.1.1 (g x.1.1 x.1.2) (bw x.1.1 x.1.2 x.2)) Prod.snd) ∧
        ∀ s ∈ Ns, ∀ z₁ ∈ Z₁, CompactModelSky z₁ →
          ∀ C h, agrees s C h →
            (∀ i l, ∀ z ∈ C.O i l, C.phi i l z = storedPoint (Y s) i l z ∧
              C.c i l z = Y s (.multiplier i l false) z) →
            (∀ i l, ∀ z ∈ C.O i l, C.a i l z = h1StoredAffineShiftV1 (Y s) i l z) →
            let Q := fun z => C.Q (X s z) I.2 I.1 (q s z)
            ∀ l, AtlasInChart C.O (Q z₁) l → atlasCoord C.phi (Q z₁) l ∈ h.Vsrc l →
              let y := fun z => storedPoint (Y s) I l z
              let a' := fun z => h1StoredAffineShiftV1 (Y s) I l z
              let u := fun z => h.unit l j (y z)
              let b := fun z => h.shift l j (y z)
              let actual := fun z => (u z)⁻¹ * a' z + b z
              (∀ᶠ z in 𝓝 z₁,
                C.tau (X s z) I.2 I.1 (q s z) l =
                  (Y s (.multiplier I l false) z)⁻¹ * clock s z + a' z ∧
                d s z = actual z ∧
                ∀ v, fw s z v = (u z)⁻¹ * ((Y s (.multiplier I l false) z)⁻¹ * v + a' z) + b z) ∧
              ∀ n, h5JetEq n z₁ (d s) actual ∧
                h5JetEq n z₁ (f s) (fun z => atlasCoord (D s).phi (h.f (l,y z)) j) ∧
                h5JetEq n z₁ (c s) (fun z => u z * Y s (.multiplier I l false) z)

end ProjectiveTwistorEinsteinGerms.Cards
end
