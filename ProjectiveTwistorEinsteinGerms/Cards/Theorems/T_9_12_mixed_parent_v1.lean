module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

/-- J.6 and H.4, a common mixed comparison in the original frames. The
forward map reads the prescribed Moser hit in the given independent
chart. Its contact multiplier, inverse and hit clock are analytic. At
every retained direction inside this window, each actual comparison
has the same coordinate, multiplier and affine clock as germs on every
valid source label. The two operator families can be read in reverse
order along the entire inner graph, including every nonzero height.
The actual comparisons may be chosen separately on each fibre. -/
def T_9_12_mixed_parent_v1 : Prop :=
  ∀ {m k : ℕ} {ι : Type} {P : GenerationPresentation} {a : GenerationInput m}
    {W : CartanGenerationWitness m} {B : AnalyticGenerationNormalization m}
    {ℓ ℓMax K Cc : ℝ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {Ω : Set (H1PassiveParameterV1 k)} {R T : ℝ}
    {G A : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ : H1PassiveParameterV1 k × Point → Point}
    {γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {center : H1PassiveParameterV1 k} {δ r : ℝ}
    {H : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι × P9Pt}
    {τH : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι → ℂ},
    IsGenerationPresentation P → IsCartanGenerationWitness P a W →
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
      IsOpen Δ ∧ s₀ ∈ Δ ∧ Δ ⊆ N ∧ 0 < a₀ ∧ a₀ ≤ ρ ∧ 0 < b₀ ∧ b₀ ≤ ρ ∧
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
          h912InverseEdgeV1 Δ' Tgt V W' D' J F kInv kQ

end ProjectiveTwistorEinsteinGerms.Cards
end
