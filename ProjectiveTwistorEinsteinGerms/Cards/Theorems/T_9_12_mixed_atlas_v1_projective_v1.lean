module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_stored_affine_shift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

/-- H.1 and H.4. Fix the hit and model charts. At every retained
reading, use the prescribed original root and angle to obtain a joint
angular, contact, operator, clock and moving module window. Any local
conclusion Good available after a further positive shrinking of such a
window can be retained on a finite refinement with common buffer. The
old sky images remain compact. The closed stars are in parameter and
model coordinates, with the original readings of all adjacent tags. -/
def T_9_12_mixed_atlas_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {Ω : Set (H1PassiveParameterV1 k)} {R T : ℝ}
    {G A E₀ : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ : H1PassiveParameterV1 k × Point → Point}
    {γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {center : H1PassiveParameterV1 k} {δ r : ℝ}
    {H : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι × P9Pt}
    {τH : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι → ℂ},
    HasH1FaithfulSeparatedGermAtV3Projective F →
    Thm912ComplexSkyChartV1 O Ω R T G A φ γ center δ r H τH →
    (∀ s ∈ ball center δ, φ (s,0) = 0) →
    (∀ s ∈ ball center δ, (fun x => A (s,x)) =ᶠ[𝓝 (0 : Point)] (fun x => E₀ (s,x))) →
    ∀ {m : ℕ} {P : GenerationPresentation} {a_gen : GenerationInput m}
      {W : CartanGenerationWitness m} {B : AnalyticGenerationNormalization m}
      {ℓ ℓMax K' Cc Tb Tin' : ℝ}
      (e : GenerationParam m ≃L[ℂ] H1PassiveParameterV1 k),
    IsGenerationInput a_gen → IsGenerationPresentation P → IsProp61AnalyticWitness P a_gen Tb Tin' W →
    IsCartanGenerationWitness P a_gen W →
    IsUniformAnalyticNormalization P a_gen W B ℓ ℓMax K' Cc →
    let Param := H1PassiveParameterV1 k
    let K := a.retained ×ˢ closedBall (0 : ℂ) Rrad
    let Q := fun s : Param => O s.1 s.2
    let J₀ := F.base.rootAtlas
    let p := fun s => e.symm s
    let D := fun s => opToCalibratedAffine (Q s)
    let S := fun s => B.ray (p s) 1
    let Y := fun s => B.Y (p s) 1
    let E := fun s => storedEval (Y s) true
    let ψ := fun s x => φ (s,x)
    let agrees := fun s (C : CalibratedAffineTuple K5Chart) (h : CalibratedAffineHom K5Chart ι) =>
      IsCalibratedAffineObject (a_gen.label (p s)) C ∧
      (∀ i j, C.O i j ⊆ (S s).2.1 i j) ∧ HasH5StoredSkyRestriction C (S s) ∧
      IsCalibratedAffineComparison C (D s) h ∧ h.base =ᶠ[𝓝 (0 : MPt)] ψ s ∘ E s
    let ready₀ := fun s =>
      p s ∈ B.nearby ∧
      IsSkyIncidence (D s).U (D s).O (D s).phi (D s).alpha (D s).c (D s).Q ∧
      h4IsDarbouxCalibratedAffine (D s) ∧
      IsCalibratedAffineSkyLift (D s).O (D s).phi (D s).c (D s).Q (D s).a (D s).tau ∧
      IsFixedMarkIsometryVia (ψ s) (W.metric (p s) 1) (fun x => G (s,x)) ∧
      W.frame (p s) 1 =ᶠ[𝓝 (0 : Point)] (fun x => E₀ (s,x)) ∧
      ∃ C h, agrees s C h
    ∀ (domain : Set (GenerationParam m)), IsOpen domain → e ⁻¹' K ⊆ domain →
      (∀ q ∈ domain, ready₀ (e q)) →
    ∀ (I : K5Chart) (Ki : Set Param),
    IsCompact Ki → Ki ⊆ K ∩ ball center δ →
    let Base := Param × P9Pt
    let Reading := Base × H3ModQ
    let Sky := Ki ×ˢ {z : P9Pt | CompactModelSky z}
    let hit := fun x : Base => H x.1 (P.physicalChart I) (generationFlatToPhysical x.2)
    let read := fun (c : α) (x : Base) (q : H3ModQ) =>
      let j := J₀.index c
      AtlasInChart (Q x.1).OY (hit x) j ∧
      h912LegCoordV1 (Q x.1) j (q 0,q 1) = atlasCoord (Q x.1).phiY (hit x) j
    let core := fun (c : α) => {y : Reading | y.1 ∈ Sky ∧
      ((y.1.1,0),y.2) ∈ F.base.rootCore c ∧ read c y.1 y.2}
    let old := fun (c : α) (y : Reading) =>
      let σ := (Q y.1.1).modPatch (J₀.index c)
      (y.1.1,skySpinChart σ.1 σ.2 (y.2 0,y.2 1))
    let u := fun z : P9Pt => (![z 2,z 4] : H3ModQ)
    let model := fun v : H3ModQ => (![0,0,v 0,0,v 1] : P9Pt)
    let patch := fun (a₁ : α) (y : Reading) (width : ℝ) =>
      let s₀ := y.1.1
      let z₀ := y.1.2
      let q₀ := y.2
      let σ := P.physicalChart I
      let hit := fun x : Param × H3ModQ => H x.1 σ (generationFlatToPhysical (model x.2))
      let j := J₀.index a₁
      let σ₀ := (Q s₀).modPatch j
      let Rf := (J₀.line a₁).frame
      ((s₀,0),q₀) ∈ F.base.rootCore a₁ ∧ (s₀,0) ∈ J₀.X a₁ ∧ q₀ ∈ J₀.V a₁ ∧
      AtlasInChart (Q s₀).OY (H s₀ σ (generationFlatToPhysical z₀)) j ∧
      h912LegCoordV1 (Q s₀) j (q₀ 0,q₀ 1) =
        atlasCoord (Q s₀).phiY (H s₀ σ (generationFlatToPhysical z₀)) j ∧
      ∃ (Δ₀ : Set Param) (V₀ : Set H3ModQ) (angle : Param × H3ModQ → H3ModQ),
      let l := fun p : Param × H3ModQ => ((p.1,(0 : MPt)),angle p)
      let v := fun p => (angle p 0,angle p 1)
      (IsOpen Δ₀ ∧ s₀ ∈ Δ₀ ∧ Δ₀ ⊆ ball center δ ∧
      IsOpen V₀ ∧ (u z₀) ∈ V₀ ∧ (∀ u ∈ V₀, ‖u 0‖ < 5/4 ∧ ‖u 1‖ < 5/4) ∧
      angle (s₀,(u z₀)) = q₀ ∧ AnalyticOnNhd ℂ angle (Δ₀ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => h912LegCoordV1 (Q p.1) j (v p)) (Δ₀ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => (Q p.1).skyFrame 0 j (v p)) (Δ₀ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => Rf.line (l p) 1) (Δ₀ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => Rf.relativeSquare (l p)) (Δ₀ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => Rf.baseFrame (l p).1) (Δ₀ ×ˢ V₀) ∧
      ∀ p ∈ Δ₀ ×ˢ V₀,
        let M := Q p.1
        let y := h912LegCoordV1 M j (v p)
        let t := M.Q 0 σ₀.1 σ₀.2 (v p)
        (p.1,0) ∈ J₀.X a₁ ∧ angle p ∈ J₀.V a₁ ∧ M.modPatch j = σ₀ ∧
        AtlasSame M.OY M.phiY (hit p) t ∧
        AtlasInChart M.OY (hit p) j ∧ AtlasInChart M.OY t j ∧
        y = atlasCoord M.phiY (hit p) j ∧
        (∀ b d z, AtlasSame M.OY M.phiY (hit p) (M.Q 0 b d z) ↔
          P1P1Same b d z σ₀.1 σ₀.2 (v p)) ∧
        (∀ h : ℂ, h ≠ 0 → (v p,h) ∈ M.modDom 0 j) ∧
        M.skyFrame 0 j (v p) ≠ 0 ∧ Rf.line (l p) 1 ≠ 0 ∧
        Rf.relativeSquare (l p) ≠ 0 ∧ Rf.baseFrame (l p).1 ≠ 0 ∧
        ∀ old : H4OriginalRootAtEndpointV1 (α := α) M 0,
          h4EndpointKeepsRootAtlasV1 J₀ (p.1,0) old →
          old.atlas.index a₁ = j ∧ 0 ∈ old.atlas.X a₁ ∧ angle p ∈ old.atlas.V a₁ ∧
          old.atlas.standard a₁ 0 = J₀.standard a₁ (p.1,0) ∧
          (old.atlas.line a₁).frame.line (0,angle p) = Rf.line (l p) ∧
          (old.atlas.line a₁).frame.relativeSquare (0,angle p) = Rf.relativeSquare (l p) ∧
          (old.atlas.line a₁).frame.baseFrame 0 = Rf.baseFrame (l p).1 ∧
          h912LegCoordV1 M (old.atlas.index a₁) (v p) = atlasCoord M.phiY (hit p) j) ∧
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
      (0 < ρ ∧ (∀ s ∈ N, ready₀ s ∧ s ∈ ball center δ) ∧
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
            c s z = h.unit l j (y l z) * Y s (.multiplier I l false) z ∧ c s z ≠ 0)) ∧
      ∃ (Δ : Set (H1PassiveParameterV1 k)) (a₀ b₀ : ℝ)
        (L Tgt V W' : Set F1PhasePt) (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        let F₁ := fun s => f1ContactSymplect (f s) (c s)
        let J := fun s => f1ContactSymplect (g s) (fun w => (c s (g s w))⁻¹)
        (IsOpen Δ ∧ s₀ ∈ Δ ∧ Δ ⊆ N ∧ 0 < a₀ ∧ a₀ ≤ ρ ∧ 0 < b₀ ∧ b₀ ≤ ρ ∧
        L ⊆ h2ConicTube (p9ToH2Pt (f s₀ z₀)) ρ ∧ Tgt ⊆ h2ConicTube (p9ToH2Pt z₀) ρ ∧
        h2ConicTube (p9ToH2Pt (f s₀ z₀)) b₀ ⊆ V ∧ h2ConicTube (p9ToH2Pt z₀) a₀ ⊆ W' ∧
        h912InverseEdgeV1 Δ L Tgt V W' F₁ J kQ kInv ∧
        (∀ s ∈ Δ, ∀ u ∈ V, F₁ s (J s u) = u) ∧
        AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => F₁ u.1 u.2) (Δ ×ˢ Tgt) ∧
        AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => J u.1 u.2) (Δ ×ˢ V) ∧
        (∀ u ∈ Tgt, u.2 0 ≠ 0 ∧ f1PhaseToContact u ∈ Z ∧
          f1ContactToPhase (f1PhaseToContact u) (u.2 0) = u) ∧
        (∀ s ∈ Δ, ∀ z ∈ ball z₀ a₀, f s z ∈ Z' ∧
          ∀ d : ℂ, d ≠ 0 →
            let x := f1ContactToPhase z d
            let y := f1ContactToPhase (f s z) ((c s z)⁻¹ * d)
            x ∈ W' ∧ F₁ s x = y ∧ y ∈ V ∧ J s y = x ∧
            f1ContactToPhase (f s z) d ∈ V ∧
            J s (f1ContactToPhase (f s z) d) = f1ContactToPhase z (c s z * d) ∧
            f1ContactToPhase z (c s z * d) ∈ W') ∧
        ∀ s ∈ Δ, ∀ u ∈ W',
          F₁ s u ∈ V ∧ J s (F₁ s u) = u ∧
          ∃ Δ' D', IsOpen Δ' ∧ s ∈ Δ' ∧ Δ' ⊆ Δ ∧ IsOpen D' ∧ f1IsConic D' ∧
            F₁ s u ∈ D' ∧ D' ⊆ V ∧ (∀ t ∈ Δ', MapsTo (J t) D' W') ∧
            h912InverseEdgeV1 Δ' Tgt V W' D' J F₁ kInv kQ) ∧
        ∃ (η ε : ℝ) (t : GenerationParam m × P9Pt → ℂ),
          let Ns := ball s₀ η
          let Z₁ := ball z₀ ε
          let Z₂ := ball (f s₀ z₀) η
          let clock := fun s z => t (p s,z)
          let d := fun s z => τ s z - (c s z)⁻¹ * clock s z
          let dInv := fun s w => -(c s (g s w)) * d s (g s w)
          let fw := fun s z (u : ℂ) => (c s z)⁻¹ * u + d s z
          let bw := fun s w (u : ℂ) => c s (g s w) * u + dInv s w
          (0 < η ∧ η ≤ ε ∧ ε ≤ a₀ ∧ Ns ⊆ Δ ∧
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
                  h5JetEq n z₁ (c s) (fun z => u z * Y s (.multiplier I l false) z)) ∧
          let site := fun s : Param => (s,(0 : MPt))
          let ray := fun s (q : H3ModQ) => h912LegCoordV1 (Q s) j (q 0,q 1)
          let x₀ := f1ContactToPhase (ray s₀ q₀) 1
          ∃ (Δᵣ : Set Param) (Dᵣ : Set F1PhasePt),
            IsOpen Δᵣ ∧ s₀ ∈ Δᵣ ∧ Δᵣ ⊆ Δ ∧ IsOpen Dᵣ ∧ f1IsConic Dᵣ ∧
            x₀ ∈ Dᵣ ∧ Dᵣ ⊆ V ∧ (∀ s ∈ Δᵣ, MapsTo (J s) Dᵣ W') ∧
            h912InverseEdgeV1 Δᵣ Tgt V W' Dᵣ J F₁ kInv kQ ∧
            ∃ (B₀ : Set (H1PassivePointV1 k)) (U₀ : Set F1PhasePt)
              (chart : Thm912MovingModuleChartV1Projective F a₁ (site s₀) q₀ B₀ U₀),
              IsOpen B₀ ∧ site s₀ ∈ B₀ ∧ B₀ ⊆ F.skyParent ∧
              IsOpen U₀ ∧ f1IsConic U₀ ∧ x₀ ∈ U₀ ∧ (∀ x ∈ B₀, U₀ ⊆ (Q x.1).UOp j) ∧
              let act := fun s => h912RechartActV1 (Q s) 0 j (kInv s)
              let read := fun (Δ : Set (H1PassiveParameterV1 k)) (Y : Set H3ModQ)
                  (z h : ℝ) (M N : Set F1PhasePt) =>
                (∀ s ∈ Δ, h912RechartedModuleV1 (Q s) 0 j (kInv s) M N (h1SymbolCone Y)) ∧
                ∀ (m d : ℤ) (P : H1PassiveParameterV1 k → F1ZSym) (v : H1PassiveParameterV1 k → OpModSec)
                  {B₁ B₂ : Set (H1PassiveParameterV1 k)} {S : Set F1PhasePt} {Z : Set H3ModQ},
                  let old := fun s => kInv s (P s)
                  let st := fun s => chart.straight (site s) (old s)
                  let input := fun s => chart.iso (site s) (v s)
                  let actual := fun s => chart.iso (site s) (act s (P s) (v s))
                  let model := fun s => opStdModAct m d (st s) (input s)
                  Δ ⊆ B₁ → N ⊆ S → Δ ⊆ B₂ → Y ⊆ Z →
                  f4FamilyIsAnalytic m B₁ S P →
                  (∀ s ∈ B₂, opModIsAnalytic d (h1SymbolCone Z) (v s)) →
                  h4JointModuleFamilyV1 B₂ Z d input →
                  f4FamilyIsAnalytic m Δ M old ∧ f4FamilyIsAnalytic m Δ (h3Tube Y z h) st ∧
                  (∀ s ∈ Δ, opModEqOn (h1SymbolCone Y) (actual s) (model s)) ∧
                  h4JointModuleFamilyV1 Δ Y (m+d) actual ∧ h4JointModuleFamilyV1 Δ Y (m+d) model ∧
                  ∀ (l : ℤ) (n : ℕ) (x : H1PassiveParameterV1 k × H3ModPt), x ∈ Δ ×ˢ h3ConeDom Y →
                    h5JetEq n x (fun u => actual u.1 l (u.2.1 0,u.2.1 1) u.2.2)
                      (fun u => model u.1 l (u.2.1 0,u.2.1 1) u.2.2)
              ∃ (Γ : Set Param) (r z h : ℝ) (M N : Set F1PhasePt),
                let Y := ball q₀ r
                (IsOpen Γ ∧ s₀ ∈ Γ ∧ Γ ⊆ Δ₀ ∧ Γ ⊆ site ⁻¹' chart.Ω ∧ Γ ⊆ Δᵣ ∧
                0 < r ∧ Y ⊆ ball q₀ 1 ∧ Y ⊆ Metric.ball q₀ chart.rV ∧
                0 < z ∧ z ≤ chart.rZ ∧ 0 < h ∧ h ≤ chart.rTh ∧
                IsOpen M ∧ f1IsConic M ∧ x₀ ∈ M ∧ M ⊆ V ∧ M ⊆ chart.U_rev ∧ M ⊆ Dᵣ ∧
                IsOpen N ∧ f1IsConic N ∧ J s₀ x₀ ∈ N ∧ N ⊆ Tgt ∧ N ⊆ W' ∧
                (∀ s ∈ Γ, MapsTo (chart.phi (site s)) (h3Tube Y z h) M) ∧ (∀ s ∈ Γ, MapsTo (J s) M N) ∧
                (∀ s ∈ Γ, ∀ q ∈ Y, ∀ t : ℂ, t ≠ 0 →
                  let y := f1ContactToPhase (ray s q) t
                  y ∈ M ∧ J s y ∈ N ∧ F₁ s (J s y) = y) ∧
                read Γ Y z h M N ∧
                ∀ Γ' Y' z' h', IsOpen Γ' → Γ' ⊆ Γ → IsOpen Y' → Y' ⊆ Y →
                  0 < z' → z' ≤ z → 0 < h' → h' ≤ h → read Γ' Y' z' h' M N) ∧
                width ≤ η ∧ ball s₀ width ⊆ Δ₀ ∧ MapsTo u (ball z₀ width) V₀ ∧
                (∀ s ∈ ball s₀ width, p s ∈ domain) ∧
                ball s₀ width ⊆ Γ ∧ (∀ s ∈ ball s₀ width, ∀ z ∈ ball z₀ width, angle (s,u z) ∈ Y) ∧
                ∀ s ∈ ball s₀ width, ∀ z ∈ ball z₀ width, CompactModelSky z →
                  let r := angle (s,u z)
                  let x := f1ContactToPhase z (c s z)
                  let y := f1ContactToPhase (f s z) 1
                  s ∈ Δ ∧ (s,0) ∈ J₀.X a₁ ∧ r ∈ J₀.V a₁ ∧
                  h912LegCoordV1 (Q s) j (r 0,r 1) = f s z ∧
                  x ∈ W' ∧ F₁ s x = y ∧ y ∈ V ∧ J s y = x ∧ y ∈ M ∧ x ∈ N ∧
                  ∀ old : H4OriginalRootAtEndpointV1 (α := α) (Q s) 0,
                    h4EndpointKeepsRootAtlasV1 J₀ (s,0) old →
                    0 ∈ old.atlas.X a₁ ∧ r ∈ old.atlas.V a₁ ∧
                    let f₀ := h912LegCoordV1 (Q s) (old.atlas.index a₁) (r 0,r 1)
                    f₀ = f s z ∧ F₁ s x = f1ContactToPhase f₀ 1
    (∀ c, ∀ y ∈ core c, ∃ w > 0, patch c y w) ∧
    T2Space SkySpinPoint ∧ IsCompact Sky ∧
    (∀ x ∈ Sky, ∃ c q, (x,q) ∈ core c) ∧
    (∀ c (x : Base) q, ((x.1,0),q) ∈ F.base.rootCore c →
      let σ := (Q x.1).modPatch (J₀.index c)
      (read c x q ↔ AtlasSame (Q x.1).OY (Q x.1).phiY (hit x)
        ((Q x.1).Q 0 σ.1 σ.2 (q 0,q 1)))) ∧
    (∀ c, IsCompact (core c) ∧ ContinuousOn (old c) (core c) ∧
      IsCompact (old c '' core c) ∧ IsClosed (old c '' core c) ∧
      ∀ x q q', (x,q) ∈ core c → (x,q') ∈ core c → q = q') ∧
    ∀ Good : α → Reading → ℝ → Prop,
      (∀ c, ∀ y ∈ core c, ∀ w > 0, patch c y w →
        ∃ v > 0, v ≤ w ∧ Good c y v) →
      ∃ (n : α → ℕ) (z : (Σ c, Fin (n c)) → Reading)
        (radius width : (Σ c, Fin (n c)) → ℝ) (margin : ℝ),
        let Tag := Σ c, Fin (n c)
        let L := fun t : Tag => core t.1 ∩ closedBall (z t) (radius t)
        let A := fun t => Prod.fst '' L t
        0 < margin ∧
        (∀ t : Tag, z t ∈ L t ∧ 0 < radius t ∧ radius t + margin ≤ width t ∧
          (Good t.1 (z t) (width t) ∧ ∃ w ≥ width t, patch t.1 (z t) w) ∧
          IsCompact (L t) ∧
          IsCompact (A t) ∧ IsClosed (A t) ∧
          IsCompact (old t.1 '' L t) ∧ IsClosed (old t.1 '' L t)) ∧
        (∀ c, ∀ y ∈ core c, ∃ j, y ∈ ball (z ⟨c,j⟩) (radius ⟨c,j⟩) ∧ y ∈ L ⟨c,j⟩) ∧
        (⋃ t, A t) = Sky ∧
        ∀ (U : ↥Sky → Set Base) (V : ↥Sky → Tag → Set Base),
          (∀ x, U x ∈ 𝓝 x.val) →
          (∀ x t, x.val ∈ A t → V x t ∈ 𝓝 x.val) →
          ∃ (m : ℕ) (W : Fin m → Set Base) (tag : Fin m → Tag) (pt ctr : Fin m → ↥Sky),
            Sky ⊆ ⋃ b, W b ∧
            ∀ b, IsOpen (W b) ∧ (pt b).val ∈ W b ∩ A (tag b) ∧
              IsCompact (h4ClosedStar W b) ∧ h4ClosedStar W b ⊆ U (ctr b) ∧
              (∀ t, (h4ClosedStar W b ∩ A t).Nonempty → (ctr b).val ∈ A t) ∧
              (∀ t, (ctr b).val ∈ A t → h4ClosedStar W b ⊆ V (ctr b) t) ∧
              ∀ d, (closure (W b) ∩ closure (W d)).Nonempty →
                (ctr b).val ∈ A (tag d) ∧ closure (W d) ⊆ h4ClosedStar W b

end ProjectiveTwistorEinsteinGerms.Cards
end
