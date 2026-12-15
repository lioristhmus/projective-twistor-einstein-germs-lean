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
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix BigOperators

/-- H.1, H.4 and J.6. Keep the supplied family, normal window, generated
data, hit charts and shrunk parameter cores. Choose the enriched mixed
patches once for all charts. The very same labels and widths give one
positive buffer, cover every old root reading and support a common
closed-star refinement in the original parameter and sky space.
The two standard module maps and their jets belong to each patch.
Comparisons of distinct patches are separate. -/
def T_9_12_mixed_global_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {Ω Ω' : Set (H1PassiveParameterV1 k)} {r₀ d₀ s₀ w₀ R T : ℝ}
    {G N₀ E₀ A : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ ψ₀ : H1PassiveParameterV1 k × Point → Point}
    {γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point},
    HasH1FaithfulSeparatedGermAtV3Projective F →
    Thm912ComplexNormalWindowV1 Ω (fun s => L s.1 s.2) r₀ d₀ s₀ w₀ G N₀ E₀ φ ψ₀ →
    Ω' ⊆ Ω → 0 < R → (∀ x ∈ Ω' ×ˢ ball (0 : Point) R, A x = E₀ x) →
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
    ∀ {l : ℕ} (center : Fin l → Param) (δ r_e : Fin l → ℝ)
      (H : Fin l → Param → Bool × Bool → P9Pt → ι × P9Pt)
      (τH : Fin l → Param → Bool × Bool → P9Pt → ι → ℂ) (gap : ℝ),
    let Ki := fun i => K ∩ closedBall (center i) (δ i - gap)
    (∀ i, Thm912ComplexSkyChartV1 O Ω' R T G A φ γ (center i) (δ i) (r_e i) (H i) (τH i)) →
    K ⊆ ⋃ i, Ki i → (∀ i, Ki i ⊆ ball (center i) (δ i)) →
    let Base := Param × P9Pt
    let Reading := Base × H3ModQ
    let X := Param × SkySpinPoint
    let Sky : Set X := K ×ˢ univ
    let models := fun i => Ki i ×ˢ {z : P9Pt | CompactModelSky z}
    let hit := fun i I (x : Base) => H i x.1 (P.physicalChart I) (generationFlatToPhysical x.2)
    let read := fun i I c (x : Base) (q : H3ModQ) =>
      let j := J₀.index c
      AtlasInChart (Q x.1).OY (hit i I x) j ∧
      h912LegCoordV1 (Q x.1) j (q 0,q 1) = atlasCoord (Q x.1).phiY (hit i I x) j
    let core := fun i I c => {y : Reading | y.1 ∈ models i ∧
      ((y.1.1,0),y.2) ∈ F.base.rootCore c ∧ read i I c y.1 y.2}
    let patch := fun c s => (Q s).modPatch (J₀.index c)
    let old := fun c (y : Reading) =>
      let σ := patch c y.1.1
      (y.1.1,skySpinChart σ.1 σ.2 (y.2 0,y.2 1))
    let u := fun z : P9Pt => (![z 2,z 4] : H3ModQ)
    let model := fun v : H3ModQ => (![0,0,v 0,0,v 1] : P9Pt)
    -- The last argument is the actual width used by the refinement.
    let joined := fun
      (s₀ : H1PassiveParameterV1 k) (z₀ : P9Pt) (a₁ : α) (r₀ : H3ModQ)
      (B₀ : Set (H1PassivePointV1 k)) (U₀ : Set F1PhasePt)
      (I : Thm912MovingModuleChartV1Projective F a₁ (s₀,0) r₀ B₀ U₀)
      (Δ₀ : Set (H1PassiveParameterV1 k)) (V₀ : Set H3ModQ)
      (angle : H1PassiveParameterV1 k × H3ModQ → H3ModQ)
      (f g : H1PassiveParameterV1 k → P9Pt → P9Pt)
      (c : H1PassiveParameterV1 k → P9Pt → ℂ) (ρ width : ℝ)
      (Δ : Set (H1PassiveParameterV1 k)) (a₀ : ℝ) (Tgt V W' : Set F1PhasePt)
      (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym) (kept : ℝ) =>
      let B := H1PassiveParameterV1 k
      let Q := fun s : B => O s.1 s.2
      let j₀ := F.base.rootAtlas.index a₁
      let u := fun z : P9Pt => (![z 2,z 4] : H3ModQ)
      let Z := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
      let q₀ := u z₀
      let ray := fun (s : B) (r : H3ModQ) => h912LegCoordV1 (Q s) j₀ (r 0,r 1)
      let χ := fun (s : B) (q : H3ModQ) => angle (s,q)
      let η := fun (s : B) (r : H3ModQ) => u (g s (ray s r))
      let j := fun s : B => I.phi (s,0)
      let h := fun s q => (j s (h1ChosenStraighteningAxisV1 q 1)).2 0
      let Φ := fun s => f1ContactSymplect (f s) (c s)
      let lam := fun s q => (c s (Z q) * h s (χ s q))⁻¹
      let e := fun s => (Q s).coneFrame 0
      let sky := fun p : B × H3ModQ => (Q p.1).skyFrame 0 j₀ (angle p 0,angle p 1)
      let line := fun p : B × H3ModQ =>
        (F.base.rootAtlas.line a₁).frame.line ((p.1,0),angle p) 1
      let old := fun s => e s * sky (s,q₀) / line (s,q₀)
      let m := fun s => c s z₀ * line (s,q₀) / (e s * sky (s,q₀))
      let Ψ := fun s => f1ContactSymplect (g s) (fun w => (c s (g s w))⁻¹)
      let site := fun s : B => (s,(0 : MPt))
      let jInv := fun s => I.phiInv (site s)
      let kj := fun s => I.straight (site s)
      let kjInv := fun s => I.straightInv (site s)
      let Vj := ball r₀ I.rV
      let S₀ := h3Tube Vj I.rZ I.rTh
      let exchange := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
      let undo := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
      let i := fun _ : B => f1ContactSymplect exchange (fun _ => 1)
      let iInv := fun _ : B => f1ContactSymplect undo (fun _ => 1)
      ∃ (Bi : Set B) (ρi ai bi : ℝ) (Ni Li Wi : Set F1PhasePt)
        (ki kiInv : B → F1ZSym → F1ZSym) (Bj : Set B) (Lj Wj : Set F1PhasePt)
        (Ωχ : Set B) (Yt Ys : Set H3ModQ) (R : B → H3ModQ → ℂ)
        (Ω₀ : Set B) (Xt Xs : Set H3ModQ),
        let Vi := ball q₀ ρi
        let T₀ := h3Tube Vi ai bi
        let G := h912RechartPhaseV1 i Φ jInv
        let H := h912RechartPhaseV1 j Ψ iInv
        let K := h912RechartOpV1 ki kQ kjInv
        let K' := h912RechartOpV1 kj kInv kiInv
        (∀ s ∈ Δ, h1ChosenStraighteningLiouvilleV1 (Φ s) Tgt) ∧
        (IsOpen Bi ∧ s₀ ∈ Bi ∧
        0 < ρi ∧ IsOpen Vi ∧ IsPreconnected Vi ∧ q₀ ∈ Vi ∧ 0 < ai ∧ 0 < bi ∧ Ni ⊆ W' ∧
        h912InverseEdgeV1 Bi Ni T₀ Li Wi i iInv ki kiInv ∧
        AnalyticOnNhd ℂ (fun u : B × F1PhasePt => i u.1 u.2) (Bi ×ˢ T₀) ∧
        AnalyticOnNhd ℂ (fun u : B × F1PhasePt => iInv u.1 u.2) (Bi ×ˢ Ni) ∧
        (∀ p ∈ Bi, ∀ x ∈ Ni, i p (iInv p x) = x) ∧
        h1ChosenStraighteningAxisV1 q₀ 1 ∈ Wi ∧
        (∃ (D : Set B) (r : ℝ), IsOpen D ∧ s₀ ∈ D ∧ 0 < r ∧
          ∀ p ∈ D, h1ChosenStraighteningLiouvilleV1 (i p)
            {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,q₀ 0,0,0,q₀ 1] : P9Pt) r}) ∧
        Wi = T₀ ∧ (∀ p ∈ Bi, Li = i p '' T₀) ∧
        (∀ p ∈ Bi, h1ChosenStraighteningLiouvilleV1 (i p) T₀ ∧
          h1ChosenStraighteningLiouvilleV1 (iInv p) Ni) ∧
        ∀ q ∈ Vi, ∀ t : ℂ, t ≠ 0 →
          h1ChosenStraighteningAxisV1 q t ∈ Wi ∧ f1ContactToPhase (Z q) t ∈ Li ∧
          ∀ p ∈ Bi, i p (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase (Z q) t ∧
            iInv p (f1ContactToPhase (Z q) t) = h1ChosenStraighteningAxisV1 q t) ∧
        (IsOpen Bj ∧ s₀ ∈ Bj ∧ MapsTo site Bj I.Ω ∧
        h912InverseEdgeV1 Bj I.U_rev S₀ Lj Wj j jInv kj kjInv ∧
        AnalyticOnNhd ℂ (fun u : B × F1PhasePt => j u.1 u.2) (Bj ×ˢ S₀) ∧
        AnalyticOnNhd ℂ (fun u : B × F1PhasePt => jInv u.1 u.2) (Bj ×ˢ I.U_rev) ∧
        (∀ s ∈ Bj, ∀ x ∈ I.U_rev, j s (jInv s x) = x) ∧
        h1ChosenStraighteningAxisV1 r₀ 1 ∈ Wj ∧
        j s₀ (h1ChosenStraighteningAxisV1 r₀ 1) ∈ Lj ∧
        (∃ (Δ : Set B) (ρ : ℝ), IsOpen Δ ∧ s₀ ∈ Δ ∧ 0 < ρ ∧
          ∀ s ∈ Δ, h1ChosenStraighteningLiouvilleV1 (j s)
            {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,r₀ 0,0,0,r₀ 1] : P9Pt) ρ}) ∧
        AnalyticOnNhd ℂ (fun u : B × H3ModQ => h u.1 u.2) (Bj ×ˢ Vj) ∧
        (∀ s ∈ Bj, ∀ q ∈ Vj, h s q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
          j s (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase (ray s q) (h s q * t)) ∧
        (∀ s ∈ Bj, ∀ t : ℂ, t ≠ 0 → f1ContactToPhase (ray s r₀) t ∈ Lj)) ∧
        (IsOpen Ωχ ∧ s₀ ∈ Ωχ ∧ IsOpen Yt ∧ q₀ ∈ Yt ∧ IsOpen Ys ∧ χ s₀ q₀ ∈ Ys ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Ωχ ×ˢ Yt) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ωχ ×ˢ Ys) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => R p.1 p.2) (Ωχ ×ˢ Yt) ∧
        (∀ s ∈ Ωχ, LeftInvOn (η s) (χ s) Yt) ∧
        (∀ s ∈ Ωχ, ∀ q ∈ Yt, R s q ≠ 0 ∧ (R s q) ^ 2 =
          (fderiv ℂ (fun w => χ s w 0) q ![1,0] * fderiv ℂ (fun w => χ s w 1) q ![0,1] -
           fderiv ℂ (fun w => χ s w 0) q ![0,1] * fderiv ℂ (fun w => χ s w 1) q ![1,0])) ∧
        Ωχ ⊆ Δ₀ ∧ Ωχ ⊆ ball s₀ ρ ∧ Ωχ ⊆ ball s₀ width ∧
        Yt ⊆ V₀ ∧ MapsTo Z Yt (ball z₀ ρ) ∧ MapsTo Z Yt (ball z₀ width) ∧
        (∀ s ∈ Ωχ, MapsTo (χ s) Yt Ys) ∧
        (∀ s ∈ Ωχ, ∀ q ∈ Yt, f s (Z q) = ray s (χ s q)) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => ray p.1 p.2) (Ωχ ×ˢ Ys) ∧
        (∀ s ∈ Ωχ, MapsTo (ray s) Ys (ball (f s₀ z₀) ρ)) ∧
        (∀ s ∈ Ωχ, (s,0) ∈ F.base.rootAtlas.X a₁) ∧ Ys ⊆ F.base.rootAtlas.V a₁) ∧
        (IsOpen Ω₀ ∧ s₀ ∈ Ω₀ ∧ IsOpen Xt ∧ q₀ ∈ Xt ∧ IsOpen Xs ∧ χ s₀ q₀ ∈ Xs ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Ω₀ ×ˢ Xt) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ω₀ ×ˢ Xs) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => R p.1 p.2) (Ω₀ ×ˢ Xt) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => lam p.1 p.2) (Ω₀ ×ˢ Xt) ∧
        (∀ s ∈ Ω₀, LeftInvOn (η s) (χ s) Xt) ∧
        (∀ s ∈ Ω₀, ∀ q ∈ Xt, R s q ≠ 0 ∧ (R s q) ^ 2 =
          (fderiv ℂ (fun w => χ s w 0) q ![1,0] * fderiv ℂ (fun w => χ s w 1) q ![0,1] -
           fderiv ℂ (fun w => χ s w 0) q ![0,1] * fderiv ℂ (fun w => χ s w 1) q ![1,0])) ∧
        i s₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ W' ∧
        (∀ q ∈ Xt, ∀ s ∈ Ω₀, lam s q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
          Φ s (i s (h1ChosenStraighteningAxisV1 q t)) =
            j s (h1ChosenStraighteningAxisV1 (χ s q) (lam s q * t))) ∧
        Ω₀ ⊆ Ωχ ∧ Ω₀ ⊆ Bj ∧ Ω₀ ⊆ Bi ∧ Ω₀ ⊆ Δ ∧
        Xt ⊆ Yt ∧ Xt ⊆ Vi ∧ Xs ⊆ Ys ∧ Xs ⊆ ball r₀ I.rV ∧
        MapsTo Z Xt (ball z₀ a₀) ∧ (∀ s ∈ Ω₀, MapsTo (χ s) Xt Xs) ∧
        (∀ s ∈ Ω₀, ∀ q ∈ Xt, f s (Z q) = ray s (χ s q) ∧
          ∀ t : ℂ, t ≠ 0 → i s (h1ChosenStraighteningAxisV1 q t) ∈ W') ∧
        AnalyticOnNhd ℂ old Ω₀ ∧ AnalyticOnNhd ℂ m Ω₀ ∧ (∀ s ∈ Ω₀, m s ≠ 0) ∧
        ∀ s ∈ Ω₀, e s ≠ 0 ∧ sky (s,q₀) ≠ 0 ∧ line (s,q₀) ≠ 0 ∧
          old s ≠ 0 ∧ m s = c s z₀ / old s ∧ m s * old s = c s z₀ ∧
          ∀ b : ℂ, b ≠ 0 →
            b⁻¹ * b = 1 ∧ (b⁻¹)^2 * b^2 = 1 ∧
            ∀ d : ℂ, (d = m s * b ↔ d * old s = c s z₀ * b) ∧
              (d = m s * b → d ≠ 0 ∧ b⁻¹ * d = m s ∧ (b⁻¹)^2 * d^2 = (m s)^2 ∧
              (b⁻¹ * d)^2 * (old s)^2 = (c s z₀)^2 ∧
              d⁻¹ * b = (m s)⁻¹ ∧ (d⁻¹)^2 * b^2 = ((m s)⁻¹)^2 ∧
              b * (b⁻¹ * d) = d ∧ (b⁻¹ * d) * (d⁻¹ * b) = 1)) ∧
      ∃ (Ω : Set B) (ρt ρs zt ht zs hs : ℝ) (X Y M N : Set F1PhasePt),
        let Vt := ball q₀ ρt
        let Vs := ball (χ s₀ q₀) ρs
        let T := h3Tube Vt zt ht
        let S := h3Tube Vs zs hs
        let J := R
        (Ω ⊆ Ω₀ ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧ Ω ⊆ Δ ∧
        0 < ρt ∧ Vt ⊆ Xt ∧ Vt ⊆ Vi ∧ 0 < ρs ∧ Vs ⊆ Xs ∧ Vs ⊆ Vj ∧
        zt ≤ ai ∧ ht ≤ bi ∧ zs ≤ I.rZ ∧ hs ≤ I.rTh ∧
        T ⊆ Wi ∧ S ⊆ Wj ∧
        h912OldTubesV1 Ω T₀ S₀ T S X Y M N Li Lj W' V i iInv j jInv Φ Ψ ∧
        (∀ p ∈ Ω, MapsTo (H p) S T₀) ∧
        IsOpen Ω ∧ s₀ ∈ Ω ∧
        IsOpen Vs ∧ IsPreconnected Vs ∧
        IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧
        0 < zs ∧ 0 < hs ∧ 0 < zt ∧ 0 < ht ∧
        AnalyticOnNhd ℂ (fun p : B × F1PhasePt => G p.1 p.2)
          (Ω ×ˢ T) ∧
        AnalyticOnNhd ℂ (fun p : B × F1PhasePt => H p.1 p.2)
          (Ω ×ˢ S) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Ω ×ˢ Vt) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ω ×ˢ Vs) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => lam p.1 p.2) (Ω ×ˢ Vt) ∧
        AnalyticOnNhd ℂ (fun p : B × H3ModQ => J p.1 p.2) (Ω ×ˢ Vt) ∧
        (∀ μ ∈ Ω, ∀ q ∈ Vt,
          χ μ q ∈ Vs ∧ η μ (χ μ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
          (J μ q) ^ 2 =
            (fderiv ℂ (fun w => χ μ w 0) q ![1, 0] * fderiv ℂ (fun w => χ μ w 1) q ![0, 1] -
             fderiv ℂ (fun w => χ μ w 0) q ![0, 1] * fderiv ℂ (fun w => χ μ w 1) q ![1, 0])) ∧
        (∀ μ ∈ Ω,
          Set.MapsTo (G μ) T S ∧
          (∀ pt ∈ T, H μ (G μ pt) = pt) ∧
          (∀ pt ∈ T, ∀ c : ℂ, c ≠ 0 →
            G μ (pt.1, c • pt.2) = ((G μ pt).1, c • (G μ pt).2)) ∧
          (∀ pt ∈ T, ∀ v : F1PhasePt,
            ∑ a : Fin 3, (G μ pt).2 a * (fderiv ℂ (G μ) pt v).1 a =
              ∑ a : Fin 3, pt.2 a * v.1 a) ∧
          (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 →
            G μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0]))) ∧
        (∀ μ ∈ Ω, f1IsSheafLocalOpMap S T (K μ) (G μ)) ∧
        (∀ μ ∈ Ω, f1IsSheafLocalOpMap T S (K' μ) (H μ)) ∧
        (∀ μ ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
          Set.MapsTo (G μ) V2 V1 → Set.MapsTo (H μ) V1 V2 →
          (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' μ (K μ P)) P) ∧
          (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K μ (K' μ Q)) Q)) ∧
        (∀ (Δ : Set B) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : B → F1ZSym),
          IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
          (∀ μ ∈ Δ, Set.MapsTo (G μ) V2 V1) →
          h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => K μ (P μ))) ∧
        (∀ (Δ : Set B) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : B → F1ZSym),
          IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
          (∀ μ ∈ Δ, Set.MapsTo (H μ) V1 V2) →
          h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => K' μ (Q μ)))) ∧
        ∃ (Ω' : Set B) (St Rs Ss : Set H3ModQ) (z t : ℝ)
          (Bmod Cmod : B → OpModSec → OpModSec),
          let jets := fun (Δ : Set B) (Z : Set H3ModQ) (u v : B → OpModSec) =>
            ∀ (a : ℤ) (n : ℕ) (p : B × H3ModPt), p ∈ Δ ×ˢ h3ConeDom Z →
              h5JetEq n p (fun x => u x.1 a (x.2.1 0,x.2.1 1) x.2.2)
                (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
          let readJets := fun (Δ : Set B) (Z : Set H3ModQ) (v : B → OpModSec) =>
            ∀ u : B → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone Z) (u μ) (v μ)) → jets Δ Z u v
          (0 < kept ∧ kept ≤ width ∧ ball s₀ kept ⊆ Ω' ∧ MapsTo u (ball z₀ kept) St ∧
            ∀ s ∈ ball s₀ kept, ∀ z ∈ ball z₀ kept, angle (s,u z) ∈ Ss) ∧
          (IsOpen Ω' ∧ s₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
          IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧ St ⊆ Vt ∧
          IsOpen Rs ∧ IsPreconnected Rs ∧ Rs ⊆ Vs ∧ IsOpen Ss ∧ χ s₀ q₀ ∈ Ss ∧
          0 < z ∧ z ≤ zt ∧ 0 < t ∧ t ≤ ht ∧
          (∀ μ ∈ Ω',
            let X := χ μ '' St
            IsOpen X ∧ IsPreconnected X ∧ χ μ q₀ ∈ Ss ∧ Ss ⊆ X ∧ X ⊆ Rs ∧
            MapsTo (η μ) X St ∧
            opModPrincipal 0 (Bmod μ opModGen0) (q₀ 0,q₀ 1) 1 = m μ ∧
            (∀ p ∈ h1SymbolCone St, opModPrincipal 0 (Bmod μ opModGen0) p.1 p.2 =
              (m μ / J μ q₀) * J μ ![p.1.1,p.1.2]) ∧
            h4IsOpModSemiOn (h3Tube X zs hs) (h1SymbolCone X) (h1SymbolCone St)
              h4GermStdModAct h4GermStdModAct (K μ) (Bmod μ) ∧
            h4IsOpModSemiOn (h3Tube St z t) (h1SymbolCone St) (h1SymbolCone X)
              h4GermStdModAct h4GermStdModAct (K' μ) (Cmod μ) ∧
            (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
              opModEqOn (h1SymbolCone X) (Cmod μ (Bmod μ v)) v) ∧
            ∀ d w, opModIsAnalytic d (h1SymbolCone St) w →
              opModEqOn (h1SymbolCone St) (Bmod μ (Cmod μ w)) w) ∧
          h4JointModuleFamilyV1 Ω' St 0 (fun μ => Bmod μ opModGen0) ∧
          h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => Cmod μ opModGen0) ∧
          (∀ (Δ : Set B), IsOpen Δ → Δ ⊆ Ω' →
            (∀ d v, h4JointModuleFamilyV1 Δ Rs d v →
              h4JointModuleFamilyV1 Δ St d (fun μ => Bmod μ (v μ))) ∧
            ∀ d w, h4JointModuleFamilyV1 Δ St d w →
              h4JointModuleFamilyV1 Δ Ss d (fun μ => Cmod μ (w μ))) ∧
          (∀ (Δ : Set B) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
            IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
            ((∀ μ ∈ Δ, MapsTo (χ μ) Y X) → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
              h4JointModuleFamilyV1 Δ Y d (fun μ => Bmod μ (v μ))) ∧
            ((∀ μ ∈ Δ, X ⊆ χ μ '' Y) → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
              h4JointModuleFamilyV1 Δ X d (fun μ => Cmod μ (w μ)))) ∧
          ∀ μ ∈ Ω', ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
            (MapsTo (χ μ) Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
              h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
                h4GermStdModAct h4GermStdModAct (K μ) (Bmod μ)) ∧
            (X ⊆ χ μ '' Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
              h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
                h4GermStdModAct h4GermStdModAct (K' μ) (Cmod μ)) ∧
            (χ μ '' Y = X →
              (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
                opModEqOn (h1SymbolCone X) (Cmod μ (Bmod μ v)) v) ∧
              ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
                opModEqOn (h1SymbolCone Y) (Bmod μ (Cmod μ w)) w)) ∧
          (∀ n, ∀ p ∈ Ω' ×ˢ h3ConeDom St,
            h5JetEq n p (fun x => opModPrincipal 0 (Bmod x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
              (fun x => (m x.1 / J x.1 q₀) * J x.1 x.2.1)) ∧
          (∀ (Δ : Set B) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
            IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
            ((∀ μ ∈ Δ, MapsTo (χ μ) Y X) → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
              readJets Δ Y (fun μ => Bmod μ (v μ))) ∧
            ((∀ μ ∈ Δ, X ⊆ χ μ '' Y) → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
              readJets Δ X (fun μ => Cmod μ (w μ)))) ∧
          ∀ (Δ : Set B), IsOpen Δ → Δ ⊆ Ω' →
            (∀ d v, h4JointModuleFamilyV1 Δ Rs d v →
              jets Δ Ss (fun μ => Cmod μ (Bmod μ (v μ))) v) ∧
            ∀ d w, h4JointModuleFamilyV1 Δ St d w →
              jets Δ St (fun μ => Bmod μ (Cmod μ (w μ))) w
    -- Use the original reading and patch witnesses also in the three-edge word.
    let Good := fun (i : Fin l) (I : K5Chart) (a₁ : α) (y : Reading) (kept : ℝ) =>
      let H := H i
      let τH := τH i
      let center := center i
      let δ := δ i
      ∃ width ≥ kept, 0 < width ∧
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
              joined s₀ z₀ a₁ q₀ B₀ U₀ chart Δ₀ V₀ angle f g c ρ width
                Δ a₀ Tgt V W' kQ kInv kept ∧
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
    -- Keep the local conclusions with the chosen tags as explicit inputs.
    let row := fun (i : Fin l) (I : K5Chart) (n : α → ℕ) (z : (Σ c, Fin (n c)) → Reading)
        (radius width : (Σ c, Fin (n c)) → ℝ) (margin : ℝ) =>
        let Sky := models i
        let core := core i I
        let hit := hit i I
        let read := read i I
        let Good := Good i I
        (∀ c, ∀ y ∈ core c, ∃ w > 0, Good c y w) ∧
        T2Space SkySpinPoint ∧ IsCompact Sky ∧
        (∀ x ∈ Sky, ∃ c q, (x,q) ∈ core c) ∧
        (∀ c (x : Base) q, ((x.1,0),q) ∈ F.base.rootCore c →
          let σ := (Q x.1).modPatch (J₀.index c)
          (read c x q ↔ AtlasSame (Q x.1).OY (Q x.1).phiY (hit x)
            ((Q x.1).Q 0 σ.1 σ.2 (q 0,q 1)))) ∧
        (∀ c, IsCompact (core c) ∧ ContinuousOn (old c) (core c) ∧
          IsCompact (old c '' core c) ∧ IsClosed (old c '' core c) ∧
          ∀ x q q', (x,q) ∈ core c → (x,q') ∈ core c → q = q') ∧
        let Tag := Σ c, Fin (n c)
        let L := fun t : Tag => core t.1 ∩ closedBall (z t) (radius t)
        let A := fun t => Prod.fst '' L t
        0 < margin ∧
        (∀ t : Tag, z t ∈ L t ∧ 0 < radius t ∧ radius t + margin ≤ width t ∧
          Good t.1 (z t) (width t) ∧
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
    ∃ (n : Fin l → K5Chart → α → ℕ) (margin : Fin l → K5Chart → ℝ),
    let LocalTag := fun i I => Σ c, Fin (n i I c)
    let Tag := Σ i, Σ I, LocalTag i I
    ∃ (z : ∀ i I, LocalTag i I → Reading) (radius width : ∀ i I, LocalTag i I → ℝ),
    let ctr := fun t : Tag => z t.1 t.2.1 t.2.2
    let r := fun t : Tag => radius t.1 t.2.1 t.2.2
    let w := fun t : Tag => width t.1 t.2.1 t.2.2
    let label := fun t : Tag => t.2.2.1
    let L := fun t : Tag => core t.1 t.2.1 (label t) ∩ closedBall (ctr t) (r t)
    let e := fun t => old (label t)
    let A := fun t => e t '' L t
    (∀ i I, row i I (n i I) (z i I) (radius i I) (width i I) (margin i I)) ∧
    (∀ t : Tag, Good t.1 t.2.1 (label t) (ctr t) (w t)) ∧
    T2Space SkySpinPoint ∧ IsCompact Sky ∧
    (∃ μ > 0, (∀ i I, μ ≤ margin i I) ∧
      ∀ t, ctr t ∈ L t ∧ 0 < r t ∧ r t + μ ≤ w t ∧
        ∀ y ∈ L t, ball y μ ⊆ ball (ctr t) (w t)) ∧
    (∀ t, IsCompact (L t) ∧ ContinuousOn (e t) (L t) ∧ IsCompact (A t) ∧ IsClosed (A t) ∧
      ∀ y ∈ L t, y.1 ∈ models t.1 ∧ ((y.1.1,0),y.2) ∈ F.base.rootCore (label t) ∧
        read t.1 t.2.1 (label t) y.1 y.2) ∧
    (∀ i I, ∀ x ∈ models i, ∃ c j q, (x,q) ∈ L ⟨i,I,c,j⟩) ∧
    (∀ i, ∀ s ∈ Ki i, ∀ c q, ((s,0),q) ∈ F.base.rootCore c →
      ∃ I j z, ((s,z),q) ∈ L ⟨i,I,c,j⟩) ∧
    (∀ i, ∀ s ∈ Ki i, ∀ a b v, ∃ I c j z q,
      ((s,z),q) ∈ L ⟨i,I,c,j⟩ ∧
      P1P1Same a b v (patch c s).1 (patch c s).2 (q 0,q 1) ∧
      old c ((s,z),q) = (s,skySpinChart a b v)) ∧
    (∀ c d (y v : Reading), old c y = old d v ↔ y.1.1 = v.1.1 ∧
      P1P1Same (patch c y.1.1).1 (patch c y.1.1).2 (y.2 0,y.2 1)
        (patch d v.1.1).1 (patch d v.1.1).2 (v.2 0,v.2 1)) ∧
    (⋃ t, A t) = Sky ∧
    ∀ (U : ↥Sky → Set X) (V : ↥Sky → Tag → Set X) (G : ↥Sky → Tag → Set Reading),
      (∀ x, U x ∈ 𝓝 x.val) →
      (∀ x t, x.val ∈ A t → V x t ∈ 𝓝 x.val) →
      (∀ x t, ∀ y ∈ L t, e t y = x.val → G x t ∈ 𝓝 y) →
      ∃ (l : ℕ) (W : Fin l → Set X) (tag : Fin l → Tag) (pt center : Fin l → ↥Sky),
        Sky ⊆ ⋃ b, W b ∧
        ∀ b, IsOpen (W b) ∧ (pt b).val ∈ W b ∩ A (tag b) ∧
          IsCompact (h4ClosedStar W b) ∧ h4ClosedStar W b ⊆ U (center b) ∧
          (∀ t, (h4ClosedStar W b ∩ A t).Nonempty → (center b).val ∈ A t) ∧
          (∀ t, (center b).val ∈ A t → h4ClosedStar W b ⊆ V (center b) t) ∧
          (∀ t, ∀ y ∈ L t, e t y ∈ h4ClosedStar W b → y ∈ G (center b) t) ∧
          ∀ d, (closure (W b) ∩ closure (W d)).Nonempty →
            (center b).val ∈ A (tag d) ∧ closure (W d) ⊆ h4ClosedStar W b

end ProjectiveTwistorEinsteinGerms.Cards
end
