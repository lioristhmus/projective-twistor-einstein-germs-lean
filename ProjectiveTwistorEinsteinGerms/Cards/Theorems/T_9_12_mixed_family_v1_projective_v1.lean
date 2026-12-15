module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_selections_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_metric_representatives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_v2_payload_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_stored_affine_shift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Theorem 9.12 and J.6. Recover and regenerate the independent family
on one bounded input, keeping the two records and every selected output.
Each admissible request has a finite buffered cover of all retained
parameters and model skies, reading every old angle. The same windows
carry the two operator directions, affine clock comparisons and moving
module actions with their jets. Fibrewise the actual mixed legs through
the chosen alpha and beta are compared on the two refinements over the
same base germ. No analytic dependence of the choices is required. -/
def T_9_12_mixed_family_v1_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (src : TracedRootedClockSkySource P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    let pick := tracedRootedSourceSelection src
    D_9_12_v2_payload_at_v1_projective_v1 P pick Can β →
    IsGenerationPresentation P ∧
    ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites),
      HasH1FaithfulSeparatedGermAtV3Projective F →
      let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
      let Λ := fun p : H1PassiveParameterV1 k => L p.1 p.2
      ∃ (Ω : Set (H1PassiveParameterV1 k)) (r d s w : ℝ)
        (G N E₀ : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ ψ : H1PassiveParameterV1 k × Point → Point),
        IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ Ω ⊆ F.param ∧ 0 < r ∧
        Ω ×ˢ Metric.ball (0 : Point) r ⊆ F.skyParent ∧
        Thm912ParameterTaylorOnV1 Ω Λ ∧
        (∀ i j, Thm912PointTaylorOnV1 Ω r (fun q => G q i j)) ∧
        (∃ B : ℝ, 0 < B ∧ ∀ q ∈ Ω ×ˢ Metric.ball (0 : Point) r,
          (G q).det ≠ 0 ∧ ∀ i j, G q i j = G q j i ∧ ‖G q i j‖ ≤ B ∧ ‖(G q)⁻¹ i j‖ ≤ B) ∧
        Thm912ComplexNormalWindowV1 Ω Λ r d s w G N E₀ φ ψ ∧
        Thm912ComplexSkyChartsOnV1Projective F Ω r d s w G N E₀ φ ψ ∧
        (∀ p ∈ Ω,
          let Q := O p.1 p.2
          let g : MetricField := fun x => G (p, x)
          CalibratedAffineRecovers (opToCalibratedAffine Q) g ∧
          (∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine Q) g' →
            Thm912MatrixGermJetsV1 g g') ∧
          ∃ (hQ : IsIndependentOperatorObjectV2 (Λ p) Q) (hg : IsMarkedEinsteinGerm (Λ p) g),
            let M := Can (Λ p) g hg
            Thm912SameCanonicalFieldsV1 M g (fun x => N (p, x)) (fun x => E₀ (p, x))
              (fun x => φ (p, x)) (fun x => ψ (p, x)) ∧
            (∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
              let B := β (Λ p) Q root hQ
              Thm912MatrixGermJetsV1 g B.gE ∧ M = Can (Λ p) B.gE B.hgE) ∧
            (p ∈ K →
              (∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) root) ∧
              ∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) root →
                thm912RetainedAtV2 P pick Can β (Λ p) Q root hQ g hg)) ∧
        ∃ (e : GenerationParam (k + 1) ≃L[ℂ] H1PassiveParameterV1 k)
          (U : Set (H1PassiveParameterV1 k)) (δ ρ : ℝ),
          let a_gen := thm912CommonInputV1 e K U Λ G δ ρ
          let Up := fun p => germPlusRecord (Λ (e p)) (fun x => G (e p, x))
          let Um := fun p => germMinusRecord (Λ (e p)) (fun x => G (e p, x))
          IsOpen U ∧ K ⊆ U ∧ closure U ⊆ Ω ∧ IsCompact (closure U) ∧
          a_gen.retained = e ⁻¹' K ∧ e '' a_gen.retained = K ∧
          IsBoundedGenerationInput a_gen ∧
          IsResidueHoloPlusFamily (k + 1) a_gen.base Up ∧
          IsResidueHoloMinusFamily (k + 1) a_gen.base Um ∧
          IsCechBoundedFamily (k + 1) a_gen.base δ ρ (fun p => (a_gen.input p).1.2.2) ∧
          IsCechBoundedFamily (k + 1) a_gen.base δ ρ (fun p => (a_gen.input p).2.2.2) ∧
          (∀ p ∈ a_gen.base, generationPlus (a_gen.input p) = Up p ∧ generationMinus (a_gen.input p) = Um p ∧
            ∀ z ∈ cechOverlapDomain δ ρ,
              HasSum (fun n => cechNormalTerm 2 (residuePlusArray (Up p)) n z) ((a_gen.input p).1.2.2 z) ∧
              HasSum (fun n => cechNormalTerm (-6) (residueMinusArray (Um p)) n z) ((a_gen.input p).2.2.2 z)) ∧
          ∃ ha : IsGenerationInput a_gen,
            HasSameRootedOriginalUnit P pick a_gen ha ∧
            (∃ u : SameSourceAnalyticRequest P a_gen, Nonempty (SameSourceOverlapRequest u.Tc)) ∧
            ∀ (u : SameSourceAnalyticRequest P a_gen) (v : SameSourceOverlapRequest u.Tc),
              let V := pick.domain a_gen ha u v
              IsOpen V ∧ e ⁻¹' K ⊆ V ∧ V ⊆ a_gen.base ∧
              let W := u.W
              let B := pick.analytic a_gen ha u
              IsCartanGenerationWitness P a_gen W ∧ B.Tc = u.Tc ∧
              (∃ ℓ ℓMax K' Cc, IsUniformAnalyticNormalization P a_gen W B ℓ ℓMax K' Cc) ∧
              (let Param := H1PassiveParameterV1 k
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
               let domain := V
               (∀ q ∈ domain, ready₀ (e q)) ∧
               ∃ (Ω' : Set Param) (R T : ℝ) (A : Param × Point → Matrix Index Index ℂ)
                 (γ : Param × (Point × Point × ℂ) → Point)
                 (n : ℕ) (center : Fin n → Param) (δ r_e : Fin n → ℝ)
                 (H : Fin n → Param → Bool × Bool → P9Pt → ι × P9Pt)
                 (τH : Fin n → Param → Bool × Bool → P9Pt → ι → ℂ) (b : ℝ),
               let u := fun z : P9Pt => (![z 2,z 4] : H3ModQ)
               let model := fun v : H3ModQ => (![0,0,v 0,0,v 1] : P9Pt)
               let patch := fun (i : Fin n) (I : K5Chart) (s₀ : Param) (z₀ : P9Pt) (width : ℝ) =>
                 let H := H i
                 let τH := τH i
                 let center := center i
                 let δ := δ i
                 let σ := P.physicalChart I
                 let hit := fun x : Param × H3ModQ => H x.1 σ (generationFlatToPhysical (model x.2))
                 ∃ (a₁ : α) (q₀ : H3ModQ),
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
                   ∃ (η ε : ℝ) (t : GenerationParam (k + 1) × P9Pt → ℂ),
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
               IsOpen Ω' ∧ K ⊆ Ω' ∧ Ω' ⊆ Ω ∧ 0 < R ∧
               (∀ x ∈ Ω' ×ˢ ball (0 : Point) R, A x = E₀ x) ∧
               0 < b ∧ K ⊆ ⋃ i, ball (center i) (δ i) ∧
               (∀ i, center i ∈ K ∧ b ≤ r_e i ∧
                 Thm912ComplexSkyChartV1 O Ω' R T G A φ γ (center i) (δ i) (r_e i) (H i) (τH i)) ∧
               (∀ i, ∀ s ∈ ball (center i) (δ i), ∀ d₁ d₂ w,
                 ∃ I z, CompactModelSky z ∧
                   AtlasSame (Q s).OY (Q s).phiY (H i s (P.physicalChart I) (generationFlatToPhysical z))
                     ((Q s).Q 0 d₁ d₂ w)) ∧
               (∀ i, ∀ s₀ ∈ K, s₀ ∈ ball (center i) (δ i) →
                 ∀ I z₀, CompactModelSky z₀ → ∃ width > 0, patch i I s₀ z₀ width) ∧
               ∃ gap margin : ℝ,
                 let Ki := fun i => K ∩ closedBall (center i) (δ i - gap)
                 0 < gap ∧ 0 < margin ∧ K ⊆ ⋃ i, Ki i ∧
                 (∀ i, Ki i ⊆ ball (center i) (δ i)) ∧
                 ∀ i I, ∃ (centers : Finset (Param × P9Pt)) (radius : Param × P9Pt → ℝ),
                   (∀ x ∈ centers, x.1 ∈ Ki i ∧ CompactModelSky x.2 ∧ 0 < radius x ∧
                     ∃ width, radius x + margin ≤ width ∧ patch i I x.1 x.2 width) ∧
                   ∀ s ∈ Ki i, ∀ z, CompactModelSky z →
                     ∃ x ∈ centers, s ∈ ball x.1 (radius x) ∧ z ∈ ball x.2 (radius x)) ∧
              let b := min W.radius d
              0 < b ∧ (∀ p ∈ a_gen.base,
                let g : MetricField := fun x => G (e p, x)
                let h : MetricField := fun x => N (e p, x)
                let frame : MetricField := fun x => E₀ (e p, x)
                let f := fun x => φ (e p, x)
                let invChart := fun x => ψ (e p, x)
                EqOn (W.metric p 1) h (Metric.ball 0 b) ∧
                EqOn (W.frame p 1) frame (Metric.ball 0 b) ∧
                Thm912MatrixGermJetsV1 (W.metric p 1) h ∧
                Thm912MatrixGermJetsV1 (W.frame p 1) frame ∧
                IsFixedMarkIsometryVia f (W.metric p 1) g ∧
                IsFixedMarkIsometryVia invChart g (W.metric p 1) ∧
                (∀ η, IsFixedMarkIsometryVia η (W.metric p 1) g → Thm912MarkedGermJetsV1 η f) ∧
                (∀ ξ, IsFixedMarkIsometryVia ξ g (W.metric p 1) → Thm912MarkedGermJetsV1 ξ invChart) ∧
                ∀ x ∈ Metric.ball (0 : Point) b, ∀ i j n,
                  h5JetEq n (p, x) (fun z => W.metric z.1 1 z.2 i j)
                    (fun z => N (e z.1, z.2) i j) ∧
                  h5JetEq n (p, x) (fun z => W.frame z.1 1 z.2 i j)
                    (fun z => E₀ (e z.1, z.2) i j)) ∧
              ∀ p, ∀ hp : p ∈ V,
                let out := pick.operator a_gen ha u v p hp
                let q := e p
                let Λ₀ := Λ q
                let Q := O q.1 q.2
                let D₀ := opToCalibratedAffine Q
                let G₀ : MetricField := fun x => G (q, x)
                let φ₀ := fun x => φ (q, x)
                let CO := opToCalibratedAffine out.tuple
                let S := B.ray p 1
                let Y := B.Y p 1
                p ∈ B.nearby ∧ q ∈ Ω ∧ a_gen.label p = Λ₀ ∧
                IsCalibratedAffineObject Λ₀ D₀ ∧ h4IsDarbouxCalibratedAffine D₀ ∧
                CalibratedAffineRecovers D₀ G₀ ∧ IsCalibratedAffineObject Λ₀ CO ∧
                ∃ (hQ : IsIndependentOperatorObjectV2 Λ₀ Q) (hG : IsMarkedEinsteinGerm Λ₀ G₀)
                  (hInd : IsIndependentOperatorObjectV2 Λ₀ out.tuple)
                  (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0),
                  (∃ hk : root.keep = sameSourceKeep out.tuple, hk ▸ root.atlas = out.root) ∧
                  thm912AlphaAtV2 Can β Λ₀ out hInd root G₀ hG ∧
                  (∀ root' : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0,
                    (∃ hk : root'.keep = sameSourceKeep out.tuple, hk ▸ root'.atlas = out.root) →
                    root' = root) ∧
                  (q ∈ K → ∃ R : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                    h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (q, 0) R) ∧
                  (∃ (C : CalibratedAffineTuple K5Chart) (g : MetricField)
                    (n : ℕ) (C' : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart)
                    (ref' : Fin out.n → Fin n)
                    (to₁ : CalibratedAffineHom K5Chart (Fin n)) (from₁ : CalibratedAffineHom (Fin n) K5Chart)
                    (to₂ : CalibratedAffineHom (Fin n) (Fin out.n))
                    (from₂ : CalibratedAffineHom (Fin out.n) (Fin n)),
                    let there := h4CompAffHom C' to₁ to₂
                    let back := h4CompAffHom C' from₂ from₁
                    IsCalibratedAffineObject Λ₀ C ∧ IsCalibratedAffineObject Λ₀ C' ∧
                    IsMarkedEinsteinGerm Λ₀ g ∧
                    CalibratedAffineRecovers C g ∧ RayRecoversT S g ∧ CalibratedAffineRecovers CO g ∧
                    HasH5StoredSkyRestriction C S ∧
                    (∀ i, C.U i ⊆ B.D.chart i) ∧ (∀ i j, C.O i j ⊆ S.2.1 i j) ∧
                    (∀ i j, ∀ z ∈ C.O i j, C.phi i j z = storedPoint Y i j z ∧
                      C.c i j z = Y (.multiplier i j false) z) ∧
                    C.e0 = 1 ∧ C.beta0 = 1 ∧
                    h4IsCalibratedAffineFiniteRefinement C C' ref ∧
                    h4IsCalibratedAffineFiniteRefinement C' CO ref' ∧
                    IsCalibratedAffineComparison C C' to₁ ∧ IsCalibratedAffineComparison C' C from₁ ∧
                    IsCalibratedAffineComparison C' CO to₂ ∧ IsCalibratedAffineComparison CO C' from₂ ∧
                    there.base = id ∧ back.base = id ∧
                    IsCalibratedAffineComparison C CO there ∧ IsCalibratedAffineComparison CO C back ∧
                    CalibratedAffineComparisonGermEq C C (h4CompAffHom CO there back) (idCalibratedAffineHom C) ∧
                    CalibratedAffineComparisonGermEq CO CO (h4CompAffHom C back there) (idCalibratedAffineHom CO) ∧
                    h4IsDarbouxCalibratedAffine C ∧
                    (∀ i j, ∀ z ∈ C.O i j, C.a i j z = h1StoredAffineShiftV1 Y i j z) ∧
                    let η := φ₀ ∘ storedEval Y true
                    IsFixedMarkIsometryVia η g G₀ ∧
                    (∃ h : CalibratedAffineHom (Fin out.n) ι, IsCalibratedAffineComparison CO D₀ h ∧
                      Thm912MarkedGermJetsV1 h.base η) ∧
                    (∃ f : CalibratedAffineHom K5Chart ι, IsCalibratedAffineComparison C D₀ f ∧
                      Thm912MarkedGermJetsV1 f.base η ∧
                      ∀ h : CalibratedAffineHom (Fin out.n) ι, IsCalibratedAffineComparison CO D₀ h →
                        let H := h4CompAffHom CO there h
                        IsCalibratedAffineComparison C D₀ H ∧ H.base = h.base ∧
                        Thm912MarkedGermJetsV1 h.base η ∧ CalibratedAffineComparisonGermEq C D₀ H f) ∧
                    (∀ r : CalibratedAffineHom ι (Fin out.n), IsCalibratedAffineComparison D₀ CO r →
                      let R := h4CompAffHom CO r back
                      IsCalibratedAffineComparison D₀ C R ∧ R.base = r.base ∧
                      Thm912MarkedGermJetsV1 (r.base ∘ η) id ∧ Thm912MarkedGermJetsV1 (η ∘ r.base) id)) ∧
                  ∀ R : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                    let O := out.tuple
                    let B := β Λ₀ Q R hQ
                    let A := β Λ₀ O root hInd
                    let M := Can Λ₀ B.gE B.hgE
                    let N := Can Λ₀ G₀ hG
                    let D := Can Λ₀ A.gE A.hgE
                    ∃ hM : M = N,
                    let b := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ₀ => CalibratedAffineHom ι (Fin X.n_can)) B.data.h_beta hM
                    let bi := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ₀ => CalibratedAffineHom (Fin X.n_can) ι) B.data.h_betaInv hM
                    let Lb := Eq.ndrec (motive := fun X : J6eCanonicalModelData Λ₀ => J6eFixedMarkLegData Λ₀ Q X.Q_can) B.data.betaLeg hM
                    let C := opToCalibratedAffine O
                    let CQ := opToCalibratedAffine Q
                    let CN := opToCalibratedAffine N.Q_can
                    let CD := opToCalibratedAffine D.Q_can
                    let eligible := fun (η : MPt → MPt)
                        (e : CalibratedAffineHom (Fin D.n_can) (Fin N.n_can))
                        (ei : CalibratedAffineHom (Fin N.n_can) (Fin D.n_can))
                        (a : CalibratedAffineHom (Fin out.n) (Fin N.n_can))
                        (ai : CalibratedAffineHom (Fin N.n_can) (Fin out.n))
                        (E : J6eFixedMarkLegData Λ₀ D.Q_can N.Q_can)
                        (L : J6eFixedMarkLegData Λ₀ O N.Q_can)
                        (r : (0 : MPt) ∈ D.W_can) (s : (0 : MPt) ∈ N.W_can) =>
                      IsFixedMarkIsometryVia η A.gE G₀ ∧
                      IsCalibratedAffineComparison CD CN e ∧ IsCalibratedAffineComparison CN CD ei ∧
                      e.base =ᶠ[𝓝 (0 : MPt)] η ∧
                      a = h4CompAffHom CD A.data.h_beta e ∧
                      IsCalibratedAffineComparison C CN a ∧ IsCalibratedAffineComparison CN C ai ∧
                      a.base =ᶠ[𝓝 (0 : MPt)] η ∧
                      IsValidJ6eFixedMarkLegData Λ₀ D.Q_can N.Q_can e ei (D.oldQ_can 0 r) (N.oldQ_can 0 s) E ∧
                      IsValidJ6eFixedMarkLegData Λ₀ O N.Q_can a ai root (N.oldQ_can 0 s) L ∧
                      J6eFixedMarkLegComp Λ₀ O D.Q_can N.Q_can root (N.oldQ_can 0 s) A.data.betaLeg E L
                    let mixed := fun (η : MPt → MPt)
                        (e : CalibratedAffineHom (Fin D.n_can) (Fin N.n_can))
                        (ei : CalibratedAffineHom (Fin N.n_can) (Fin D.n_can))
                        (a : CalibratedAffineHom (Fin out.n) (Fin N.n_can))
                        (ai : CalibratedAffineHom (Fin N.n_can) (Fin out.n))
                        (E : J6eFixedMarkLegData Λ₀ D.Q_can N.Q_can)
                        (L : J6eFixedMarkLegData Λ₀ O N.Q_can)
                        (r : (0 : MPt) ∈ D.W_can) (s : (0 : MPt) ∈ N.W_can) =>
                      let h := h4CompAffHom CN a bi
                      let g := h4CompAffHom CN b ai
                      let X := N.oldQ_can 0 s
                      let Y := D.oldQ_can 0 r
                      IsValidJ6eFixedMarkLegData Λ₀ Q N.Q_can b bi R X Lb ∧
                      Thm912RealizedLegAtV1 Λ₀ Q N.Q_can b bi R X Lb ∧
                      Thm912RealizedLegAtV1 Λ₀ O D.Q_can A.data.h_beta A.data.h_betaInv root Y A.data.betaLeg ∧
                      Thm912RealizedLegAtV1 Λ₀ D.Q_can N.Q_can e ei Y X E ∧
                      Thm912RealizedLegAtV1 Λ₀ O N.Q_can a ai root X L ∧
                      IsCalibratedAffineComparison C CQ h ∧ IsCalibratedAffineComparison CQ C g ∧
                      h.base = a.base ∧ g.base = ai.base ∧
                      h.base =ᶠ[𝓝 (0 : MPt)] η ∧ g.base =ᶠ[𝓝 (0 : MPt)] ei.base ∧
                      (g.base ∘ η) =ᶠ[𝓝 (0 : MPt)] id ∧ (η ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                      (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                      ∃ U : J6eFixedMarkLegData Λ₀ O Q,
                        IsValidJ6eFixedMarkLegData Λ₀ O Q h g root R U ∧
                        IsValidJ6eFixedMarkLegData Λ₀ Q O g h R root U.symm ∧
                        Thm912RealizedLegAtV1 Λ₀ O Q h g root R U ∧
                        J6eFixedMarkLegComp Λ₀ O N.Q_can Q root R L Lb.symm U ∧
                        J6eFixedMarkLegComp Λ₀ Q N.Q_can O R root Lb L.symm U.symm ∧
                        J6eFixedMarkLegComp Λ₀ O Q N.Q_can root X U Lb L ∧
                        J6eFixedMarkLegComp Λ₀ Q O N.Q_can R X U.symm L Lb ∧
                        J6eFixedMarkLegSquare Λ₀ O Q D.Q_can N.Q_can root X U E A.data.betaLeg Lb ∧
                        J6eFixedMarkLegSquare Λ₀ Q O N.Q_can D.Q_can R Y U.symm E.symm Lb A.data.betaLeg
                    (∀ η e ei a ai E L r s, eligible η e ei a ai E L r s → mixed η e ei a ai E L r s) ∧
                    ∃ η e ei a ai E L r s, eligible η e ei a ai E L r s ∧ mixed η e ei a ai E L r s

end ProjectiveTwistorEinsteinGerms.Cards
end
