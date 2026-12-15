module
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_cover_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_prepared_h2_generators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_back_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_initial_at_every_parameter_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_generated_identity_target_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_retained_identity_tests_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_prescribed_origin_single_simple_v6


@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 4500000
set_option maxRecDepth 5600

private def given19 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    D_9_12_v2_payload_at_v1_projective_v1 P pick Can β →
    HasGeneratedProjectiveReturnV4 src →
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (S : D → RawCentralContactSeed ι)
    (A : ∀ b, H3InitialSimpleV4 (S b)), S 0 = s.central → (A 0).Valid →
    ∀ Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
        (
          Q 0 = s.sky ∧
          (∀ᶠ ρ in 𝓝 (0 : D), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
            (s.c ρ) (fun x => Q (ρ,x))) ∧
          (∀ᶠ t in 𝓝 (0 : D × MPt), t.1 ∈ s.V ∧
            IsSkyAt (s.O t.1) (s.phi t.1) (s.alpha t.1) (s.c t.1) (fun x => Q (t.1,x)) t.2 ∧
            (let N := fun (v : MPt) a b (z : ℂ × ℂ) i =>
                (skyTangentRange (s.phi t.1) (Q t) a b z i).mkQ
                  (fderiv ℂ (fun y => atlasCoord (s.phi t.1) (Q (t.1,y) a b z) i) t.2 v);
              (∀ v, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) (N v)) ∧
              (∀ n, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) n →
                ∃! v, ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i → n a b z i = N v a b z i) ∧
              ∃ μ, IsSkyLineSection (s.O t.1) (s.phi t.1) (s.c t.1) (Q t) (-1) (-1) μ ∧ SkyNowhereZero (s.O t.1) (Q t) μ ∧
              ∃ L : RawCentralBilinear ≃ₗ[ℂ] MPt,
                (∀ v : RawCentralBilinear, (∀ w, rawCentralPolar v w = 0) → v = 0) ∧
                (∀ v : RawCentralBilinear, v 0 * v 3 = v 1 * v 2 ↔
                  ∃ a b z, ∃ k : ℂ, v = k • rawBilinearKernelGen a b z) ∧
                ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
                  (∀ v, skyKod (s.phi t.1) (s.alpha t.1) (fun x => Q (t.1,x)) t.2 (L v) a b z i = μ a b z i * rawBilinearValue a b v z) ∧
                  (∃ R : ((Fin 5 → ℂ) ⧸ skyTangentRange (s.phi t.1) (Q t) a b z i) ≃ₗ[ℂ] (Fin 3 → ℂ),
                    ∀ v, R (N (L v) a b z i) = rawBilinearJet a b z v) ∧
                  Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
                  ∀ v, N (L v) a b z i = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
            ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
              s.HolAt Q a b t z i ∧
              let f := fun p : (D × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
              let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
              let derivFamily := fderiv ℂ (fun p : (D × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
              Function.Surjective d ∧ Function.Surjective derivFamily ∧
              Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
              Module.finrank ℂ (LinearMap.ker derivFamily.toLinearMap) = 1) ∧
          let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
          (∀ᶠ t in 𝓝 (0 : (D × MPt) × MPt),
            (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
              (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)) →
    ∀ (Ω : Set D) (L : D → ℂ)
      (τ : D → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
      (c : D → ι → ι → MPt → ℂ) (lift : D → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
    IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
    (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
      (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
    (∀ b ∈ Ω, (A b).Valid ∧
      (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
      (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
    (∀ i j, AnalyticOnNhd ℂ (fun p : D × (Fin 5 → ℂ) => (A p.1).u1Shift i j p.2)
      {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
    let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
    let O₀ := fun b => { J b with tau := lift b }
    (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O₀ b))) →
    let O := fun b => O₀ (Ω.indicator id b)
    ∀ (Pₛ : Set (D × MPt)) (R : ∀ b, H3GeometricRootV4 (O b)),
      IsOpen Pₛ → 0 ∈ Pₛ → (∀ μ ∈ Pₛ, μ.1 ∈ Ω ∧ μ.2 ∈ (R μ.1).base) →
      (∀ i, ∀ b ∈ Ω, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
      (∀ μ ∈ Pₛ, ∀ i, ∀ q : H3ModQ, ((q 0,q 1), (1 : ℂ)) ∈ (O μ.1).modDom μ.2 i →
        AnalyticAt ℂ (fun t : (D × MPt) × H3ModQ =>
          (R t.1.1).squareCoord t.1.2 i (t.2 0,t.2 1)) (μ,q)) →
      let inChart := fun (μ : D × MPt) (σ : P1P1Chart) w i =>
        AtlasInChart (O μ.1).OY ((O μ.1).Q μ.2 σ.1 σ.2 w) i
      let f := fun i j (μ : D × MPt) (σ : P1P1Chart) w =>
        (O μ.1).rootTrans i j μ.2 σ.1 σ.2 w
      (∀ μ ∈ Pₛ, ∀ i j σ w, inChart μ σ w i → inChart μ σ w j →
        AnalyticAt ℂ (fun p : (D × MPt) × (ℂ × ℂ) => f i j p.1 σ p.2) (μ,w) ∧
        f i j μ σ w ≠ 0) →
      (∀ μ ∈ Pₛ, ∀ i σ w, inChart μ σ w i → f i i μ σ w = 1) →
      (∀ μ ∈ Pₛ, ∀ i j k σ w, inChart μ σ w i → inChart μ σ w j → inChart μ σ w k →
        f i j μ σ w * f j k μ σ w = f i k μ σ w) →
      (∀ μ ∈ Pₛ, ∀ i j σ σ' (w : ℂ × ℂ),
        (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
        inChart μ σ w i → inChart μ σ w j →
        f i j μ σ w = f i j μ σ' (p1p1Coord σ σ' w)) →
    ∀ (back : D → ι → ι → F1ZSym → F1ZSym), H3PassiveInvertibleEdgesV5 Ω O back →
      (∀ b ∈ Ω, h4ReindexPointV1 (J b) (fun _ => 0) = (A b).central ∧
        OpIsLocallyStandardModuleAtV2 (O₀ b) 0 ∧ H3OriginAlgebraV4 (L b) (O₀ b)) ∧
      ∃ (G W : Set (D × MPt)) (V₀ : Set D),
        IsOpen G ∧ 0 ∈ G ∧ G ⊆ Pₛ ∧
        (∀ μ ∈ G, IsSkyChartCompatible (O μ.1).OY (O μ.1).phiY ((O μ.1).Q μ.2) ∧
          O μ.1 = O₀ μ.1 ∧ (O μ.1).Q μ.2 = Q μ ∧
          (O μ.1).coneLocSys μ.2 = (A μ.1).coneLocSys ∧
          (O μ.1).coneFrame μ.2 = (A μ.1).coneFrame ∧
          (O μ.1).coneFrame μ.2 ≠ 0) ∧
        (AnalyticOnNhd ℂ (fun b => (A b).coneFrame) Ω →
          AnalyticOnNhd ℂ (fun p => (O p.1).coneFrame p.2) G) ∧
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ Pₛ ∧ IsOpen V₀ ∧ 0 ∈ V₀ ∧

        ∃ (K : Set D) (V : Set (D × MPt)) (Qh : H1SkyHomogeneousPtV1 D → ι × (Fin 5 → ℂ)),
        IsOpen K ∧ 0 ∈ K ∧ K ⊆ Ω ∧
        H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O₀ b)) Qh ∧
        ∀ B : Set D, B.Nonempty → IsCompact B → B ⊆ K →
          ∃ (σᵢ Eᵢ : Type) (_ : Fintype σᵢ) (_ : Fintype Eᵢ)
            (Hᵢ : H3OriginAtlasV6 D ι σᵢ Eᵢ) (rᵢ ηᵢ tᵢ : ℝ),
            (∀ e, Hᵢ.liveEdge O e) ∧ Hᵢ.liveTriangles O ∧ Hᵢ.valid O R G B rᵢ ηᵢ tᵢ ∧
            H4OriginCoverV6 s Ω O Hᵢ ∧
            ∃ (k : ℕ) (e : GenerationParam k ≃L[ℂ] D) (W : Set D) (r : ℝ) (g₀ : D → MetricField)
              (a : GenerationInput k),
              IsOpen W ∧ B ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ Ω ∧
              0 < r ∧ W ×ˢ ball (0 : MPt) r ⊆ V ∧
              (∀ i j, AnalyticOnNhd ℂ (fun p : D × MPt => g₀ p.1 p.2 i j) (W ×ˢ ball 0 r)) ∧
              (∀ b ∈ W, CalibratedAffineRecovers (opToCalibratedAffine (O₀ b)) (g₀ b) ∧
                IsMarkedEinsteinGerm (L b) (g₀ b)) ∧
              IsBoundedGenerationInput a ∧ a.retained = e ⁻¹' closure W ∧
              (∀ b, a.label (e.symm b) = L b) ∧
              (∀ b ∈ W, generationPlus (a.input (e.symm b)) = germPlusRecord (L b) (g₀ b) ∧
                generationMinus (a.input (e.symm b)) = germMinusRecord (L b) (g₀ b)) ∧
              ∃ (ha : IsGenerationInput a) (u : SameSourceAnalyticRequest P a)
                (v : SameSourceOverlapRequest u.Tc) (d : ℝ) (N : ℕ)
                (Y : GenerationParam k → ℂ → IndependentOperatorTuple (Fin N)),
                0 < d ∧
                (∀ r₀ : ℝ, 1 < r₀ → ∃ Δ : ConditionedDiagramData k Empty Empty Empty Empty,
                  IsConditionedFiniteDiagram a r₀ Δ) ∧
                ∀ {I J B' M : Type} [Fintype I] [Fintype J] [Fintype B'] [Fintype M]
                  (r₀ : ℝ) (Δ : ConditionedDiagramData k I J B' M),
                IsConditionedFiniteDiagram a r₀ Δ →
                ∃ (W' : Set (GenerationParam k)) (Tin : ℝ) (m : ℕ) (γ : Type) (fin : Fintype γ),
                letI := fin
                let a₀ := {a with base := W'}
                let sites := (a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ ({0} : Set MPt)
                1 < Tin ∧ Tin ≤ r₀ ∧ W' ⊆ a.base ∧ a.retained ⊆ W' ∧ IsGenerationInput a₀ ∧
                IsConditionedFiniteDiagram a₀ Tin Δ ∧
                (∀ i j l v, IsOpen {z : (GenerationParam k × ℂ) × F1PhasePt |
                  z.1 ∈ W' ×ˢ ball (0 : ℂ) Tin ∧ z.2 ∈ (Y z.1.1 z.1.2).O4Op i j l v}) ∧
                ∃ H : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m)
                    a₀ Tin 1 Δ (fun p t => t * a.label p) Y sites,
                  (let Kβ := a₀.retained ×ˢ Metric.closedBall (0 : ℂ) 1
                      let Zβ := Kβ ×ˢ ({0} : Set MPt)
                      ∃ (H₀ : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m) a₀ Tin 1 Δ (fun p (t : ℂ) => t * a.label p) Y Zβ)
                        (nβ : γ → ℕ) (wβ : ∀ c, Fin (nβ c) → Thm912QuantizedWindowV1 k (Fin N)),
                        H₀.base.pointCore = Zβ ∧
                        H₀.base.pointCore = H.base.pointCore ∩ {s | s.2 = 0} ∧
                        (∀ i, H₀.base.labelledCore i = H.base.labelledCore i ∩ {u | u.1.2 = 0}) ∧
                        (∀ c, H₀.base.rootCore c = H.base.rootCore c ∩ {u | u.1.2 = 0}) ∧
                        H₀.param = H.param ∧ H₀.skyParent = H.skyParent ∧
                        H₀.torsorParent = H.torsorParent ∧ H₀.base.pointParent = H.base.pointParent ∧
                        H₀.base.opParent = H.base.opParent ∧ H₀.base.localGenerator = H.base.localGenerator ∧
                        H₀.base.rootAtlas.index = H.base.rootAtlas.index ∧
                        H₀.base.rootAtlas.X = H.base.rootAtlas.X ∧ H₀.base.rootAtlas.V = H.base.rootAtlas.V ∧
                        H₀.base.rootAtlas.standard = H.base.rootAtlas.standard ∧
                        H₀.base.rootAtlas.flat = H.base.rootAtlas.flat ∧
                        (∀ c, HEq (H₀.base.rootAtlas.line c) (H.base.rootAtlas.line c)) ∧
                        Thm912QuantizedBetaCoverV1Projective Can β H₀ nβ wβ ∧
                        (∀ s ∈ H₀.base.pointCore, ∃ e : MPt ≃L[ℂ] MPt,
                          let P := thm912MarkInV1 s.2 e
                          P 0 = s.2 ∧ IsIndependentOperatorObjectV2 ((fun p (t : ℂ) => t * a.label p) s.1.1 s.1.2)
                            (h4ReindexPointV1 (Y s.1.1 s.1.2) P)) ∧
                        ∀ p ∈ Kβ,
                          let s : H1PassivePointV1 k := (p,0)
                          let Q := Y p.1 p.2
                          let Λ := (fun p (t : ℂ) => t * a.label p) p.1 p.2
                          ∃ hQ : IsIndependentOperatorObjectV2 Λ Q,
                            (∃ old : H4OriginalRootAtEndpointV1 (α := γ) Q 0,
                              h4EndpointKeepsRootAtlasV1 H.base.rootAtlas s old) ∧
                            ∀ old : H4OriginalRootAtEndpointV1 (α := γ) Q 0,
                              (h4EndpointKeepsRootAtlasV1 H.base.rootAtlas s old ↔
                                h4EndpointKeepsRootAtlasV1 H₀.base.rootAtlas s old) ∧
                              Thm912ReindexedRootV1 (O := Q) id old old ∧
                              Thm912PhysicalSkyV1Projective Can β H₀ nβ wβ s Λ id id old hQ) ∧
                  IsH1SeparatedAtRetainedIncidenceV1Projective H ∧
                  H4WholeIncidenceMovingAtV1Projective H ∧
                  Thm912LorentzWithSharedRootsAtV2Projective P pick Can β H ∧
                  Thm912EveryRetainedFibreAtV2Projective P pick Can β H ∧
                  H.base.pointCore = sites ∧ H.param = W' ×ˢ ball (0 : ℂ) Tin ∧
                  H.skyParent = (W' ×ˢ ball (0 : ℂ) Tin) ×ˢ ball (0 : MPt) d ∧
                  let Z := fun b => Y (e.symm b) 1
                  (∀ b ∈ W, ∀ x ∈ ball (0 : MPt) d,
                    OpIsLocallyStandardModuleAtV2 (Z b) x ∧ (h4HasOrder0SymbolLawAt (Z b) x ∧
              ((∀ i j q, (Z b).rootTrans i j x ((Z b).modPatch i).1 ((Z b).modPatch i).2 q =
                h4P1RootTrans ((Z b).modPatch i) ((Z b).modPatch j)
                  (p1p1Coord ((Z b).modPatch i) ((Z b).modPatch i) q)) ∧
              (Z b).coneFrame x = 1 ∧
              (∀ i (q : ℂ × ℂ) (V : Set H3ModQ), IsOpen V → IsPreconnected V →
                (![q.1,q.2] : H3ModQ) ∈ V → IsCompact (closure V) →
                (∀ z ∈ closure V, ((z 0,z 1),(1 : ℂ)) ∈ (Z b).modDom x i) →
                  ∃ r θ φ st, H1ChosenStraighteningV1 (Z b) x i q V r θ φ st id id))) ∧
              (∀ i j, (Z b).OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Z b).OY i j}) ∧
              (∀ i j l, (Z b).O3Op i j l = {q ∈ f1ConicSector |
                f1PhaseToContact q ∈ (Z b).OY i j ∧
                (Z b).phiY i j (f1PhaseToContact q) ∈ (Z b).OY j l ∧ f1PhaseToContact q ∈ (Z b).OY i l})) ∧
                  ∃ (ρ : ℝ) (g₁ : D → MetricField), 0 < ρ ∧
                    (∀ i j, AnalyticOnNhd ℂ (fun p : D × MPt => g₁ p.1 p.2 i j) (W ×ˢ ball 0 ρ)) ∧
                    (∀ b ∈ W, IsIndependentOperatorObjectV2 (L b) (Z b) ∧
                      CalibratedAffineRecovers (opToCalibratedAffine (Z b)) (g₁ b) ∧
                      IsMarkedEinsteinGerm (L b) (g₁ b) ∧
                      germPlusRecord (L b) (g₁ b) = germPlusRecord (L b) (g₀ b) ∧
                      germMinusRecord (L b) (g₁ b) = germMinusRecord (L b) (g₀ b) ∧
                      ∃ hp : e.symm b ∈ pick.domain a ha u v,
                        HasGeneratedFibreReturnV4 (L b) (pick.operator a ha u v (e.symm b) hp) (Z b) (g₁ b)) ∧
                    ∃ (s : Finset B) (U : B → Set D) (ε η lo hi δ : ℝ),

                      0 < δ ∧ δ < η ∧ δ ≤ rᵢ ∧
                      0 < ε ∧ 0 < η ∧ η ≤ ε ∧ 0 < lo ∧ lo ≤ hi ∧
                      (B ⊆ ⋃ t ∈ s, U t) ∧ ∀ t ∈ s, IsOpen (U t) ∧ t.val ∈ U t ∧
                        IsCompact (closure (U t)) ∧ closure (U t) ⊆ W ∧
                        ∃ F G : D × MPt → MPt,

                          (∀ b ∈ B ∩ closure (U t), ∀ x ∈ closedBall (0 : MPt) δ,
                            O b = O₀ b ∧ (b,x) ∈ B ×ˢ closedBall (0 : MPt) rᵢ ∧
                            let y : H1PassivePointV1 k := ((e.symm b, 1),F (b,x))
                            y ∈ H.base.pointParent ∧
                            G (b,F (b,x)) = x ∧ F (b,G (b,x)) = x ∧
                            ∀ l m w, ∃ (u : Fin Hᵢ.M) (z : H3ModQ) (c : γ) (w' : H3ModQ),
                              let A := H.base.rootAtlas
                              let j := A.index c
                              let i := Hᵢ.slot u
                              let φ := (Z b).modPatch j
                              P1P1Same l m w (Hᵢ.angle u).1 (Hᵢ.angle u).2 (z 0,z 1) ∧
                              closedBall ((b,x),z) ηᵢ ⊆ Hᵢ.core u ∧ ((b,x),z) ∈ Hᵢ.U i ∧
                              Hᵢ.g i (b,x) z ≠ 0 ∧
                              Hᵢ.g i (b,x) z ^ 2 = (R b).squareCoord x (Hᵢ.lab i) (z 0,z 1) ∧
                              P1P1Same l m w φ.1 φ.2 (w' 0,w' 1) ∧ y ∈ A.X c ∧ w' ∈ A.V c ∧
                              opModPrincipal 0 (A.standard c y (H.base.localGenerator c y)) (w' 0,w' 1) 1 ≠ 0) ∧
                          (∀ y ∈ closure (U t) ×ˢ closedBall (0 : MPt) ε,
                            AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
                            G (y.1,F y) = y.2 ∧ F (y.1,G y) = y.2 ∧
                            ∀ n, h5JetEq n y Prod.snd (fun z => G (z.1,F z)) ∧
                              h5JetEq n y Prod.snd (fun z => F (z.1,G z))) ∧
                          (∀ (V : Set D) (s : ℝ) (F' G' : D × MPt → MPt),
                            IsOpen V → V ⊆ W → 0 < s →
                            (∀ b ∈ V, IsFixedMarkIsometryVia (fun x => F' (b,x)) (g₀ b) (g₁ b)) →
                            (∀ y ∈ V ×ˢ ball (0 : MPt) s, AnalyticAt ℂ F' y ∧ AnalyticAt ℂ G' y ∧
                              G' (y.1, F' y) = y.2 ∧ F' (y.1, G' y) = y.2) →
                            ∀ y ∈ (U t ∩ V) ×ˢ ball (0 : MPt) (min ε s),
                              F y = F' y ∧ G y = G' y ∧
                              F =ᶠ[𝓝 y] F' ∧ G =ᶠ[𝓝 y] G' ∧
                              (∀ n, h5JetEq n y F F' ∧ h5JetEq n y G G') ∧
                              ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
                                (read : D × MPt → X),
                                AnalyticAt ℂ (fun q : D × MPt => read (q.1,F q)) y →
                                ∀ n, h5JetEq n y (fun q => read (q.1,F q)) (fun q => read (q.1,F' q))) ∧
                          (∀ b ∈ closure (U t), ∀ x ∈ ball (0 : MPt) η,
                            let A := H.base.rootAtlas
                            let s : H1PassivePointV1 k := ((e.symm b,1),0)
                            let t : H1PassivePointV1 k := ((e.symm b,1),F (b,x))
                            let Zb := Z b
                            t ∈ H.base.pointParent ∧ OpIsLocallyStandardModuleAtV2 Zb t.2 ∧
                            ∀ l m (q : ℂ × ℂ), ∃ (c : γ) (u : H3ModQ),
                              let i := A.index c
                              let Z := (A.line c).frame
                              (s,u) ∈ H.base.rootCore c ∧
                              (Zb.modPatch i = (Y s.1.1 s.1.2).modPatch i) ∧
                              P1P1Same l m q (Zb.modPatch i).1 (Zb.modPatch i).2 (u 0,u 1) ∧
                              t ∈ A.X c ∧ u ∈ A.V c ∧ ((u 0,u 1),(1 : ℂ)) ∈ Zb.modDom t.2 i ∧
                              opModPrincipal 0 (A.standard c t (H.base.localGenerator c t)) (u 0,u 1) 1 ≠ 0 ∧
                              lo ≤ ‖Z.line (t,u) 1‖ ∧ ‖Z.line (t,u) 1‖ ≤ hi ∧
                              lo ≤ ‖Z.relativeSquare (t,u)‖ ∧ ‖Z.relativeSquare (t,u)‖ ≤ hi ∧
                              lo ≤ ‖Z.baseFrame t‖ ∧ ‖Z.baseFrame t‖ ≤ hi) ∧
                          let ξ := fun p : D × MPt => ((e.symm p.1,(1 : ℂ)),F p)
                          (∃ S : Set (D × MPt),
                            IsOpen S ∧ S = U t ×ˢ ball (0 : MPt) η ∧
                            MapsTo ξ S H.skyParent ∧
                            (∀ p ∈ S, OpIsLocallyStandardModuleAtV2 (Z p.1) (F p)) ∧
                            AnalyticOnNhd ℂ (fun p => (Z p.1).coneFrame (F p)) S ∧
                            ∃ R : H1SlitProjectiveCalibrationAtlasV1 (α := γ)
                                (fun p : D × MPt => Z p.1) F (fun p i q => p ∈ S ∧ (ξ p,q) ∈ H.base.labelledCore i),
                              R.flat = H.base.rootAtlas.flat ∘ ξ ∧
                              ∀ c, R.index c = H.base.rootAtlas.index c ∧
                                R.X c = S ∩ ξ ⁻¹' H.base.rootAtlas.X c ∧ R.V c = H.base.rootAtlas.V c ∧
                                (∀ p, R.standard c p = H.base.rootAtlas.standard c (ξ p)) ∧
                                (∀ p q, (R.line c).frame.line (p,q) = (H.base.rootAtlas.line c).frame.line (ξ p,q)) ∧
                                (∀ p q, (R.line c).frame.relativeSquare (p,q) =
                                  (H.base.rootAtlas.line c).frame.relativeSquare (ξ p,q)) ∧
                                (∀ p, (R.line c).frame.baseFrame p = (H.base.rootAtlas.line c).frame.baseFrame (ξ p)) ∧
                                (∀ p ∈ R.X c, ∀ q ∈ R.V c,
                                  opModPrincipal 0 (R.standard c p (H.base.localGenerator c (ξ p))) (q 0,q 1) 1 ≠ 0) ∧
                                h4JointModuleFamilyV1 (R.X c) (R.V c) 0
                                  (fun p => R.standard c p (H.base.localGenerator c (ξ p))) ∧
                                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ =>
                                  (Z p.1.1).skyFrame (F p.1) (R.index c) (p.2 0,p.2 1)) (R.X c ×ˢ R.V c) ∧
                                ∀ j : Fin 5, AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ =>
                                  h1CoordSymbolActionReadV2 H.base c j (ξ p.1,p.2)) (R.X c ×ˢ R.V c)) ∧
                          ∀ b ∈ closure (U t),
                            let O1 := O₀ b
                            let O2 := Z b
                            let C := opToCalibratedAffine O1
                            let D := opToCalibratedAffine O2
                            let Lam := L b
                            IsFixedMarkIsometryVia (fun x => F (b,x)) (g₀ b) (g₁ b) ∧
                            ∃ (h : CalibratedAffineHom ι (Fin N)) (g : CalibratedAffineHom (Fin N) ι)
                              (R : H4OriginalRootAtEndpointV1 (α := γ) O2 0),
                              h4EndpointKeepsRootAtlasV1 H.base.rootAtlas ((e.symm b, 1), 0) R ∧
                              (∃ hZ : IsIndependentOperatorObjectV2 Lam O2,
                                let B₀ := β Lam O2 R hZ
                                IsValidJ6eObjectBetaEntry Lam O2 R Can B₀ ∧
                                g₁ b =ᶠ[𝓝 (0 : MPt)] B₀.gE ∧
                                ∃ h₁ : IsMarkedEinsteinGerm Lam (g₁ b),
                                  Can Lam (g₁ b) h₁ = Can Lam B₀.gE B₀.hgE) ∧
                              IsCalibratedAffineComparison C D h ∧ IsCalibratedAffineComparison D C g ∧
                              h.base =ᶠ[𝓝 (0 : MPt)] (fun x => F (b,x)) ∧
                              g.base =ᶠ[𝓝 (0 : MPt)] (fun x => G (b,x)) ∧
                              (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                              (
                                let Y := h4ReindexPointV1 O2 (fun x => F (b,x))
                                let D' := opToCalibratedAffine Y
                                let h' := {h with base := id}
                                let g' := {g with base := id}
                                IsIndependentOperatorObjectV2 Lam Y ∧
                                IsCalibratedAffineComparison C D' h' ∧ IsCalibratedAffineComparison D' C g' ∧
                                CalibratedAffineComparisonGermEq C C (h4CompAffHom D' h' g') (idCalibratedAffineHom C) ∧
                                CalibratedAffineComparisonGermEq D' D' (h4CompAffHom C g' h') (idCalibratedAffineHom D') ∧
                                h4ReindexPointV1 Y (fun _ => 0) = h4ReindexPointV1 O2 (fun _ => 0) ∧
                                (∀ x, h4ReindexPointV1 Y (fun _ => x) = h4ReindexPointV1 O2 (fun _ => F (b,x))) ∧
                                ∀ x, Y.Q x = O2.Q (F (b,x)) ∧ Y.tau x = O2.tau (F (b,x)) ∧
                                  Y.modDom x = O2.modDom (F (b,x)) ∧ Y.modAct x = O2.modAct (F (b,x)) ∧
                                  Y.tauMod x = O2.tauMod (F (b,x)) ∧
                                  (∀ i j, Y.rootTrans i j x = O2.rootTrans i j (F (b,x)) ∧
                                    Y.rootSquareId i j x = O2.rootSquareId i j (F (b,x)) ∧
                                    Y.baseCanonFactor i j x = O2.baseCanonFactor i j (F (b,x)) ∧
                                    Y.totalCanonCocycle i j x = O2.totalCanonCocycle i j (F (b,x))) ∧
                                  Y.coneLocSys x = O2.coneLocSys (F (b,x)) ∧ Y.coneFrame x = O2.coneFrame (F (b,x)) ∧
                                  Y.skyFrame x = O2.skyFrame (F (b,x)) ∧
                                  (OpIsLocallyStandardModuleAtV2 Y x ↔ OpIsLocallyStandardModuleAtV2 O2 (F (b,x)))) ∧
                              let rt := fun (_ : MPt) (i : Fin N) (q : H3ModQ) =>
                                (∃ a, (id : Fin N → Fin N) a = i) ∧ ((q 0,q 1),(1 : ℂ)) ∈ O2.modDom 0 i
                              ∃ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin N × γ)
                                  (fun _ : MPt => O2) (fun _ => (0 : MPt)) rt,
                                h4RootSliceStandardAtV1 Ct ∧ (∀ s, Ct.flat s = R.atlas.flat 0) ∧
                                (∀ i b, Ct.index (i,b) = i) ∧
                                Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 ∧
                                ∀ {α : Type} [Fintype α] {rs : MPt → ι → H3ModQ → Prop}
                                   (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs),
                                   h4RootSliceStandardAtV1 Cs →
                                   (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i ![q.1,q.2]) →
                                   Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
                                 ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → (Fin N))
                                   (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
                                   (R1 : H3OriginRefinementV4 Lam O1 ref1 U1) (R2 : H3OriginRefinementV4 Lam O2 ref2 U2)
                                   (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
                                   (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
                                   (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
                                   (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
                                   let C' := opToCalibratedAffine R1.object
                                   let D' := opToCalibratedAffine R2.object
                                   IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
                                   h4c2cIsQuantizedOperatorArrow R1.object R2.object 1 (fun _ => 1) id id hTo 1 kTo ∧
                                   h4c2cIsQuantizedOperatorArrow R2.object R1.object 1 (fun _ => 1) id id hFrom 1 kFrom ∧
                                   h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
                                   h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
                                   hTo.base = h.base ∧ hFrom.base = g.base ∧
                                   CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
                                     (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
                                   CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
                                     (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
                                   CalibratedAffineComparisonGermEq C' C'
                                     (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
                                   CalibratedAffineComparisonGermEq D' D'
                                     (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D') ∧
                                   ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
                                     (α' β' : Type) (fa : Fintype α') (fb : Fintype β'),
                                     letI := fa
                                     letI := fb
                                     let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
                                     let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
                                     ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
                                       (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
                                       (old1 : α' → α) (old2 : β' → (Fin N × γ)),
                                       let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
                                         hTo0.symm ▸ N2
                                       let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
                                         hFrom0.symm ▸ N1
                                       (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                                       (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                                       (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
                                       (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
                                       (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                                       h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
                                       IsCalibratedAffineComparison C' D' hTo ∧ IsCalibratedAffineComparison D' C' hFrom ∧
                                       h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto ∧
                                       h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom



open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


private theorem part19
    (simple : T_h_4_prescribed_origin_single_simple_v6)
    (tgt : T_h_4_generated_identity_target_v6)
    (ini : T_h_3_prescribed_initial_at_every_parameter_v6) : given19 := by
  intro Can β pres src pick payload ret D ι _ _ _ seed S A init hA Q geom
  have good := payload.2.2.1
  have unit : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit pres pick a ha := payload.1.2.2.2.2.1.1.2.1
  have data := @simple pres src (@unit) ret D ι _ _ _ seed S A init hA Q geom
  intro Ω L τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang back hback
  have wp31_0 := data Ω L τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang back hback
  have first := wp31_0.1
  obtain ⟨G,W,V₀,wp31_1⟩ := wp31_0.2
  have wp31_2 := wp31_1
  have oG := wp31_2.1
  have zG := wp31_2.2.1
  have gp := wp31_2.2.2.1
  have sky := wp31_2.2.2.2.1
  have frm := wp31_2.2.2.2.2.1
  have ow := wp31_2.2.2.2.2.2.1
  have zw := wp31_2.2.2.2.2.2.2.1
  have wp := wp31_2.2.2.2.2.2.2.2.1
  have oV₀ := wp31_2.2.2.2.2.2.2.2.2.1
  have zV₀ := wp31_2.2.2.2.2.2.2.2.2.2.1
  have further := wp31_2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨K,V,Qh,wp33_0⟩ := (ini seed Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal).2
  have wp33_1 := wp33_0
  have kn := wp33_1.1
  have kv := wp33_1.2.2.1
  have coord := wp33_1.2.2.2
  let orig := fun b : D => (b,(0:MPt))
  have oc : Continuous orig := continuous_id.prodMk continuous_const
  let B₀ := Ω ∩ interior K ∩ V₀ ∩ orig ⁻¹' (W ∩ G)
  refine ⟨first,G,W,V₀,oG,zG,gp,sky,frm,ow,zw,wp,oV₀,zV₀,B₀,V,Qh,
    ((hΩ.inter isOpen_interior).inter oV₀).inter ((ow.inter oG).preimage oc),
    ⟨⟨⟨h₀,mem_interior_iff_mem_nhds.mpr kn⟩,zV₀⟩,zw,zG⟩,
    fun _ h => h.1.1.1,coord,?_⟩
  intro B ne cB sub
  obtain ⟨σ,E,fs,fe,Hᵢ,rᵢ,ηᵢ,tᵢ,wp43_0⟩ := further B cB (fun b h => ⟨(sub h).2,(sub h).1.2⟩)
  have wp43_1 := wp43_0
  have le := wp43_1.1
  have lt := wp43_1.2.1
  have hv := wp43_1.2.2.1
  have cover := wp43_1.2.2.2
  refine ⟨σ,E,fs,fe,Hᵢ,rᵢ,ηᵢ,tᵢ,le,lt,hv,cover,?_⟩
  obtain ⟨k,e,W',r,g₀,a,wp46_0⟩ := @tgt Can β good pres src (@unit) ret D ι _ _ _ Ω B V L O₀ Qh coord ne cB (fun b h => kv b (interior_subset (sub h).1.1.2)) hcal (fun b h => (first b h).2.2)
  have wp46_1 := wp46_0
  have oW := wp46_1.1
  have kW := wp46_1.2.1
  have cW := wp46_1.2.2.1
  have sW := wp46_1.2.2.2.1
  have pr := wp46_1.2.2.2.2.1
  have sub' := wp46_1.2.2.2.2.2.1
  have an' := wp46_1.2.2.2.2.2.2.1
  have metric := wp46_1.2.2.2.2.2.2.2.1
  have ha' := wp46_1.2.2.2.2.2.2.2.2.1
  have ar := wp46_1.2.2.2.2.2.2.2.2.2.1
  have al := wp46_1.2.2.2.2.2.2.2.2.2.2.1
  have ag := wp46_1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ga,u,v,d,N,Y,wp46_2⟩ := wp46_1.2.2.2.2.2.2.2.2.2.2.2.2
  have wp46_3 := wp46_2
  have pd := wp46_3.1
  have test := wp46_3.2.1
  have run := @wp46_3.2.2
  refine ⟨k,e,W',r,g₀,a,oW,kW,cW,sW,pr,sub',an',metric,ha',ar,al,ag,ga,u,v,d,N,Y,pd,test,?_⟩
  intro I J' B' M _ _ _ _ r₀ Δ hΔ
  obtain ⟨W₁,Tin,m,γ,fin,wp51_0⟩ := @run I J' B' M _ _ _ _ r₀ Δ hΔ
  have wp51_1 := wp51_0
  have h1 := wp51_1.1
  have h2 := wp51_1.2.1
  have h3 := wp51_1.2.2.1
  have h4 := wp51_1.2.2.2.1
  have h5 := wp51_1.2.2.2.2.1
  have h6 := wp51_1.2.2.2.2.2.1
  have h7 := wp51_1.2.2.2.2.2.2.1
  obtain ⟨H,wp51_2⟩ := wp51_1.2.2.2.2.2.2.2
  have wp51_3 := wp51_2
  have cb := wp51_3.1
  have sep := wp51_3.2.1
  have core := wp51_3.2.2.1
  have par := wp51_3.2.2.2.1
  have sky' := wp51_3.2.2.2.2.1
  have st := wp51_3.2.2.2.2.2.1
  obtain ⟨ρ,g₁,wp51_4⟩ := wp51_3.2.2.2.2.2.2
  have wp51_5 := wp51_4
  have pρ := wp51_5.1
  have an1 := wp51_5.2.1
  have zinfo := wp51_5.2.2.1
  obtain ⟨s,U,ε,η,lo,hi,wp51_6⟩ := wp51_5.2.2.2
  have wp51_7 := wp51_6
  have a1 := wp51_7.1
  have a2 := wp51_7.2.1
  have a3 := wp51_7.2.2.1
  have a4 := wp51_7.2.2.2.1
  have a5 := wp51_7.2.2.2.2.1
  have cov := wp51_7.2.2.2.2.2.1
  have go := wp51_7.2.2.2.2.2.2
  let δ := min η rᵢ / 2
  have pd' : 0 < min η rᵢ := lt_min a2 hv.1
  have dη : δ < η := (half_lt_self pd').trans_le (min_le_left _ _)
  have dr : δ ≤ rᵢ := (half_lt_self pd').le.trans (min_le_right _ _)
  have hdep := payload.2.2.2.2.2.2.2.2.2.2.2.2 H
  have hr := hdep.2.1 (hdep.1.mpr sep)
  refine ⟨W₁,Tin,m,γ,fin,h1,h2,h3,h4,h5,h6,h7,H,cb,sep,hr.1,hr.2,
    (payload.2.2.2.2.1 H).1,core,par,sky',st,ρ,g₁,pρ,an1,zinfo,
    s,U,ε,η,lo,hi,δ,half_pos pd',dη,dr,a1,a2,a3,a4,a5,cov,?_⟩
  intro t ht
  have wp63_0 := go t ht
  have ou := wp63_0.1
  have tu := wp63_0.2.1
  have cu := wp63_0.2.2.1
  have uw := wp63_0.2.2.2.1
  obtain ⟨F,G',wp63_1⟩ := wp63_0.2.2.2.2
  have wp63_2 := wp63_1
  have fg := wp63_2.1
  have cmp := wp63_2.2.1
  have root := wp63_2.2.2.1
  have rest := wp63_2.2.2.2
  refine ⟨ou,tu,cu,uw,F,G',?_,fg,cmp,root,rest⟩
  intro b hb x hx
  have xη := closedBall_subset_ball dη hx
  have xr := closedBall_subset_closedBall dr hx
  have eq : O b = O₀ b := by
    dsimp only [O]
    rw [Set.indicator_of_mem (sub hb.1).1.1.1]
    rfl
  have ats := root b hb.2 x xη
  have inv := fg (b,x) ⟨hb.2,ball_subset_closedBall (ball_subset_ball a3 xη)⟩
  refine ⟨eq,⟨hb.1,xr⟩,ats.1,inv.2.2.1,inv.2.2.2.1,?_⟩
  intro l j w
  obtain ⟨a,z,same,balla⟩ := hv.2.2.2.2.2.2.1 (b,x) ⟨hb.1,xr⟩ (l,j) w
  have ic := (hv.2.2.2.2.2.1 a).2 ((b,x),z) (balla (mem_closedBall_self hv.2.1.le))
  have chk := (hv.2.2.2.2.1 (Hᵢ.slot a)).2.2.2.2 ((b,x),z) ic.1
  obtain ⟨d',w',_,_,sm,ix,iv,_,nz,_⟩ := ats.2.2 l j w
  exact ⟨a,z,d',w',same,balla,ic.1,chk.2.2.2.1,chk.2.2.2.2,sm,ix,iv,nz⟩



open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 4500000
set_option maxRecDepth 5600

theorem S_h_4_retained_identity_tests_v6_v1
    (hyp0 : T_h_4_prescribed_origin_single_simple_v6)
    (hyp1 : T_h_4_generated_identity_target_v6)
    (hyp2 : T_h_3_prescribed_initial_at_every_parameter_v6)
    (hyp3 : T_h_3_origin_back_v6) :
    T_h_4_retained_identity_tests_v6 := by
  have orig : given19 := (part19 hyp0 hyp1 hyp2)
  have make : T_h_3_origin_back_v6 := hyp3
  intro Can β pres src pick payload ret D ι _ _ _ seed S A init hA Q geom
  have res := @orig Can β pres src payload ret D ι _ _ _ seed S A init hA Q geom
  intro Ω L τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang tests back
  have inv := make seed S A Ω hΩ hsub
    (fun b hb => ⟨(hs b hb).2.1,(hs b hb).2.2.1,(hs b hb).2.2.2.2.1⟩)
    (fun b hb => (ha b hb).1) tests O (fun b hb => by
      have eq : O b = O₀ b := by
        dsimp only [O]
        rw [Set.indicator_of_mem hb]
        rfl
      rw [eq]
      exact ⟨rfl,rfl,rfl,rfl⟩)
  exact ⟨inv,res Ω L τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang back inv⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
