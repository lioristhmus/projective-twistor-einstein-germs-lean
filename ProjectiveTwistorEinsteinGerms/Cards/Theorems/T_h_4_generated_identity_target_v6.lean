module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_prepared_h2_generators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import Mathlib.Topology.Algebra.Module.FiniteDimension

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix


/-- A single target over the full compact disk, with precisely the shared
canonical models and beta entries of J.6. The chart comparisons and the
chosen roots on the recovered objects are carried on this very family;
the algebra at the source is used before selecting the cover. -/
def T_h_4_generated_identity_target_v6 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    HasGeneratedProjectiveReturnV4 src →
    ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
      (O : B → IndependentOperatorTuple ι) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
      H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh →
      K.Nonempty → IsCompact K → (∀ b ∈ K, (b,(0 : MPt)) ∈ V) →
      (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
      (∀ b ∈ Ω, H3OriginAlgebraV4 (L b) (O b)) →
      ∃ (k : ℕ) (e : GenerationParam k ≃L[ℂ] B) (W : Set B) (r : ℝ) (g₀ : B → MetricField)
        (a : GenerationInput k),
        IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ Ω ∧
        0 < r ∧ W ×ˢ ball (0 : MPt) r ⊆ V ∧
        (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₀ p.1 p.2 i j) (W ×ˢ ball 0 r)) ∧
        (∀ b ∈ W, CalibratedAffineRecovers (opToCalibratedAffine (O b)) (g₀ b) ∧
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
          ∀ {I J K' M : Type} [Fintype I] [Fintype J] [Fintype K'] [Fintype M]
            (r₀ : ℝ) (Δ : ConditionedDiagramData k I J K' M),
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
            ∃ (ρ : ℝ) (g₁ : B → MetricField), 0 < ρ ∧
              (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₁ p.1 p.2 i j) (W ×ˢ ball 0 ρ)) ∧
              (∀ b ∈ W, IsIndependentOperatorObjectV2 (L b) (Z b) ∧
                CalibratedAffineRecovers (opToCalibratedAffine (Z b)) (g₁ b) ∧
                IsMarkedEinsteinGerm (L b) (g₁ b) ∧
                germPlusRecord (L b) (g₁ b) = germPlusRecord (L b) (g₀ b) ∧
                germMinusRecord (L b) (g₁ b) = germMinusRecord (L b) (g₀ b) ∧
                ∃ hp : e.symm b ∈ pick.domain a ha u v,
                  HasGeneratedFibreReturnV4 (L b) (pick.operator a ha u v (e.symm b) hp) (Z b) (g₁ b)) ∧
              ∃ (s : Finset K) (U : K → Set B) (ε η lo hi : ℝ),
                0 < ε ∧ 0 < η ∧ η ≤ ε ∧ 0 < lo ∧ lo ≤ hi ∧
                (K ⊆ ⋃ t ∈ s, U t) ∧ ∀ t ∈ s, IsOpen (U t) ∧ t.val ∈ U t ∧
                  IsCompact (closure (U t)) ∧ closure (U t) ⊆ W ∧
                  ∃ F G : B × MPt → MPt,
                    (∀ y ∈ closure (U t) ×ˢ closedBall (0 : MPt) ε,
                      AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
                      G (y.1,F y) = y.2 ∧ F (y.1,G y) = y.2 ∧
                      ∀ n, h5JetEq n y Prod.snd (fun z => G (z.1,F z)) ∧
                        h5JetEq n y Prod.snd (fun z => F (z.1,G z))) ∧
                    (∀ (V : Set B) (s : ℝ) (F' G' : B × MPt → MPt),
                      IsOpen V → V ⊆ W → 0 < s →
                      (∀ b ∈ V, IsFixedMarkIsometryVia (fun x => F' (b,x)) (g₀ b) (g₁ b)) →
                      (∀ y ∈ V ×ˢ ball (0 : MPt) s, AnalyticAt ℂ F' y ∧ AnalyticAt ℂ G' y ∧
                        G' (y.1, F' y) = y.2 ∧ F' (y.1, G' y) = y.2) →
                      ∀ y ∈ (U t ∩ V) ×ˢ ball (0 : MPt) (min ε s),
                        F y = F' y ∧ G y = G' y ∧
                        F =ᶠ[𝓝 y] F' ∧ G =ᶠ[𝓝 y] G' ∧
                        (∀ n, h5JetEq n y F F' ∧ h5JetEq n y G G') ∧
                        ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
                          (read : B × MPt → X),
                          AnalyticAt ℂ (fun q : B × MPt => read (q.1,F q)) y →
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
                    let ξ := fun p : B × MPt => ((e.symm p.1,(1 : ℂ)),F p)
                    (∃ S : Set (B × MPt),
                      IsOpen S ∧ S = U t ×ˢ ball (0 : MPt) η ∧
                      MapsTo ξ S H.skyParent ∧
                      (∀ p ∈ S, OpIsLocallyStandardModuleAtV2 (Z p.1) (F p)) ∧
                      AnalyticOnNhd ℂ (fun p => (Z p.1).coneFrame (F p)) S ∧
                      ∃ R : H1SlitProjectiveCalibrationAtlasV1 (α := γ)
                          (fun p : B × MPt => Z p.1) F (fun p i q => p ∈ S ∧ (ξ p,q) ∈ H.base.labelledCore i),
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
                          AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
                            (Z p.1.1).skyFrame (F p.1) (R.index c) (p.2 0,p.2 1)) (R.X c ×ˢ R.V c) ∧
                          ∀ j : Fin 5, AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
                            h1CoordSymbolActionReadV2 H.base c j (ξ p.1,p.2)) (R.X c ×ˢ R.V c)) ∧
                    ∀ b ∈ closure (U t),
                      let O1 := O b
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

end ProjectiveTwistorEinsteinGerms.Cards

end
