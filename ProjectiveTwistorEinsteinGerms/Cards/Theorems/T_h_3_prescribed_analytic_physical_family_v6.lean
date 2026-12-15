module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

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
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

/-- The analytic physical family of H.3 for any prescribed relative incidence.
Only geometric regularity and separation of the four marked images are
used. The ten-dimensional auxiliary normalization is not imposed on the sky. -/
def T_h_3_prescribed_analytic_physical_family_v6 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    HasGeneratedProjectiveReturnV4 src →
  let Extension := fun {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
      (O : B → IndependentOperatorTuple ι) (marks : Set B) =>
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
          (v : SameSourceOverlapRequest u.Tc) (W' : Set (GenerationParam k))
          (Tin d : ℝ) (N m : ℕ) (γ : Type) (fin : Fintype γ)
          (Δ : ConditionedDiagramData k Empty Empty Empty Empty)
          (Y : GenerationParam k → ℂ → IndependentOperatorTuple (Fin N)),
          letI := fin
          let a₀ := {a with base := W'}
          let sites := (a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ ({0} : Set MPt)
          1 < Tin ∧ 0 < d ∧ a.retained ⊆ W' ∧ IsGenerationInput a₀ ∧
          IsConditionedFiniteDiagram a₀ Tin Δ ∧
          ∃ H : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m)
              a₀ Tin 1 Δ (fun p t => t * a.label p) Y sites,
            IsH1SeparatedAtRetainedIncidenceV1Projective H ∧
            H.base.pointCore = sites ∧
            H.skyParent = (W' ×ˢ ball (0 : ℂ) Tin) ×ˢ ball (0 : MPt) d ∧
            let Z := fun b => Y (e.symm b) 1
            (∀ b ∈ W, ∀ x ∈ ball (0 : MPt) d,
              OpIsLocallyStandardModuleAtV2 (Z b) x ∧ h4HasOrder0SymbolLawAt (Z b) x) ∧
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
                          ∀ _ : b ∈ marks,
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
                                 h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom;
  let Descent := fun {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
      (seed : RelativeContactSeed D ι) (Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) =>
    ∀ (α : Type) [Fintype α] (H : Set D)
      (raw : D → IndependentOperatorTuple ι),
      let O := fun b =>
        let y := H.indicator id b
        { raw y with
          UY := seed.U y, OY := seed.O y, phiY := seed.phi y,
          alphaY := seed.alpha y, cY := seed.c y, Q := fun x => Q (y,x) }
      ∀ (R : ∀ b, H3GeometricRootV4 (O b))
        (ref : α → ι) (X K : α → Set ((D × MPt) × H3ModQ)),
      let same := fun b => (O b).UY = seed.U b ∧ (O b).OY = seed.O b ∧
        (O b).phiY = seed.phi b ∧ (O b).alphaY = seed.alpha b ∧ (O b).cY = seed.c b ∧
        (O b).Q = fun x => Q (b,x)
      (∀ a, ∀ p ∈ X a, p.1.1 ∈ H) →
      let square := fun a (p : (D × MPt) × H3ModQ) =>
        (R p.1.1).squareCoord p.1.2 (ref a) (p.2 0, p.2 1)
      let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
        let s := (O μ.1).modPatch (ref a)
        let t := (O μ.1).modPatch (ref b)
        let u := p1p1Coord s t (q 0, q 1)
        (![u.1, u.2] : H3ModQ)
      let root := fun a b (μ : D × MPt) (q : H3ModQ) =>
        let A := O μ.1
        let s := A.modPatch (ref a)
        A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1)
      let edge := fun a b (p : (D × MPt) × H3ModQ) =>
        ((p.2 0, p.2 1), (1 : ℂ)) ∈ opModDomOv (O p.1.1) p.1.2 (ref a) (ref b)
      (∀ a, IsCompact (K a) ∧ K a ⊆ X a ∧ IsOpen (X a) ∧
        AnalyticOnNhd ℂ (square a) (X a) ∧
        ∀ p ∈ X a, p.1.2 ∈ (R p.1.1).base ∧
          ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 (ref a)) →
      (∀ a b, ∀ p ∈ X a, (p.1, move a b p.1 p.2) ∈ X b → edge a b p →
        let A := O p.1.1
        let s := A.modPatch (ref a)
        let r₂ := A.rootSquareId (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1)
        AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => root a b y.1 y.2) p ∧
        root a b p.1 p.2 ≠ 0 ∧ root a b p.1 p.2 ^ 2 = r₂ ∧
        A.totalCanonCocycle (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1) =
          r₂ * A.baseCanonFactor (ref a) (ref b) p.1.2) →
      ∃ δ : ℝ, 0 < δ ∧ ∃ S : ∀ a, Finset ↥(K a),
      let β := Σ a, ↥(S a)
      ∃ (Ω : β → Set (D × MPt)) (V : β → Set H3ModQ)
        (g : β → (D × MPt) → H3ModQ → ℂ),
        let U := fun i => Ω i ×ˢ V i
        let χ := fun (i j : β) => move i.1 j.1
        let value := fun (f : β → (D × MPt) → H3ModQ → ℂ) (i j : β) (μ : D × MPt) q =>
          root i.1 j.1 μ q * f i μ q / f j μ (χ i j μ q)
        let frame := fun (f : β → (D × MPt) → H3ModQ → ℂ) =>
          ∀ i, AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => f i p.1 p.2) (U i) ∧
            ∀ p ∈ U i, f i p.1 p.2 ≠ 0 ∧ f i p.1 p.2 ^ 2 = square i.1 p
        (∀ i, IsOpen (Ω i) ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
          i.2.val.val ∈ U i ∧ U i ⊆ X i.1) ∧
        (∀ a, ∀ z ∈ K a, ∃ c : ↥(S a), closedBall z δ ⊆ U ⟨a,c⟩) ∧
        frame g ∧
        (∀ i j (W : Set ((D × MPt) × H3ModQ)), W ⊆ U i →
          MapsTo (fun p => (p.1, χ i j p.1 p.2)) W (U j) →
          (∀ p ∈ W, edge i.1 j.1 p) →
          AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => χ i j p.1 p.2) W →
          AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => value g i j p.1 p.2) W ∧
          ∀ p ∈ W,
            let μ := p.1
            let q := p.2
            let A := O μ.1
            let a := ref i.1
            let b := ref j.1
            let s := A.modPatch a
            value g i j μ q ≠ 0 ∧
            value g i j μ q ^ 2 =
              (fderiv ℂ (fun w => χ i j μ w 0) q ![1,0] * fderiv ℂ (fun w => χ i j μ w 1) q ![0,1] -
               fderiv ℂ (fun w => χ i j μ w 0) q ![0,1] * fderiv ℂ (fun w => χ i j μ w 1) q ![1,0]) ∧
            A.totalCanonCocycle a b μ.2 s.1 s.2 (q 0, q 1) * square i.1 p =
              value g i j μ q ^ 2 * square j.1 (μ, χ i j μ q) * A.baseCanonFactor a b μ.2) ∧
        (∀ f, frame f →
          let ε := fun i (p : (D × MPt) × H3ModQ) => f i p.1 p.2 / g i p.1 p.2
          (∀ i, AnalyticOnNhd ℂ (ε i) (U i) ∧ ∀ p ∈ U i, ε i p ^ 2 = 1) ∧
          ∀ i j, ∀ p ∈ U i, (p.1, χ i j p.1 p.2) ∈ U j →
            value f i j p.1 p.2 =
              value g i j p.1 p.2 * ε i p / ε j (p.1, χ i j p.1 p.2)) ∧
        (∀ a, ∀ p ∈ U a, same p.1.1) ∧
        ∀ (I : Type) [Fintype I]
          (lift lower : β → (D × MPt) → F1ZSym → F1ZSym)
          (back : D → ι → ι → F1ZSym → F1ZSym)
          (i k : I → β) (Ω : I → Set (D × MPt)) (Vs Vt : I → Set H3ModQ)
          (zs ts zt tt : I → ℝ)
          (Φ ΦInv : I → (D × MPt) → F1PhasePt → F1PhasePt)
          (χInv : I → (D × MPt) → H3ModQ → H3ModQ) (scale : I → (D × MPt) → H3ModQ → ℂ)
          (K : I → Set ((D × MPt) × H3ModQ)),
          let ref := fun i : β => ref i.1
          let send := fun a b (μ : D × MPt) P =>
            lift a μ ((O μ.1).phiOp (ref a) (ref b) (lower b μ P))
          let rev := fun a b (μ : D × MPt) P =>
            lift b μ (back μ.1 (ref a) (ref b) (lower a μ P))
          let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
            let s := (O μ.1).modPatch (ref a)
            let t := (O μ.1).modPatch (ref b)
            let u := p1p1Coord s t (q 0, q 1)
            (![u.1, u.2] : H3ModQ)
          let value := fun a b (μ : D × MPt) (q : H3ModQ) =>
            let A := O μ.1
            let s := A.modPatch (ref a)
            A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1) *
              g a μ q / g b μ (move a b μ q)
          let regular := fun (B : Set (D × MPt)) (U V : Set F1PhasePt) (m : ℤ)
              (R φ L : (D × MPt) → F1ZSym → F1ZSym) =>
            ∀ μ ∈ B, ∀ q ∈ V,
            ∃ (A : Set (D × MPt)) (X Y W : Set F1PhasePt),
              IsOpen A ∧ μ ∈ A ∧ A ⊆ B ∧ q ∈ W ∧ W ⊆ V ∧
              (∀ Q, h2FamilyIsAnalytic m A U Q →
                h2FamilyIsAnalytic m A X (fun p => R p (Q p))) ∧
              (∀ Q, h2FamilyIsAnalytic m A X Q →
                h2FamilyIsAnalytic m A Y (fun p => φ p (Q p))) ∧
              (∀ Q, h2FamilyIsAnalytic m A Y Q →
                h2FamilyIsAnalytic m A W (fun p => L p (Q p)))
          let Old := fun (μ : D × MPt) =>
            let Y := O μ.1
            f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
              (opClassicalSymbolMap Y.phiY Y.cY) ∧
            (∀ i j, f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j)
              (f1ContactSymplect (Y.phiY i j) (Y.cY i j))) ∧
            (∀ i j k X Z,
              IsOpen X → f1IsConic X → X ⊆ Y.UOp k →
              IsOpen Z → f1IsConic Z → Z ⊆ Y.O3Op i j k →
              MapsTo (f1ContactSymplect (Y.phiY i k) (Y.cY i k)) Z X →
              ∀ m P, f1ZIsAnalytic m X P →
                f1ZEqOn Z (Y.phiOp i j (Y.phiOp j k P))
                  (g5Ad (Y.COp i j k) m (Y.phiOp i k P))) ∧
            (∀ (a b c : ι) (σ : P1P1Chart) (w : ℂ × ℂ),
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) c →
              Y.rootTrans a b μ.2 σ.1 σ.2 w * Y.rootTrans b c μ.2 σ.1 σ.2 w =
                Y.rootTrans a c μ.2 σ.1 σ.2 w) ∧
            (∀ (a b : ι) (σ σ' : P1P1Chart) (w : ℂ × ℂ),
              (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
              Y.rootTrans a b μ.2 σ.1 σ.2 w =
                Y.rootTrans a b μ.2 σ'.1 σ'.2 (p1p1Coord σ σ' w))
          let Tile := Set (D × MPt) × Set H3ModQ × Set H3ModQ × Set H3ModQ ×
            ℝ × ℝ × ℝ × ℝ × ℝ × ((D × MPt) → OpModSec → OpModSec) ×
            ((D × MPt) → OpModSec → OpModSec)
          let Good := fun (e : I) (z : (D × MPt) × H3ModQ) (c : Tile) =>
            let Ω' := c.1
            let V_t' := c.2.1
            let V_s' := c.2.2.1
            let V₀ := c.2.2.2.1
            let rZ' := c.2.2.2.2.1
            let rTh' := c.2.2.2.2.2.1
            let sZ := c.2.2.2.2.2.2.1
            let sTh := c.2.2.2.2.2.2.2.1
            let ρ := c.2.2.2.2.2.2.2.2.1
            let τ := c.2.2.2.2.2.2.2.2.2.1
            let τInv := c.2.2.2.2.2.2.2.2.2.2
            IsOpen Ω' ∧ z.1 ∈ Ω' ∧ Ω' ⊆ (Ω e) ∧
            IsOpen V_t' ∧ IsPreconnected V_t' ∧ z.2 ∈ V_t' ∧ V_t' ⊆ (Vt e) ∧
            IsOpen V_s' ∧ IsPreconnected V_s' ∧ (move (i e) (k e)) z.1 z.2 ∈ V_s' ∧ V_s' ⊆ (Vs e) ∧
            0 < rZ' ∧ rZ' ≤ (zt e) ∧ 0 < rTh' ∧ rTh' ≤ (tt e) ∧
            0 < sZ ∧ sZ ≤ (zs e) ∧ 0 < sTh ∧ sTh ≤ (ts e) ∧
            IsOpen V₀ ∧ IsPreconnected V₀ ∧ z.2 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
            0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
            (∀ μ ∈ Ω',
              Set.MapsTo ((χInv e) μ) V_s' V_t' ∧
              (∀ q ∈ V_s', (move (i e) (k e)) μ ((χInv e) μ q) = q) ∧
              Set.MapsTo ((ΦInv e) μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
              (∀ p ∈ h3Tube V_s' sZ sTh, (Φ e) μ ((ΦInv e) μ p) = p) ∧
              Set.MapsTo ((move (i e) (k e)) μ) V₀ V_s' ∧
              Set.MapsTo ((Φ e) μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
              (∀ pt ∈ h1SymbolCone V_t',
                opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = (value (i e) (k e)) μ ![pt.1.1, pt.1.2]) ∧
              (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
                opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
              (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
                opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
              (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                IsOpen V1 → V1 ⊆ (Vs e) → IsOpen V2 → V2 ⊆ V_t' →
                0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                Set.MapsTo ((move (i e) (k e)) μ) V2 V1 →
                Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
                let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
                  h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) (τ μ)) ∧
              (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                Set.MapsTo ((χInv e) μ) V1 V2 →
                Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
                let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
                  h4GermStdModAct h4GermStdModAct ((rev (i e) (k e)) μ) (τInv μ)) ∧
              (∀ (V1 V2 : Set H3ModQ),
                IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                Set.MapsTo ((move (i e) (k e)) μ) V2 V1 → Set.MapsTo ((χInv e) μ) V1 V2 →
                let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
                (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
              (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
                IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
                Set.MapsTo ((χInv e) μ) Vk₀ Vi → Set.MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
                  opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
            (∀ B, IsOpen B → B ⊆ Ω' →
              ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                ((∀ μ ∈ B, Set.MapsTo ((move (i e) (k e)) μ) V2 V1) →
                  (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
                  ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
                    h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
                ((∀ μ ∈ B, Set.MapsTo ((χInv e) μ) V1 V2) →
                  (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
                  ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
                    h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
            (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
              h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
            (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
              h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ))) ∧
            (∀ μ ∈ Ω', ∀ (A X : Set F1PhasePt) (pa pk rk : F1PhasePt → F1PhasePt),
              let Y := O μ.1
              let ia := ref (i e)
              let kc := ref (k e)
              let Ui := h3Tube V₀ ρ ρ
              let Uk := h3Tube V_s' sZ sTh
              IsOpen A → f1IsConic A → A ⊆ Y.OOp ia kc →
              IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
              MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
              f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
              f1IsLocalOpMap X Uk (lift (k e) μ) (fun f q => f (pk q)) →
              f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rk q)) →
              (∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (lower (k e) μ (lift (k e) μ Q)) Q) →
              h4IsOpModSemiOn X (h1SymbolCone V_s') (h1SymbolCone V₀)
                (fun P => h4GermStdModAct (lift (k e) μ P))
                (fun P => h4GermStdModAct (lift (i e) μ P)) (Y.phiOp ia kc) (τ μ)) ∧
            (∀ μ ∈ Ω', ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi₀ ti₀ zi ti zk₀ tk₀ zk tk : ℝ)
              (q : H3ModQ),
              let Ui := h3Tube Vi zi ti
              let Uk₀ := h3Tube Vk₀ zk₀ tk₀
              let Uk := h3Tube Vk zk tk
              let Wi₀ := h1SymbolCone Vi₀
              let Wi := h1SymbolCone Vi
              let Wk := h1SymbolCone Vk
              Vi ⊆ V_t' → Vk₀ ⊆ V_s' → Vk ⊆ (Vs e) → q ∈ Vi₀ →
              zi ≤ rZ' → ti ≤ rTh' → zk₀ ≤ sZ → tk₀ ≤ sTh →
              zk ≤ (zs e) → tk ≤ (ts e) →
              MapsTo ((move (i e) (k e)) μ) Vi Vk → MapsTo ((χInv e) μ) Vk₀ Vi → MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
              MapsTo ((Φ e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
              0 < zi₀ → 0 < ti₀ → zi₀ ≤ rZ' → ti₀ ≤ rTh' →
              IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
              Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
              0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
              MapsTo ((Φ e) μ) Ui Uk → MapsTo ((ΦInv e) μ) Uk₀ Ui →
              (∀ F : OpModSec → OpModSec,
                h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) F →
                opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q →
                ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) ((τ μ) v)) ∧
              (∀ (j : β) (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
                (τij τjk : OpModSec → OpModSec)
                (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt) (lam : ℂ),
                let Y := O μ.1
                let ia := ref (i e)
                let jb := ref j
                let kc := ref (k e)
                let χij := move (i e) j μ
                let σ := Y.modPatch ia
                let π := Y.modPatch jb
                let sky := Y.Q μ.2 σ.1 σ.2 (q 0, q 1)
                let C := lift (i e) μ ((O μ.1).COp (ref (i e)) (ref j) (ref (k e)))
                let ψij := send (i e) j μ
                let ψjk := send j (k e) μ
                let Jij := value (i e) j μ
                let Jjk := value j (k e) μ
                let Uj := h3Tube Vj zj tj
                let Wj := h1SymbolCone Vj
                IsOpen Vj → 0 < zj → 0 < tj →
                MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
                f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
                IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                MapsTo pa Ui A →
                f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rc q)) →
                (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
                h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
                Φij (![0, q 0, q 1], ![1, 0, 0]) =
                  (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
                opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
                opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
                AtlasInChart Y.OY sky ia → AtlasInChart Y.OY sky jb → AtlasInChart Y.OY sky kc →
                (σ.1 ≠ π.1 → q 0 ≠ 0) → (σ.2 ≠ π.2 → q 1 ≠ 0) →
                g j μ (χij q) ≠ 0 →
                g5IsNormalizedUnitary Ui C ∧
                opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q ∧
                ∀ d v, opModIsAnalytic d Wk v →
                  opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C ((τ μ) v))))
          (∀ e, IsCompact (K e) ∧ K e ⊆ Ω e ×ˢ Vt e) →
          (∀ e, ∀ μ ∈ Ω e, Old μ) →
          (∀ e,
            IsOpen (Ω e) ∧
            IsOpen (Vs e) ∧ IsPreconnected (Vs e) ∧
            IsOpen (Vt e) ∧ IsPreconnected (Vt e) ∧
            0 < (zs e) ∧ 0 < (ts e) ∧ 0 < (zt e) ∧ 0 < (tt e) ∧
            AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ e) p.1 p.2)
              ((Ω e) ×ˢ h3Tube (Vt e) (zt e) (tt e)) ∧
            AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv e) p.1 p.2)
              ((Ω e) ×ˢ h3Tube (Vs e) (zs e) (ts e)) ∧
            AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
            AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv e) p.1 p.2) ((Ω e) ×ˢ (Vs e)) ∧
            AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale e) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
            ((Ω e) ×ˢ (Vt e)) ⊆ U (i e) ∧
            MapsTo (fun p => (p.1, move (i e) (k e) p.1 p.2)) ((Ω e) ×ˢ (Vt e)) (U (k e)) ∧
            (∀ p ∈ (Ω e) ×ˢ (Vt e), edge (i e).1 (k e).1 p) ∧
            (∀ μ ∈ (Ω e), ∀ q ∈ (Vt e),
              (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0) ∧
            (∀ μ ∈ (Ω e),
              Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
              (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
              (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
                (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
              (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
                ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
                  ∑ a : Fin 3, pt.2 a * v.1 a) ∧
              (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
                (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) ∧
            (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vs e) (zs e) (ts e)) (h3Tube (Vt e) (zt e) (tt e)) ((send (i e) (k e)) μ) ((Φ e) μ)) ∧
            (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ((rev (i e) (k e)) μ) ((ΦInv e) μ)) ∧
            (∀ μ ∈ (Ω e), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
              IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
              Set.MapsTo ((Φ e) μ) V2 V1 → Set.MapsTo ((ΦInv e) μ) V1 V2 →
              (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev (i e) (k e)) μ ((send (i e) (k e)) μ P)) P) ∧
              (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send (i e) (k e)) μ ((rev (i e) (k e)) μ Q)) Q)) ∧
            (∀ B, IsOpen B → B ⊆ (Ω e) → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ),
              IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
              IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
              (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) V2 V1) →
              regular B V1 V2 m (lower (k e))
                (fun μ => (O μ.1).phiOp (ref (i e)) (ref (k e))) (lift (i e))) ∧
            (∀ B, IsOpen B → B ⊆ (Ω e) → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ),
              IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
              IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
              (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) V1 V2) →
              regular B V2 V1 m (lower (i e))
                (fun μ => back μ.1 (ref (i e)) (ref (k e))) (lift (k e)))) →
          let left := i
          let right := k
          ∃ (δ : ℝ) (keep : ∀ e, Finset ↥(K e)) (atlas : ∀ e, ↥(K e) → Tile),
            0 < δ ∧
            (∀ e, (∀ a ∈ keep e, Good e a.1 (atlas e a)) ∧
              (∀ z ∈ K e, ∃ a ∈ keep e, Metric.closedBall z δ ⊆
                (atlas e a).1 ×ˢ (atlas e a).2.2.2.1)) ∧
          ∀ {β : Type} [Fintype β]
            (S : Set (D × MPt)) (lab : β → F1ConeCoverIdx) (Z : β → Set F1QuadricPt)
            (V : β → Set H3ModQ) (r t : β → ℝ) (anchor : β → F1QuadricPt)
            (g₁ g₂ : (D × MPt) → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
            (u v : (D × MPt) → β → F1QuadricPt → ℂ)
            (ψ : (D × MPt) → β → F1ZSym → F1ZSym)
            (F G : (D × MPt) → β → OpModSec → OpModSec)
            (υ : (D × MPt) → β → β → OpModSec → OpModSec) (P : (D × MPt) → β → β → F1ZSym)
            (X Y : (D × MPt) → β → β → F1QuadricPt → Set H3ModQ)
            (σ : (D × MPt) → F1QuadricPt) (m : (D × MPt) → β) (x y : (D × MPt) → ℂ)
            (edge : β → β → I) (patch : β → β → Tile),
            let τ := fun s i j => (patch i j).2.2.2.2.2.2.2.2.2.1 s
            let U := fun i => f1SkyConeSet ∩ Z i
            let W := h1SymbolCone
            let p := fun i => h1RootOpMarkV1 (lab i)
            let read := fun i z (w : OpModSec) => opModPrincipal 0 w (p i z).1 (p i z).2
            let a := fun s i => read i (anchor i) (F s i opModGen0) * v s i (anchor i) / u s i (anchor i)
            let T := fun s i j w => h4GermStdModAct (P s i j) (υ s i j w)
            let semi := fun A B z l f H =>
              h4IsOpModSemiOn (h3Tube A z l) (W A) (W B) h4GermStdModAct h4GermStdModAct f H
            let inv := fun A B (H K : OpModSec → OpModSec) =>
              (∀ d w, opModIsAnalytic d (W A) w → opModEqOn (W A) (K (H w)) w) ∧
              (∀ d w, opModIsAnalytic d (W B) w →
                opModIsAnalytic d (W A) (K w) ∧ opModEqOn (W B) (H (K w)) w) ∧
              (∀ d w w', opModIsAnalytic d (W B) w → opModIsAnalytic d (W B) w' →
                opModEqOn (W B) w w' → opModEqOn (W A) (K w) (K w')) ∧
              (∀ d c w, opModIsAnalytic d (W B) w →
                opModEqOn (W A) (K (opModSmul c w)) (opModSmul c (K w)))
            let glue := fun s (testMod : β → OpModSec → OpModSec) =>
              ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (X s i j z)) w →
                opModEqOn (W (Y s i j z)) (testMod i (τ s i j w)) (T s i j (testMod j w))
            let localHom := fun s (testMod : β → OpModSec → OpModSec) =>
              (∀ i, semi (V i) (V i) (r i) (t i) (ψ s i) (testMod i)) ∧
              ∀ i j, ∀ z ∈ U i ∩ U j, read i z (testMod i (τ s i j opModGen0)) =
                read i z (testMod i opModGen0) * read i z (τ s i j opModGen0)
            let carries := fun s (testMod : β → OpModSec → OpModSec) =>
              let i := m s
              read i (σ s) (testMod i (opModSmul (x s / u s i (σ s)) opModGen0)) = y s / v s i (σ s)
            let J := fun s a b z =>
              let pt := p a z
              value (left (edge a b)) (right (edge a b)) s ![pt.1.1,pt.1.2]
            (∀ a b, ∀ z ∈ U a ∩ U b,
              (∃ r ∈ keep (edge a b), patch a b = atlas (edge a b) r) ∧
              S ⊆ (patch a b).1 ∧ p a z ∈ W (patch a b).2.1) →
            g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
            (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
              0 < r i ∧ 0 < t i ∧ ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (lab i) ∧ p i z ∈ W (V i)) →
            (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
            AnalyticOnNhd ℂ σ S → (∀ s ∈ S, σ s ∈ U (m s)) →
            (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, lab (m s') = lab (m s)) →
            g4IsWholeParamFrame S (fun s => lab (m s)) σ x →
            g4IsWholeParamFrame S (fun s => lab (m s)) σ y →
            (∀ i, AnalyticOnNhd ℂ (fun s => u s i (anchor i)) S ∧
              AnalyticOnNhd ℂ (fun s => v s i (anchor i)) S ∧
              h4JointModuleFamilyV1 S (V i) 0 (fun s => F s i opModGen0) ∧
              (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                h4JointModuleFamilyV1 S (V i) d (fun s => F s i (w s)) ∧
                h4JointModuleFamilyV1 S (V i) d (fun s => G s i (w s)))) →
            (∀ s ∈ S, ∀ i,
              semi (V i) (V i) (r i) (t i) (ψ s i) (F s i) ∧ inv (V i) (V i) (F s i) (G s i) ∧
              (∀ l Q, f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) Q →
                f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) (ψ s i Q)) ∧
              (∀ z ∈ U i, u s i z ≠ 0 ∧ v s i z ≠ 0 ∧ read i z (F s i opModGen0) ≠ 0 ∧
                read i z (F s i opModGen0) * v s i z = a s i * u s i z)) →
            (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
              let A := X s i j z
              let B := Y s i j z
              let L := F s i ∘ τ s i j
              let R := T s i j ∘ F s j
              IsOpen A ∧ IsPreconnected A ∧ A ⊆ V j ∧ p j z ∈ W A ∧
              IsOpen B ∧ B ⊆ V i ∧ p i z ∈ W B ∧
              ∃ (b c e f : ℝ) (φ : F1ZSym → F1ZSym) (K : OpModSec → OpModSec),
                0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < f ∧
                semi A B b c φ L ∧ semi A B b c φ R ∧ inv A B L K ∧
                f1ZIsAnalytic 0 (h3Tube B e f) (P s i j) ∧ f1FirstUnitClass (h3Tube B e f) (P s i j) ∧
                (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) (F s j w)) ∧
                (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W B) (υ s i j w)) ∧
                (∀ d w w', opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) w' →
                  opModEqOn (W A) w w' → opModEqOn (W B) (υ s i j w) (υ s i j w')) ∧
                (∀ d l w, opModIsAnalytic d (W A) w →
                  opModEqOn (W B) (υ s i j (opModSmul l w)) (opModSmul l (υ s i j w))) ∧
                J s i j z * u s i z = g₁ s (lab i) (lab j) z * u s j z ∧
                read i z (L opModGen0) =
                  read i z (F s i opModGen0) * read i z (τ s i j opModGen0) ∧
                ∀ w, opModIsAnalytic 0 (W (V j)) w → read i z (υ s i j w) * v s i z =
                  g₂ s (lab i) (lab j) z * (read j z w * v s j z)) →
            (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j, read i z (τ s i j opModGen0) = J s i j z) ∧
            ∃ (b : (D × MPt) → F1ConeCoverIdx → ℂ) (k : (D × MPt) → ℂ),
              let scale := fun s i => k s * b s (lab i) / a s i
              let N := fun s i w => opModSmul (scale s i) (F s i w)
              let M := fun s i w => opModSmul (scale s i)⁻¹ (G s i w)
              g4IsRelConeLocalSystemIso S g₂ g₁ (fun s J _ => b s J) ∧
              AnalyticOnNhd ℂ k S ∧ (∀ s ∈ S, k s ≠ 0) ∧
              g4PreservesWholeFrame S (fun s => lab (m s)) σ y x (fun s J _ => k s * b s J) ∧
              (∀ i, AnalyticOnNhd ℂ (fun s => a s i) S ∧ AnalyticOnNhd ℂ (fun s => scale s i) S ∧
                (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                  h4JointModuleFamilyV1 S (V i) d (fun s => N s i (w s)) ∧
                  h4JointModuleFamilyV1 S (V i) d (fun s => M s i (w s)))) ∧
              (∀ s ∈ S, (∀ i, scale s i ≠ 0 ∧
                semi (V i) (V i) (r i) (t i) (ψ s i) (N s i) ∧
                inv (V i) (V i) (N s i) (M s i) ∧
                ∀ z ∈ U i, read i z (N s i opModGen0) * v s i z = k s * b s (lab i) * u s i z) ∧
                localHom s (N s) ∧ glue s (N s) ∧ carries s (N s)) ∧
              (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                localHom s testMod → glue s testMod →
                ∃! l : ℂ, ∀ i d w, opModIsAnalytic d (W (V i)) w →
                  opModEqOn (W (V i)) (testMod i w) (opModSmul l (N s i w))) ∧
              (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                localHom s testMod → glue s testMod → carries s testMod →
                ∀ i d w, opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod i w) (N s i w)) ∧
              (∀ testMod : (D × MPt) → β → OpModSec → OpModSec,
                (∀ s ∈ S, localHom s (testMod s) ∧ glue s (testMod s)) →
                (∀ i, AnalyticOnNhd ℂ (fun s => read i (anchor i) (testMod s i opModGen0)) S) →
                ∃ l : (D × MPt) → ℂ, AnalyticOnNhd ℂ l S ∧ ∀ s ∈ S, ∀ i d w,
                  opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod s i w) (opModSmul (l s) (N s i w))) ∧
              ∀ l : (D × MPt) → ℂ, (∀ s ∈ S, l s * b s (lab (m s)) * x s = y s) → EqOn l k S;
  let Original := fun {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
      (s : RelativeContactSeed D ι) (Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) =>
    let Germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
        (p : F) (q q' : F1PhasePt) (K : F → F1ZSym → F1ZSym) :=
      ∃ (Ω : Set F) (S U : Set F1PhasePt)
        (Φ Ψ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ),
        let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
        IsOpen Ω ∧ p ∈ Ω ∧ IsOpen S ∧ f1IsConic S ∧ S ⊆ f1ConicSector ∧
        IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧ q ∈ U ∧ f p q = q' ∧
        (∀ μ ∈ Ω, MapsTo (f μ) U S) ∧
        (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (K μ) (f μ)) ∧
        (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun μ => K μ (f1ZCoordY l))) ∧
        ∀ μ ∈ Ω, ∀ z ∈ U,
          let y := f1PhaseToContact z
          ∃ (B : Set F) (r : ℝ),
            IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
            AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
            AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
            AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
            c μ y ≠ 0 ∧
            (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
              p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
            (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
            (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2)
    ∀ (Ω : Set D) (L : D → ℂ) (S : D → RawCentralContactSeed ι)
      (A : ∀ b, H3InitialSimpleV4 (S b))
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
    ∀ (P : Set (D × MPt)) (R : ∀ b, H3GeometricRootV4 (O b)),
      IsOpen P → 0 ∈ P → (∀ μ ∈ P, μ.1 ∈ Ω ∧ μ.2 ∈ (R μ.1).base) →
      (∀ i, ∀ b ∈ Ω, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
      (∀ μ ∈ P, ∀ i, ∀ q : H3ModQ, ((q 0,q 1), (1 : ℂ)) ∈ (O μ.1).modDom μ.2 i →
        AnalyticAt ℂ (fun t : (D × MPt) × H3ModQ =>
          (R t.1.1).squareCoord t.1.2 i (t.2 0,t.2 1)) (μ,q)) →
      let inChart := fun (μ : D × MPt) (σ : P1P1Chart) w i =>
        AtlasInChart (O μ.1).OY ((O μ.1).Q μ.2 σ.1 σ.2 w) i
      let f := fun i j (μ : D × MPt) (σ : P1P1Chart) w =>
        (O μ.1).rootTrans i j μ.2 σ.1 σ.2 w
      (∀ μ ∈ P, ∀ i j σ w, inChart μ σ w i → inChart μ σ w j →
        AnalyticAt ℂ (fun p : (D × MPt) × (ℂ × ℂ) => f i j p.1 σ p.2) (μ,w) ∧
        f i j μ σ w ≠ 0) →
      (∀ μ ∈ P, ∀ i σ w, inChart μ σ w i → f i i μ σ w = 1) →
      (∀ μ ∈ P, ∀ i j k σ w, inChart μ σ w i → inChart μ σ w j → inChart μ σ w k →
        f i j μ σ w * f j k μ σ w = f i k μ σ w) →
      (∀ μ ∈ P, ∀ i j σ σ' (w : ℂ × ℂ),
        (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
        inChart μ σ w i → inChart μ σ w j →
        f i j μ σ w = f i j μ σ' (p1p1Coord σ σ' w)) →
      let Old := fun (μ : D × MPt) =>
            let Y := O μ.1
            f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
              (opClassicalSymbolMap Y.phiY Y.cY) ∧
            (∀ i j, f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j)
              (f1ContactSymplect (Y.phiY i j) (Y.cY i j))) ∧
            (∀ i j k X Z,
              IsOpen X → f1IsConic X → X ⊆ Y.UOp k →
              IsOpen Z → f1IsConic Z → Z ⊆ Y.O3Op i j k →
              MapsTo (f1ContactSymplect (Y.phiY i k) (Y.cY i k)) Z X →
              ∀ m P, f1ZIsAnalytic m X P →
                f1ZEqOn Z (Y.phiOp i j (Y.phiOp j k P))
                  (g5Ad (Y.COp i j k) m (Y.phiOp i k P))) ∧
            (∀ (a b c : ι) (σ : P1P1Chart) (w : ℂ × ℂ),
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) c →
              Y.rootTrans a b μ.2 σ.1 σ.2 w * Y.rootTrans b c μ.2 σ.1 σ.2 w =
                Y.rootTrans a c μ.2 σ.1 σ.2 w) ∧
            (∀ (a b : ι) (σ σ' : P1P1Chart) (w : ℂ × ℂ),
              (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
              Y.rootTrans a b μ.2 σ.1 σ.2 w =
                Y.rootTrans a b μ.2 σ'.1 σ'.2 (p1p1Coord σ σ' w))
      (∀ μ ∈ P, Old μ ∧ O μ.1 = O₀ μ.1 ∧ (O μ.1).Q μ.2 = Q μ) ∧
      (∀ b, (b,(0 : MPt)) ∈ P →
        H3RootDataV4 (O b) ∧ IsH3PointAlgebroidV4 (L b) (O b) ∧
        let O := O b
        let x : MPt := 0
        ∃ (n : ℕ) (j : Fin n → ι) (z : Fin n → ℂ × ℂ) (r : Fin n → ℝ),
          let same := fun (β : P1P1Chart) (w : ℂ × ℂ) (l : Fin n) (y : ℂ × ℂ) =>
            P1P1Same β.1 β.2 w (O.modPatch (j l)).1 (O.modPatch (j l)).2 y
          let K := fun (β : P1P1Chart) (a : Fin 3 → Fin n) =>
            {u : H3ModQ | u ∈ closedBall 0 2 ∧ ∀ b, ∃ y ∈ closedBall (z (a b)) (r (a b)),
              same β (u 0, u 1) (a b) y}
          (∀ l, 0 < r l ∧ ∀ y ∈ closedBall (z l) (r l), (y, (1 : ℂ)) ∈ O.modDom x (j l)) ∧
          (∀ (β : P1P1Chart) w, ∃ l, ∃ y ∈ ball (z l) (r l), same β w l y) ∧
          (∀ β a, IsCompact (K β a)) ∧
          (∀ (a : Fin 3 → Fin n) (β : P1P1Chart) w,
            (∀ b, ∃ y ∈ closedBall (z (a b)) (r (a b)), same β w (a b) y) →
            ∃ γ, ∃ u ∈ K γ a, P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
          ∀ (Rcal : H3GeometricRootV4 O) (R : ℝ), 1 < R →
          let patch := fun (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
              (A : Set H3ModQ) (δ : ℝ) =>
            ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
              (U X Parent : Fin 3 → Set F1PhasePt)
              (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
              (F FInv : Fin 3 → OpModSec → OpModSec)
              (Clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a))
              (frame : Fin 3 → MPt × H3ModQ → ℂ)
              (Ω : Set MPt) (r : ℝ) (V Vouter : Fin 3 → Set G1Q)
              (χ η : Fin 3 → Fin 3 → MPt → ℂ → G1Q → G1Q)
              (lam J : Fin 3 → Fin 3 → MPt → ℂ → G1Q → ℂ)
              (Nphase : Fin 3 → Set F1PhasePt) (rPhase : Fin 3 → ℝ)
              (MI : Fin 3 → Fin 3 → OpModSec → OpModSec)
              (Vflow0 Vflow1 Vflow2 VflowB : Fin 3 → Fin 3 → Set G1Q)
              (Astd : Set H3ModQ) (Cstd Dstd : Fin 3 → Set F1PhasePt),
              (1 + δ < r ∧ closedBall (0 : MPt) δ ⊆ Ω ∧
                ∀ z ∈ closedBall (0 : MPt) (2*δ), ∀ w ∈ A, ∀ a : Fin 3,
                  let q := ((G a).point z w).2.1
                  z ∈ (G a).W ∧ w ∈ (G a).VOld ∧
                  AtlasInChart O.OY (O.Q z β.1 β.2 (w 0,w 1)) (I a) ∧
                  q ∈ V a ∧ q ∈ (G a).VNew ∧ (G a).U (z,q) = w) ∧
              (
               let p₀ := h4ReferenceSkyPhaseV1 0 1
               let D := Metric.ball (0 : ℂ) r
               let ai := fun a => h4CentralContactLiftV1 (G a).J (G a).d
               let aiInv := fun a => h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)
               let Γ := fun a b t μ p =>
                 h4ContractionPhaseV1 (G b).contracted (-1) t μ
                   (aiInv b (f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
                     (ai a (h4ContractionPhaseV1 (G a).contracted 1 t μ p))))
               let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
               let ψ := fun a b t μ => (Clock a).L t μ ∘ φ a b ∘ (Clock b).K t μ
               let B := fun a t μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 (G a).contracted (t,μ,q))
               let Δ := fun a b t μ => f1ZSub (B a t μ) (ψ a b t μ (B b t μ))
               let C := fun t μ => (Clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
               let M := fun a b d f =>
                 opModToH3Form d ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (opModOfH3Form d f))
               let raw := fun a b t μ d f =>
                 g2TangentEvol (fun v => Δ a b v μ) (χ a b μ) (η a b μ)
                   (lam a b μ) (J a b μ) (M a b d f) t
               let point := fun a z => ((G a).point z u).2.1
               let oldAngle := fun a z v =>
                 p1p1Coord β (O.modPatch (I a)) (((G a).U (z, v)) 0, ((G a).U (z, v)) 1)
               let e := fun a b t μ => g3LeadingCoeff (raw a b t μ 0) (point a (x + t • μ),1)
               let root := fun a b z q =>
                 let w := (G a).U (z,q)
                 let q' := ((G b).point z w).2.1
                 O.rootTrans (I a) (I b) z β.1 β.2 (w 0,w 1) * frame b (z,q') / frame a (z,q)
               let s := fun a b t μ => root a b (x + t • μ) (point a (x + t • μ))
               let τ := fun a b t μ d f => g1ModSmul (s a b t μ / e a b t μ) (raw a b t μ d f)
               let τInv := fun a b t μ d f =>
                 g1ModSmul (e a b t μ / s a b t μ)
                   (opModToH3Form d (MI a b (opModOfH3Form d
                     (g2TangentEvolInv (fun v => Δ a b v μ) (χ a b μ) (η a b μ)
                       (lam a b μ) (J a b μ) t f))))
               IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ 1 < r ∧ r < R ∧
               (∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a ∧ V a ⊆ Vouter a ∧ IsOpen (Vouter a)) ∧
               (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ p₀ ∈ U a ∧
                 IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧ Parent a ⊆ U a ∧
                 0 < rPhase a ∧ IsOpen (Nphase a) ∧ f1IsConic (Nphase a) ∧ p₀ ∈ Nphase a ∧
                 g1Tube (Vouter a) (rPhase a) (rPhase a) ⊆ Nphase a) ∧
               Nphase 0 ⊆ (Clock 0).Tgt ∧ Nphase 1 ⊆ (Clock 1).Inv ∧ Nphase 2 ⊆ (Clock 2).Inv ∧
               IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
               (∀ a, let χstd := fun q : H3ModQ =>
                   let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
                 let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
                 IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U a ∧
                 IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X a ∧
                 OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
                 h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
                 h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
                 (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧
                 (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
               (∀ a b : Fin 3, a < b →
                 IsOpen (Vflow0 a b) ∧ (0 : G1Q) ∈ Vflow0 a b ∧ V a ⊆ Vflow1 a b ∧ Vflow2 a b ⊆ Vouter b ∧
                 (∀ A', IsOpen A' → A' ⊆ VflowB a b →
                   let Z := h1SymbolCone A'
                   let Mraw := F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
                   h4IsOpModSemiOn (Nphase b) Z Z h4GermStdModAct h4GermStdModAct (φ a b) Mraw ∧
                   (∀ d v, opModIsAnalytic d Z v →
                     opModIsAnalytic d Z (Mraw v) ∧ opModIsAnalytic d Z (MI a b v) ∧
                     opModEqOn Z (MI a b (Mraw v)) v ∧ opModEqOn Z (Mraw (MI a b v)) v)) ∧
                 (F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) opModGen0 0 (0, 0) 1 ≠ 0 ∧
                 (∀ i : Fin 2,
                   AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => χ a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                   AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => η a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b)) ∧
                 AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => lam a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                 AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => J a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                 (∀ μ ∈ Ω, g2IsTangentConeFlow D (Vflow0 a b) (Vflow1 a b) (Vflow2 a b) (VflowB a b)
                   (fun t => Δ a b t μ) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) ∧
                   ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                     g1ModEqOn (g1ConeDom (Vflow1 a b)) (raw a b 0 μ d f) (M a b d f))) ∧
               (∀ a b : Fin 3, a < b →
                 ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                   (∀ n, AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1ModPt =>
                     τ a b p.1.2 p.1.1 d f n p.2.1 p.2.2) ((Ω ×ˢ D) ×ˢ g1ConeDom (Vflow1 a b))) ∧
                   (∀ (K : Set MPt) (A : Set ℂ) (B : Set G1ModPt), IsCompact K → K ⊆ Ω →
                     IsCompact A → A ⊆ D → (∀ t ∈ A, ∀ r ∈ Set.Icc (0 : ℝ) 1, (r : ℂ) * t ∈ A) →
                     IsCompact B → B ⊆ g1ConeDom (Vflow1 a b) →
                     ∃ M R, g1ModHasUniformGevrey (K ×ˢ A) B (fun p => τ a b p.2 p.1 d f) M R)) ∧
               ∀ t ∈ D, ∀ μ ∈ Ω,
                 let z := x + t • μ
                 z ∈ Rcal.base ∧
                 (∀ a, point a z ∈ V a ∧ AnalyticOnNhd ℂ (fun q => frame a (z, q)) (V a) ∧
                   ∀ q ∈ V a, frame a (z, q) ≠ 0 ∧
                     frame a (z, q) ^ 2 * Rcal.squareCoord z (I a) (oldAngle a z q) *
                       (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a z v, 1)) q).det = 1) ∧
                 f1IsLocalOpMap (Nphase 1) (Nphase 0) (ψ 0 1 t μ) (fun f p => f (Γ 0 1 t μ p)) ∧
                 f1IsLocalOpMap (Nphase 2) (Nphase 1) (ψ 1 2 t μ) (fun f p => f (Γ 1 2 t μ p)) ∧
                 f1IsLocalOpMap (Nphase 2) (Nphase 0) (ψ 0 2 t μ) (fun f p => f (Γ 0 2 t μ p)) ∧
                 f1ZIsAnalytic 0 (Nphase 0) (C t μ) ∧ f1FirstUnitClass (Nphase 0) (C t μ) ∧
                 f1ZEqOn (Nphase 0) (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
                 f1ZEqOn (Nphase 0) (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
                 (∀ m P, f1ZIsAnalytic m (Nphase 2) P →
                   f1ZEqOn (Nphase 0) (ψ 0 1 t μ (ψ 1 2 t μ P))
                     (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
                 s 0 1 t μ * s 1 2 t μ = s 0 2 t μ ∧
                 (∀ q ∈ V 0, χ 0 1 μ t q ∈ V 1 →
                   root 0 1 z q * root 1 2 z (χ 0 1 μ t q) = root 0 2 z q) ∧
                 (∀ a b : Fin 3, a < b →
                   let Wsrc := g1ConeDom (Vouter b)
                   let Wtgt := g1ConeDom (Vouter a)
                   MapsTo (χ a b μ t) (V a) (Vouter b) ∧
                   (∀ q ∈ V a, χ a b μ t q = ((G b).point z ((G a).U (z, q))).2.1) ∧
                   (∀ q ∈ VflowB a b, η a b μ t q = ((G a).point z ((G b).U (z, q))).2.1) ∧
                   e a b t μ ≠ 0 ∧ s a b t μ ≠ 0 ∧
                   AnalyticOnNhd ℂ (root a b z) (V a) ∧
                   (∀ q ∈ V a, root a b z q ≠ 0 ∧ (root a b z q) ^ 2 = (g2JacQ (χ a b μ t) q).det ∧
                     g3LeadingCoeff (τ a b t μ 0) (q, 1) = root a b z q) ∧
                   (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
                     g1ModEqOn Wsrc f g → g1ModEqOn Wtgt (τ a b t μ d f) (τ a b t μ d g)) ∧
                   (∀ d f, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wtgt (τ a b t μ d f)) ∧
                   (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
                     g1ModEqOn Wtgt (τ a b t μ d (g1ModAdd f g)) (g1ModAdd (τ a b t μ d f) (τ a b t μ d g))) ∧
                   (∀ d c f, g1ModIsAnalytic d Wsrc f →
                     g1ModEqOn Wtgt (τ a b t μ d (g1ModSmul c f)) (g1ModSmul c (τ a b t μ d f))) ∧
                   (∀ m d P f, f1ZIsAnalytic m (Nphase b) P → g1ModIsAnalytic d Wsrc f →
                     g1ModEqOn Wtgt (τ a b t μ (m + d) (g1Act m P f)) (g1Act m (ψ a b t μ P) (τ a b t μ d f))) ∧
                   (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                     g1ModIsAnalytic d (g1ConeDom (Vflow1 a b)) (τInv a b t μ d f) ∧
                     g1ModEqOn (g1ConeDom (Vflow0 a b)) (τInv a b t μ d (τ a b t μ d f)) f ∧
                     g1ModEqOn (g1ConeDom (Vflow0 a b)) (τ a b t μ d (τInv a b t μ d f)) f)) ∧
                 (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter 2)) f →
                   g1ModEqOn (g1ConeDom (V 0)) (τ 0 1 t μ d (τ 1 2 t μ d f))
                     (g3ActDeg0 (C t μ) (τ 0 2 t μ d f))))
          ∃ δ : ℝ, 0 < δ ∧ 1 + δ < R ∧
            (∀ μ ∈ closedBall (0 : MPt) δ, ∀ t ∈ closedBall (0 : ℂ) (1 + δ),
              x + t • μ ∈ closedBall (0 : MPt) (2 * δ)) ∧
            ∀ β a, ∃ (s : Finset (K β a)) (A : K β a → Set H3ModQ),
              (K β a ⊆ ⋃ u ∈ s, A u) ∧
              ∀ u ∈ s, IsOpen (A u) ∧ u.val ∈ A u ∧
                patch β u (j ∘ a) (A u) δ) ∧
      ∀ (back : D → ι → ι → F1ZSym → F1ZSym), H3PassiveInvertibleEdgesV5 Ω O back →
      ∃ (G W : Set (D × MPt)) (V₀ : Set D),
        IsOpen G ∧ 0 ∈ G ∧ G ⊆ P ∧
        (∀ μ ∈ G, IsSkyChartCompatible (O μ.1).OY (O μ.1).phiY ((O μ.1).Q μ.2)) ∧
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ P ∧ IsOpen V₀ ∧ 0 ∈ V₀ ∧
        ∃ (γ : Type) (lab : γ → ι) (N : γ → H3JointVertexV5 (D × MPt)),
          let dom := fun j => ((N j).W ×ˢ (N j).V) ∩ (G ×ˢ (Set.univ : Set H3ModQ))
          (∀ j, H3VertexRealizesV5 O (lab j) (N j)) ∧
          ∀ B : Set D, IsCompact B →
          (∀ b ∈ B, (b,(0 : MPt)) ∈ W ∩ G ∧ b ∈ V₀) →
          let X₀ := fun i => {p : (D × MPt) × H3ModQ | p.1 ∈ W ∧
            ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 i}
          ∃ (n : ℕ) (slot : Fin n → γ) (σ : Fin n → P1P1Chart)
            (K : Fin n → Set ((D × MPt) × H3ModQ)) (r : ℝ),
            let ref := lab ∘ slot
            let same := fun (β : P1P1Chart) w (l : Fin n) (u : H3ModQ) =>
              P1P1Same β.1 β.2 w (σ l).1 (σ l).2 (u 0,u 1)
            let star := fun {m : ℕ} (a : Fin (m+1) → Fin n) (β : P1P1Chart) =>
              {t : (D × MPt) × H3ModQ | t.2 ∈ closedBall 0 2 ∧
                ∀ b, ∃ y : H3ModQ, (t.1,y) ∈ K (a b) ∧ same β (t.2 0,t.2 1) (a b) y}
            0 < r ∧
            (∀ i, IsCompact (K i) ∧ ∀ p ∈ K i, p ∈ dom (slot i) ∧ p ∈ X₀ (ref i) ∧ (O p.1.1).modPatch (ref i) = σ i) ∧
            (∀ p ∈ B ×ˢ ({0} : Set MPt), ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, same β w i u ∧
              closedBall (p,u) r ⊆ K i) ∧
            (∀ m (a : Fin (m+1) → Fin n) β, IsCompact (star a β)) ∧
            (∀ m (a : Fin (m+1) → Fin n) p (β : P1P1Chart) w,
              (∀ b, ∃ y, (p,y) ∈ K (a b) ∧ same β w (a b) y) →
              ∃ γ, ∃ u : H3ModQ, (p,u) ∈ star a γ ∧ P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
          let X := fun a => X₀ (ref a) ∩ dom (slot a)
          let square := fun a (p : (D × MPt) × H3ModQ) =>
            (R p.1.1).squareCoord p.1.2 (ref a) (p.2 0, p.2 1)
          let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
            let s := (O μ.1).modPatch (ref a)
            let t := (O μ.1).modPatch (ref b)
            let u := p1p1Coord s t (q 0, q 1)
            (![u.1, u.2] : H3ModQ)
          let root := fun a b (μ : D × MPt) (q : H3ModQ) =>
            let A := O μ.1
            let s := A.modPatch (ref a)
            A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1)
          let edge := fun a b (p : (D × MPt) × H3ModQ) =>
            ((p.2 0, p.2 1), (1 : ℂ)) ∈ opModDomOv (O p.1.1) p.1.2 (ref a) (ref b)
          (∀ a, IsCompact (K a) ∧ K a ⊆ X a ∧ IsOpen (X a) ∧
            AnalyticOnNhd ℂ (square a) (X a) ∧
            ∀ p ∈ X a, p.1.2 ∈ (R p.1.1).base ∧
              ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 (ref a)) ∧
          (∀ a b, ∀ p ∈ X a, (p.1, move a b p.1 p.2) ∈ X b → edge a b p →
            let A := O p.1.1
            let s := A.modPatch (ref a)
            let r₂ := A.rootSquareId (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1)
            AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => root a b y.1 y.2) p ∧
            root a b p.1 p.2 ≠ 0 ∧ root a b p.1 p.2 ^ 2 = r₂ ∧
            A.totalCanonCocycle (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1) =
              r₂ * A.baseCanonFactor (ref a) (ref b) p.1.2) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ S : ∀ a, Finset ↥(K a),
          let β := Σ a, ↥(S a)
          ∃ (Ω : β → Set (D × MPt)) (V : β → Set H3ModQ)
            (g : β → (D × MPt) → H3ModQ → ℂ),
            let U := fun i => Ω i ×ˢ V i
            let χ := fun (i j : β) => move i.1 j.1
            let value := fun (f : β → (D × MPt) → H3ModQ → ℂ) (i j : β) (μ : D × MPt) q =>
              root i.1 j.1 μ q * f i μ q / f j μ (χ i j μ q)
            let frame := fun (f : β → (D × MPt) → H3ModQ → ℂ) =>
              ∀ i, AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => f i p.1 p.2) (U i) ∧
                ∀ p ∈ U i, f i p.1 p.2 ≠ 0 ∧ f i p.1 p.2 ^ 2 = square i.1 p
            (∀ i, IsOpen (Ω i) ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
              i.2.val.val ∈ U i ∧ U i ⊆ X i.1) ∧
            (∀ a, ∀ z ∈ K a, ∃ c : ↥(S a), closedBall z δ ⊆ U ⟨a,c⟩) ∧
            frame g ∧
            (∀ i j (W : Set ((D × MPt) × H3ModQ)), W ⊆ U i →
              MapsTo (fun p => (p.1, χ i j p.1 p.2)) W (U j) →
              (∀ p ∈ W, edge i.1 j.1 p) →
              AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => χ i j p.1 p.2) W →
              AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => value g i j p.1 p.2) W ∧
              ∀ p ∈ W,
                let μ := p.1
                let q := p.2
                let A := O μ.1
                let a := ref i.1
                let b := ref j.1
                let s := A.modPatch a
                value g i j μ q ≠ 0 ∧
                value g i j μ q ^ 2 =
                  (fderiv ℂ (fun w => χ i j μ w 0) q ![1,0] * fderiv ℂ (fun w => χ i j μ w 1) q ![0,1] -
                   fderiv ℂ (fun w => χ i j μ w 0) q ![0,1] * fderiv ℂ (fun w => χ i j μ w 1) q ![1,0]) ∧
                A.totalCanonCocycle a b μ.2 s.1 s.2 (q 0, q 1) * square i.1 p =
                  value g i j μ q ^ 2 * square j.1 (μ, χ i j μ q) * A.baseCanonFactor a b μ.2) ∧
            (∀ f, frame f →
              let ε := fun i (p : (D × MPt) × H3ModQ) => f i p.1 p.2 / g i p.1 p.2
              (∀ i, AnalyticOnNhd ℂ (ε i) (U i) ∧ ∀ p ∈ U i, ε i p ^ 2 = 1) ∧
              ∀ i j, ∀ p ∈ U i, (p.1, χ i j p.1 p.2) ∈ U j →
                value f i j p.1 p.2 =
                  value g i j p.1 p.2 * ε i p / ε j (p.1, χ i j p.1 p.2)) ∧
            let patch := fun (a : β) (p : D × MPt) => (O p.1).modPatch (ref a.1)
            let shaft := B ×ˢ closedBall (0 : MPt) r
            ∃ (M : ℕ) (index : Fin M → β) (angle : Fin M → P1P1Chart)
              (core : Fin M → Set ((D × MPt) × H3ModQ)) (η : ℝ),
            let meets := fun (γ : P1P1Chart) w (l : Fin M) (u : H3ModQ) =>
              P1P1Same γ.1 γ.2 w (angle l).1 (angle l).2 (u 0,u 1)
            0 < η ∧
            (∀ l, IsCompact (core l) ∧ ∀ p ∈ core l,
              p ∈ U (index l) ∧ patch (index l) p.1 = angle l) ∧
            (∀ p ∈ shaft, ∀ (γ : P1P1Chart) w, ∃ l, ∃ u : H3ModQ, meets γ w l u ∧
              closedBall (p,u) η ⊆ core l) ∧
            let pair := fun (a b : Fin M) => {p : (D × MPt) × H3ModQ | p ∈ core a ∧
              ∃ y : H3ModQ, (p.1,y) ∈ core b ∧ meets (angle a) (p.2 0,p.2 1) b y}
            (∀ a b, IsCompact (pair a b)) ∧
            let N' := fun t : β => N (slot t.1)
            let lift := fun a => (N' a).up
            let lower := fun a => (N' a).down
            ∃ (I : Type)
              (i k : I → β) (Ω : I → Set (D × MPt)) (Vs Vt : I → Set H3ModQ)
              (zs ts zt tt : I → ℝ),
              let ref := fun i : β => ref i.1
              let send := fun a b (μ : D × MPt) P =>
                lift a μ ((O μ.1).phiOp (ref a) (ref b) (lower b μ P))
              let rev := fun a b (μ : D × MPt) P =>
                lift b μ (back μ.1 (ref a) (ref b) (lower a μ P))
              let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let s := (O μ.1).modPatch (ref a)
                let t := (O μ.1).modPatch (ref b)
                let u := p1p1Coord s t (q 0, q 1)
                (![u.1, u.2] : H3ModQ)
              let Φ := fun e (μ : D × MPt) z => (N' (k e)).r μ
                (f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e))) ((N' (i e)).f μ z))
              let ΦInv := fun e (μ : D × MPt) z => (N' (i e)).r μ
                (f1ContactSymplect ((O μ.1).phiY (ref (k e)) (ref (i e))) ((O μ.1).cY (ref (k e)) (ref (i e))) ((N' (k e)).f μ z))
              let χInv := fun e => move (k e) (i e)
              let scale := fun e μ (q : H3ModQ) => (Φ e μ (![0,q 0,q 1], ![1,0,0])).2 0
              let value := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let A := O μ.1
                let s := A.modPatch (ref a)
                A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1) *
                  g a μ q / g b μ (move a b μ q)
              let Tile := Set (D × MPt) × Set H3ModQ × Set H3ModQ × Set H3ModQ ×
                ℝ × ℝ × ℝ × ℝ × ℝ × ((D × MPt) → OpModSec → OpModSec) ×
                ((D × MPt) → OpModSec → OpModSec)
              let Good := fun (e : I) (z : (D × MPt) × H3ModQ) (c : Tile) =>
                let Ω' := c.1
                let V_t' := c.2.1
                let V_s' := c.2.2.1
                let V₀ := c.2.2.2.1
                let rZ' := c.2.2.2.2.1
                let rTh' := c.2.2.2.2.2.1
                let sZ := c.2.2.2.2.2.2.1
                let sTh := c.2.2.2.2.2.2.2.1
                let ρ := c.2.2.2.2.2.2.2.2.1
                let τ := c.2.2.2.2.2.2.2.2.2.1
                let τInv := c.2.2.2.2.2.2.2.2.2.2
                IsOpen Ω' ∧ z.1 ∈ Ω' ∧ Ω' ⊆ (Ω e) ∧
                IsOpen V_t' ∧ IsPreconnected V_t' ∧ z.2 ∈ V_t' ∧ V_t' ⊆ (Vt e) ∧
                IsOpen V_s' ∧ IsPreconnected V_s' ∧ (move (i e) (k e)) z.1 z.2 ∈ V_s' ∧ V_s' ⊆ (Vs e) ∧
                0 < rZ' ∧ rZ' ≤ (zt e) ∧ 0 < rTh' ∧ rTh' ≤ (tt e) ∧
                0 < sZ ∧ sZ ≤ (zs e) ∧ 0 < sTh ∧ sTh ≤ (ts e) ∧
                IsOpen V₀ ∧ IsPreconnected V₀ ∧ z.2 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
                0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
                (∀ μ ∈ Ω',
                  Set.MapsTo ((χInv e) μ) V_s' V_t' ∧
                  (∀ q ∈ V_s', (move (i e) (k e)) μ ((χInv e) μ q) = q) ∧
                  Set.MapsTo ((ΦInv e) μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
                  (∀ p ∈ h3Tube V_s' sZ sTh, (Φ e) μ ((ΦInv e) μ p) = p) ∧
                  Set.MapsTo ((move (i e) (k e)) μ) V₀ V_s' ∧
                  Set.MapsTo ((Φ e) μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
                  (∀ pt ∈ h1SymbolCone V_t',
                    opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = (value (i e) (k e)) μ ![pt.1.1, pt.1.2]) ∧
                  (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
                    opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
                  (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
                    opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
                  (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ (Vs e) → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    Set.MapsTo ((move (i e) (k e)) μ) V2 V1 →
                    Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
                      h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) (τ μ)) ∧
                  (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    Set.MapsTo ((χInv e) μ) V1 V2 →
                    Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
                      h4GermStdModAct h4GermStdModAct ((rev (i e) (k e)) μ) (τInv μ)) ∧
                  (∀ (V1 V2 : Set H3ModQ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    Set.MapsTo ((move (i e) (k e)) μ) V2 V1 → Set.MapsTo ((χInv e) μ) V1 V2 →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
                    (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
                  (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
                    IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
                    Set.MapsTo ((χInv e) μ) Vk₀ Vi → Set.MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                    ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
                      opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
                (∀ B, IsOpen B → B ⊆ Ω' →
                  ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    ((∀ μ ∈ B, Set.MapsTo ((move (i e) (k e)) μ) V2 V1) →
                      (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
                      ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
                        h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
                    ((∀ μ ∈ B, Set.MapsTo ((χInv e) μ) V1 V2) →
                      (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
                      ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
                        h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
                (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
                  h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
                (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
                  h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ))) ∧
                (∀ μ ∈ Ω', ∀ (A X : Set F1PhasePt) (pa pk rk : F1PhasePt → F1PhasePt),
                  let Y := O μ.1
                  let ia := ref (i e)
                  let kc := ref (k e)
                  let Ui := h3Tube V₀ ρ ρ
                  let Uk := h3Tube V_s' sZ sTh
                  IsOpen A → f1IsConic A → A ⊆ Y.OOp ia kc →
                  IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                  MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                  f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                  f1IsLocalOpMap X Uk (lift (k e) μ) (fun f q => f (pk q)) →
                  f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rk q)) →
                  (∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (lower (k e) μ (lift (k e) μ Q)) Q) →
                  h4IsOpModSemiOn X (h1SymbolCone V_s') (h1SymbolCone V₀)
                    (fun P => h4GermStdModAct (lift (k e) μ P))
                    (fun P => h4GermStdModAct (lift (i e) μ P)) (Y.phiOp ia kc) (τ μ)) ∧
                (∀ μ ∈ Ω', ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi₀ ti₀ zi ti zk₀ tk₀ zk tk : ℝ)
                  (q : H3ModQ),
                  let Ui := h3Tube Vi zi ti
                  let Uk₀ := h3Tube Vk₀ zk₀ tk₀
                  let Uk := h3Tube Vk zk tk
                  let Wi₀ := h1SymbolCone Vi₀
                  let Wi := h1SymbolCone Vi
                  let Wk := h1SymbolCone Vk
                  Vi ⊆ V_t' → Vk₀ ⊆ V_s' → Vk ⊆ (Vs e) → q ∈ Vi₀ →
                  zi ≤ rZ' → ti ≤ rTh' → zk₀ ≤ sZ → tk₀ ≤ sTh →
                  zk ≤ (zs e) → tk ≤ (ts e) →
                  MapsTo ((move (i e) (k e)) μ) Vi Vk → MapsTo ((χInv e) μ) Vk₀ Vi → MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                  MapsTo ((Φ e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
                  0 < zi₀ → 0 < ti₀ → zi₀ ≤ rZ' → ti₀ ≤ rTh' →
                  IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
                  Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
                  0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
                  MapsTo ((Φ e) μ) Ui Uk → MapsTo ((ΦInv e) μ) Uk₀ Ui →
                  (∀ F : OpModSec → OpModSec,
                    h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) F →
                    opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q →
                    ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) ((τ μ) v)) ∧
                  (∀ (j : β) (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
                    (τij τjk : OpModSec → OpModSec)
                    (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt) (lam : ℂ),
                    let Y := O μ.1
                    let ia := ref (i e)
                    let jb := ref j
                    let kc := ref (k e)
                    let χij := move (i e) j μ
                    let σ := Y.modPatch ia
                    let π := Y.modPatch jb
                    let sky := Y.Q μ.2 σ.1 σ.2 (q 0, q 1)
                    let C := lift (i e) μ ((O μ.1).COp (ref (i e)) (ref j) (ref (k e)))
                    let ψij := send (i e) j μ
                    let ψjk := send j (k e) μ
                    let Jij := value (i e) j μ
                    let Jjk := value j (k e) μ
                    let Uj := h3Tube Vj zj tj
                    let Wj := h1SymbolCone Vj
                    IsOpen Vj → 0 < zj → 0 < tj →
                    MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
                    f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
                    IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                    IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                    IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                    MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                    MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                    MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                    MapsTo pa Ui A →
                    f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                    f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                    f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                    f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rc q)) →
                    (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                    h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
                    h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
                    Φij (![0, q 0, q 1], ![1, 0, 0]) =
                      (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
                    opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
                    opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
                    AtlasInChart Y.OY sky ia → AtlasInChart Y.OY sky jb → AtlasInChart Y.OY sky kc →
                    (σ.1 ≠ π.1 → q 0 ≠ 0) → (σ.2 ≠ π.2 → q 1 ≠ 0) →
                    g j μ (χij q) ≠ 0 →
                    g5IsNormalizedUnitary Ui C ∧
                    opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q ∧
                    ∀ d v, opModIsAnalytic d Wk v →
                      opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C ((τ μ) v))))
              (∀ a b, ∀ p ∈ pair a b, ∃ e, i e = index a ∧ k e = index b ∧
                p ∈ Ω e ×ˢ Vt e) ∧
              (∀ e, Ω e ⊆ G) ∧
              (∀ e,
                IsOpen (Ω e) ∧
                IsOpen (Vs e) ∧ IsPreconnected (Vs e) ∧
                IsOpen (Vt e) ∧ IsPreconnected (Vt e) ∧
                0 < (zs e) ∧ 0 < (ts e) ∧ 0 < (zt e) ∧ 0 < (tt e) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ e) p.1 p.2)
                  ((Ω e) ×ˢ h3Tube (Vt e) (zt e) (tt e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv e) p.1 p.2)
                  ((Ω e) ×ˢ h3Tube (Vs e) (zs e) (ts e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv e) p.1 p.2) ((Ω e) ×ˢ (Vs e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale e) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                ((Ω e) ×ˢ (Vt e)) ⊆ U (i e) ∧
                MapsTo (fun p => (p.1, move (i e) (k e) p.1 p.2)) ((Ω e) ×ˢ (Vt e)) (U (k e)) ∧
                (∀ p ∈ (Ω e) ×ˢ (Vt e), edge (i e).1 (k e).1 p) ∧
                (∀ μ ∈ (Ω e), ∀ q ∈ (Vt e),
                  (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0) ∧
                (∀ μ ∈ (Ω e),
                  Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
                    (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
                    ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
                      ∑ a : Fin 3, pt.2 a * v.1 a) ∧
                  (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
                    (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) ∧
                (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vs e) (zs e) (ts e)) (h3Tube (Vt e) (zt e) (tt e)) ((send (i e) (k e)) μ) ((Φ e) μ)) ∧
                (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ((rev (i e) (k e)) μ) ((ΦInv e) μ)) ∧
                (∀ μ ∈ (Ω e), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
                  Set.MapsTo ((Φ e) μ) V2 V1 → Set.MapsTo ((ΦInv e) μ) V1 V2 →
                  (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev (i e) (k e)) μ ((send (i e) (k e)) μ P)) P) ∧
                  (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send (i e) (k e)) μ ((rev (i e) (k e)) μ Q)) Q)) ∧
                (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vt e) (zt e) (tt e),
                  Φ e μ q ∈ h3Tube (Vs e) (zs e) (ts e) →
                  ∃ y x, Germ μ q y (lift (i e)) ∧
                    Germ μ.1 y x (fun b => (O b).phiOp (ref (i e)) (ref (k e))) ∧
                    Germ μ x (Φ e μ q) (lower (k e))) ∧
                (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vs e) (zs e) (ts e),
                  ΦInv e μ q ∈ h3Tube (Vt e) (zt e) (tt e) →
                  ∃ y x, Germ μ q y (lift (k e)) ∧
                    Germ μ.1 y x (fun b => back b (ref (i e)) (ref (k e))) ∧
                    Germ μ x (ΦInv e μ q) (lower (i e)))) ∧
              (∀ e, h3Tube (Vt e) (zt e) (tt e) ⊆ h3Tube (N' (i e)).V (N' (i e)).z (N' (i e)).θ ∧
                h3Tube (Vs e) (zs e) (ts e) ⊆ h3Tube (N' (k e)).V (N' (k e)).z (N' (k e)).θ ∧
                ∀ μ ∈ Ω e, μ ∈ (N' (i e)).W ∧ μ ∈ (N' (k e)).W ∧
                ∀ z ∈ h3Tube (Vt e) (zt e) (tt e), (N' (i e)).f μ z ∈ (O μ.1).OOp (ref (i e)) (ref (k e)) ∧
                f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e)))
                  ((N' (i e)).f μ z) = (N' (k e)).f μ (Φ e μ z)) ∧
              ∃ (J : Type) (_ : Fintype J) (l : J → I) (L : J → Set ((D × MPt) × H3ModQ))
                (t : ℝ) (keep : ∀ e, Finset ↥(L e)) (atlas : ∀ e, ↥(L e) → Tile),
                let left := i ∘ l
                let right := k ∘ l
                0 < t ∧
                (∀ j, IsCompact (L j) ∧ L j ⊆ Ω (l j) ×ˢ Vt (l j)) ∧
                (∀ e, ∀ a ∈ keep e, Good (l e) a.1 (atlas e a)) ∧
                (∀ a b, ∀ p ∈ pair a b, ∃ e, left e = index a ∧ right e = index b ∧
                  p ∈ L e ∧ ∃ v ∈ keep e, closedBall p t ⊆
                    (atlas e v).1 ×ˢ (atlas e v).2.2.2.1) ∧
                (∀ (e e₁ e₂ : J) (a : ↥(L e)) (b : ↥(L e₁)) (c : ↥(L e₂)),
                  a ∈ keep e → b ∈ keep e₁ → c ∈ keep e₂ →
                  left e₁ = left e → left e₂ = right e₁ → right e₂ = right e →
                  let z := atlas e a
                  let z₁ := atlas e₁ b
                  let z₂ := atlas e₂ c
                  let j := right e₁
                  let τik := z.2.2.2.2.2.2.2.2.2.1
                  let τij := z₁.2.2.2.2.2.2.2.2.2.1
                  let τjk := z₂.2.2.2.2.2.2.2.2.2.1
                  ∀ μ ∈ z.1, μ ∈ z₁.1 → μ ∈ z₂.1 →
                  ∀ (Vi₀ Vi Vk₀ Vk Vj : Set H3ModQ)
                    (zi₀ ti₀ zi ti zk₀ tk₀ zk tk zj tj : ℝ) (q : H3ModQ)
                    (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt),
                    let Ui := h3Tube Vi zi ti
                    let Uk₀ := h3Tube Vk₀ zk₀ tk₀
                    let Uk := h3Tube Vk zk tk
                    let Uj := h3Tube Vj zj tj
                    let Wi₀ := h1SymbolCone Vi₀
                    let Wk := h1SymbolCone Vk
                    let Y := O μ.1
                    let ia := ref (left e)
                    let jb := ref j
                    let kc := ref (right e)
                    let C := lift (left e) μ (Y.COp ia jb kc)
                    Vi ⊆ z.2.1 → Vk₀ ⊆ z.2.2.1 → Vk ⊆ Vs (l e) → q ∈ Vi₀ →
                    zi ≤ z.2.2.2.2.1 → ti ≤ z.2.2.2.2.2.1 →
                    zk₀ ≤ z.2.2.2.2.2.2.1 → tk₀ ≤ z.2.2.2.2.2.2.2.1 →
                    zk ≤ zs (l e) → tk ≤ ts (l e) →
                    MapsTo (move (left e) (right e) μ) Vi Vk →
                    MapsTo (χInv (l e) μ) Vk₀ Vi →
                    MapsTo (move (left e) (right e) μ) Vi₀ Vk₀ →
                    MapsTo (Φ (l e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
                    0 < zi₀ → 0 < ti₀ → zi₀ ≤ z.2.2.2.2.1 → ti₀ ≤ z.2.2.2.2.2.1 →
                    IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
                    Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
                    0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
                    MapsTo (Φ (l e) μ) Ui Uk → MapsTo (ΦInv (l e) μ) Uk₀ Ui →
                    Vi ⊆ z₁.2.1 → zi ≤ z₁.2.2.2.2.1 → ti ≤ z₁.2.2.2.2.2.1 →
                    Vj ⊆ Vs (l e₁) → zj ≤ zs (l e₁) → tj ≤ ts (l e₁) →
                    Vj ⊆ z₂.2.1 → zj ≤ z₂.2.2.2.2.1 → tj ≤ z₂.2.2.2.2.2.1 →
                    Vk ⊆ Vs (l e₂) → zk ≤ zs (l e₂) → tk ≤ ts (l e₂) →
                    IsOpen Vj → 0 < zj → 0 < tj →
                    MapsTo (move (left e) j μ) Vi Vj → MapsTo (move j (right e) μ) Vj Vk →
                    MapsTo (Φ (l e₁) μ) Ui Uj → MapsTo (Φ (l e₂) μ) Uj Uk →
                    IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                    IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                    IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                    MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                    MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                    MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                    MapsTo pa Ui A →
                    f1IsLocalOpMap A Ui (lift (left e) μ) (fun f q => f (pa q)) →
                    f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                    f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                    f1IsLocalOpMap Uk X (lower (right e) μ) (fun f q => f (rc q)) →
                    (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                    g5IsNormalizedUnitary Ui C ∧
                    opModPrincipal 0 (τij μ (τjk μ opModGen0)) (q 0,q 1) 1 =
                      value (left e) (right e) μ q ∧
                    ∀ d v, opModIsAnalytic d Wk v →
                      opModEqOn Wi₀ (τij μ (τjk μ v)) (h4GermStdModAct C (τik μ v))) ∧
                (∀ (e e₁ e₂ : J) (a : ↥(L e)) (b : ↥(L e₁)) (c : ↥(L e₂)),
                  a ∈ keep e → b ∈ keep e₁ → c ∈ keep e₂ →
                  left e₁ = left e → left e₂ = right e₁ → right e₂ = right e →
                  let z := atlas e a
                  let z₁ := atlas e₁ b
                  let z₂ := atlas e₂ c
                  let j := right e₁
                  let τik := z.2.2.2.2.2.2.2.2.2.1
                  let τij := z₁.2.2.2.2.2.2.2.2.2.1
                  let τjk := z₂.2.2.2.2.2.2.2.2.2.1
                  ∀ μ₀ ∈ z.1, μ₀ ∈ z₁.1 → μ₀ ∈ z₂.1 →
                  ∀ q₀ ∈ z.2.2.2.1, q₀ ∈ z₁.2.2.2.1 →
                  let qj := move (left e) j μ₀ q₀
                  let qk := move (left e) (right e) μ₀ q₀
                  qj ∈ z₂.2.2.2.1 →
                  move j (right e) μ₀ qj = qk ∧
                  let Di := h3Tube (Vt (l e)) (zt (l e)) (tt (l e)) ∩ h3Tube (Vt (l e₁)) (zt (l e₁)) (tt (l e₁))
                  let Dj := h3Tube (Vt (l e₂)) (zt (l e₂)) (tt (l e₂))
                  let Dk := h3Tube (Vs (l e)) (zs (l e)) (ts (l e))
                  ∃ (N : Set (D × MPt)) (ri₀ ri rj rk₀ rk : ℝ),
                    let Vi₀ := ball q₀ ri₀
                    let Vi := ball q₀ ri
                    let Vj := ball qj rj
                    let Vk₀ := ball qk rk₀
                    let Vk := ball qk rk
                    let Ui₀ := h3Tube Vi₀ ri₀ ri₀
                    let Ui := h3Tube Vi ri ri
                    let Uj := h3Tube Vj rj rj
                    let Uk₀ := h3Tube Vk₀ rk₀ rk₀
                    let Uk := h3Tube Vk rk rk
                    IsOpen N ∧ μ₀ ∈ N ∧ N ⊆ z.1 ∩ z₁.1 ∩ z₂.1 ∧
                    0 < ri₀ ∧ ri₀ ≤ ri ∧ 0 < ri ∧ 0 < rj ∧ 0 < rk₀ ∧ rk₀ ≤ rk ∧ 0 < rk ∧
                    Vi ⊆ z.2.1 ∧ Vi ⊆ z₁.2.1 ∧ Vj ⊆ z₂.2.1 ∧ Vj ⊆ Vs (l e₁) ∧
                    Vk ⊆ z.2.2.1 ∧ Vk ⊆ Vs (l e) ∧ Vk ⊆ Vs (l e₂) ∧
                    ri ≤ z.2.2.2.2.1 ∧ ri ≤ z.2.2.2.2.2.1 ∧
                    ri ≤ z₁.2.2.2.2.1 ∧ ri ≤ z₁.2.2.2.2.2.1 ∧
                    rj ≤ z₂.2.2.2.2.1 ∧ rj ≤ z₂.2.2.2.2.2.1 ∧
                    rj ≤ zs (l e₁) ∧ rj ≤ ts (l e₁) ∧
                    rk ≤ z.2.2.2.2.2.2.1 ∧ rk ≤ z.2.2.2.2.2.2.2.1 ∧
                    rk ≤ zs (l e) ∧ rk ≤ ts (l e) ∧ rk ≤ zs (l e₂) ∧ rk ≤ ts (l e₂) ∧
                    Ui ⊆ Di ∧ Uj ⊆ Dj ∧ Uk ⊆ Dk ∧
                    ∀ μ ∈ N,
                    let Y := O μ.1
                    let ia := ref (left e)
                    let jb := ref j
                    let kc := ref (right e)
                    let C := lift (left e) μ (Y.COp ia jb kc)
                    MapsTo (move (left e) j μ) Vi Vj ∧ MapsTo (move j (right e) μ) Vj Vk ∧
                    MapsTo (move (left e) (right e) μ) Vi Vk ∧
                    MapsTo (χInv (l e) μ) Vk₀ Vi ∧ MapsTo (move (left e) (right e) μ) Vi₀ Vk₀ ∧
                    MapsTo (Φ (l e₁) μ) Ui Uj ∧ MapsTo (Φ (l e₂) μ) Uj Uk ∧
                    MapsTo (Φ (l e) μ) Ui Uk ∧ MapsTo (ΦInv (l e) μ) Uk₀ Ui ∧
                    MapsTo (Φ (l e) μ) Ui₀ Uk₀ ∧
                      g5IsNormalizedUnitary Ui C ∧
                      (∀ q ∈ Vi₀, opModPrincipal 0 (τij μ (τjk μ opModGen0)) (q 0,q 1) 1 =
                        value (left e) (right e) μ q) ∧
                      ∀ d v, opModIsAnalytic d (h1SymbolCone Vk) v →
                        opModEqOn (h1SymbolCone Vi₀) (τij μ (τjk μ v))
                          (h4GermStdModAct C (τik μ v))) ∧
              (∀ d₀ ∈ B,
                let p : D × MPt := (d₀,0)
                let Y := O p.1
                let x := p.2
                let lab := fun t => ref (index t)
                let N := fun t => N' (index t)
                let ang := fun t => Y.modPatch (lab t)
                let val := fun t s => value (index t) (index s) p
                let meet := fun i j (u v : H3ModQ) =>
                  (p,u) ∈ core i ∧ (p,v) ∈ core j ∧
                  P1P1Same (ang i).1 (ang i).2 (u 0,u 1) (ang j).1 (ang j).2 (v 0,v 1)
                let hit := fun i j (u : H3ModQ) (Q : OpModSec → OpModSec) =>
                  ∃ e, ∃ v ∈ keep e, left e = index i ∧ right e = index j ∧
                    p ∈ (atlas e v).1 ∧ u ∈ (atlas e v).2.2.2.1 ∧
                    Q = (atlas e v).2.2.2.2.2.2.2.2.2.1 p
                (∀ i j u Q, hit i j u Q → H3FibreEdgeV5 O p (lab i) (lab j) (N i) (N j) u Q (val i j)) ∧
                (∀ i j k u v w, meet i j u v → meet j k v w → meet i k u w →
                  ∀ Q₁ Q₂ Q₃, hit i j u Q₁ → hit j k v Q₂ → hit i k u Q₃ →
                  opModPrincipal 0 (Q₁ (Q₂ opModGen0)) (u 0,u 1) 1 = val i k u) ∧
                  ∃ (α : Type) (_ : Fintype α) (slot : α → Fin M) (A : α → H3FibreWindowV5)
                    (Z : α → Set F1QuadricPt),
                    let U := fun i => f1SkyConeSet ∩ Z i
                    let label := lab ∘ slot
                    let q := fun i z => (h1FrameConePointV1 (ang (slot i),false) z).1
                    (∀ i, H3FibreWindowFitsV5 O p (label i) (N (slot i)) (A i) ∧
                      IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
                      ContinuousOn (q i) (U i) ∧ ∀ z ∈ U i, z ∈ f1SkyConeChartDom (ang (slot i)) ∧
                        q i z ∈ (A i).V ∧ (p,q i z) ∈ core (slot i)) ∧
                    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
                    (∀ i j, ∀ z ∈ U i ∩ U j, h3FibreMoveV5 Y (label i) (label j) (q i z) = q j z) ∧
                    ∃ (T : Fin M → Fin M → H3ModQ → OpModSec → OpModSec),
                      (∀ i j u v, meet i j u v → hit i j u (T i j u)) ∧
                      let c := fun i j z =>
                        h3FibreRatioV5 Y x (label i) (label j) (A i) (A j) (val (slot i) (slot j)) (q i z)
                      let solves := fun b : α → ℂ => ∀ i j, ∀ z ∈ U i ∩ U j, b i * c i j z = b j
                      (∀ i j, ∀ z ∈ U i ∩ U j,
                        H3FibreGermRatioV5 Y x (label i) (label j) (A i) (A j) (q i z)
                          (T (slot i) (slot j) (q i z)) (val (slot i) (slot j))) ∧
                      (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c i j z * c j k z = c i k z) ∧
                      ∀ (o : α) (r : ℂ), r ≠ 0 → ∃ b : α → ℂ, b o = r ∧
                        (∀ i, b i ≠ 0) ∧ solves b ∧ (∀ f, solves f → ∀ i, f i = (f o / r) * b i) ∧
                        ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                          H3FibreEdgeV5 O p (label i) (label j) (N (slot i)) (N (slot j))
                            (q i z) Q' (val (slot i) (slot j)) →
                          let u := q i z
                          let w := h3FibreMoveV5 Y (label i) (label j) u
                          ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                            ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A i).V ∧
                              IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A j).V ∧
                              let Wi := h1SymbolCone X
                              let Wj := h1SymbolCone W
                              OpModOvPair Y x (label i) (label j) Wj Wi ∧
                              OpModOvPair Y x (label j) (label i) Wi Wj ∧
                              (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                              ∀ d v, opModIsAnalytic d Wj v →
                                opModEqOn Wi
                                  (opModSmul (b i) ((A i).read (Y.tauMod x (label i) (label j) ((A j).back v))))
                                  (Q' (opModSmul (b j) v))) ∧

              (let p := fun s : D => (s,(0 : MPt))
               let mark := fun i => ref (index i)
               let N₀ := fun i => N' (index i)
               let val := fun s i j => value (index i) (index j) (p s)
               let hit := fun (s : D) (i j : Fin M) (u : H3ModQ) (Q : OpModSec → OpModSec) =>
                 ∃ e, ∃ v ∈ keep e, left e = index i ∧ right e = index j ∧
                   p s ∈ (atlas e v).1 ∧ u ∈ (atlas e v).2.2.2.1 ∧
                   Q = (atlas e v).2.2.2.2.2.2.2.2.2.1 (p s)
               let G := p ⁻¹' G
               ∀ {K : Type} (slot : K → Fin M) (W : K → Set D) (V : K → Set H3ModQ)
                 (F : D → K → H3FibreWindowV5),
               (∀ k, IsOpen (W k) ∧ IsOpen (V k) ∧
                 ∀ s ∈ W k, H3FibreWindowFitsV5 O (p s) (mark (slot k)) (N₀ (slot k)) (F s k) ∧
                   V k ⊆ (F s k).V) →
               (∀ s ∈ B, ∀ i u, closedBall (p s,u) η ⊆ core i → ∃ k, slot k = i ∧ s ∈ W k ∧ u ∈ V k) →
               (∀ k l, ∀ s ∈ W k ∩ W l, ∀ u ∈ V k,
                 h3FibreMoveV5 (O s) (mark (slot k)) (mark (slot l)) u ∈ V l →
                 AnalyticAt ℂ (fun y => opModPrincipal 0 ((F y k).read
                   ((O y).tauMod 0 (mark (slot k)) (mark (slot l)) ((F y l).back opModGen0))) (u 0,u 1) 1) s) →
               ∃ (L : Finset ↥B) (P : ↥B → Set D), (B ⊆ ⋃ b ∈ L, P b) ∧
               ∀ b ∈ L, let S := P b
                 IsOpen S ∧ b.val ∈ S ∧ S ⊆ G ∧
                 ∃ (α : Type) (_ : Fintype α) (idx : α → K) (Z : α → Set F1QuadricPt),
                   let l := slot ∘ idx
                   let lab := mark ∘ l
                   let N := N₀ ∘ l
                   let A := fun s i => F s (idx i)
                   let J := fun s i j => val s (l i) (l j)
                   let q := fun i z => (h1FrameConePointV1 (angle (l i),false) z).1
                   let U := fun i => f1SkyConeSet ∩ Z i
                   let c := fun s i j z => h3FibreRatioV5 (O s) 0 (lab i) (lab j) (A s i) (A s j)
                     (J s i j) (q i z)
                   let solves := fun s (r : α → ℂ) =>
                     ∀ i j, ∀ z ∈ U i ∩ U j, r i * c s i j z = r j
                   (∀ i, S ⊆ W (idx i) ∧ IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
                     ContinuousOn (q i) (U i) ∧
                     ∀ z ∈ U i, q i z ∈ V (idx i) ∧ ∀ s ∈ S, (p s,q i z) ∈ core (l i)) ∧
                   (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
                   (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S ∧
                     ∀ s ∈ S, ∃ R, hit s (l i) (l j) (q i z) R) ∧
                   ∀ o : α,
                   (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
                   (∀ s ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) ∧
                   ∀ f g : D → ℂ, AnalyticOnNhd ℂ f S → AnalyticOnNhd ℂ g S →
                     (∀ s ∈ S, f s ≠ 0 ∧ g s ≠ 0) →
                     ∃ b : D → α → ℂ,
                       (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
                       ∀ s ∈ S, b s o * f s = g s ∧ (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
                         (∀ t, solves s t → t o * f s = g s → t = b s) ∧
                         (∀ i, (b s i)⁻¹ * b s i = 1 ∧ b s i * (b s i)⁻¹ = 1) ∧
                         ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                           H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
                           let u := q i z
                           let w := h3FibreMoveV5 (O s) (lab i) (lab j) u
                           ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                             ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                               IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                               let Wi := h1SymbolCone X
                               let Wj := h1SymbolCone W
                               OpModOvPair (O s) 0 (lab i) (lab j) Wj Wi ∧
                               OpModOvPair (O s) 0 (lab j) (lab i) Wi Wj ∧
                               (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                               ∀ d v, opModIsAnalytic d Wj v →
                                 opModEqOn Wi
                                   (opModSmul (b s i) ((A s i).read ((O s).tauMod 0 (lab i) (lab j) ((A s j).back v))))
                                   (Q' (opModSmul (b s j) v))) ∧
              (∀ e f : J, ∀ a ∈ keep e, ∀ b ∈ keep f,
                  left e = left f → right e = right f →
                  let z := atlas e a
                  let w := atlas f b
                  ∀ μ₀ ∈ z.1 ∩ w.1, ∀ q₀ ∈ z.2.2.2.1 ∩ w.2.2.2.1,
                  let u := move (left e) (right e) μ₀ q₀
                  ∀ X Y : Set H3ModQ, IsOpen X → q₀ ∈ X → IsOpen Y → u ∈ Y →
                  ∃ (B : Set (D × MPt)) (X' Y' : Set H3ModQ),
                    IsOpen B ∧ μ₀ ∈ B ∧ B ⊆ z.1 ∩ w.1 ∧
                    IsOpen X' ∧ q₀ ∈ X' ∧ X' ⊆ X ∧ X' ⊆ z.2.2.2.1 ∩ w.2.2.2.1 ∧
                    IsOpen Y' ∧ u ∈ Y' ∧ Y' ⊆ Y ∧ Y' ⊆ z.2.2.1 ∩ w.2.2.1 ∧
                    ∀ μ ∈ B, MapsTo (move (left e) (right e) μ) X' Y' ∧
                      ∀ d v, opModIsAnalytic d (h1SymbolCone Y') v →
                        opModEqOn (h1SymbolCone X')
                          (z.2.2.2.2.2.2.2.2.2.1 μ v) (w.2.2.2.2.2.2.2.2.2.1 μ v)) ∧
              shaft ⊆ G ∧
              (let p := fun s : D × MPt => s
               let mark := fun i => ref (index i)
               let N₀ := fun i => N' (index i)
               let val := fun s i j => value (index i) (index j) (p s)
               let hit := fun (s : D × MPt) (i j : Fin M) (u : H3ModQ) (Q : OpModSec → OpModSec) =>
                 ∃ e, ∃ v ∈ keep e, left e = index i ∧ right e = index j ∧
                   p s ∈ (atlas e v).1 ∧ u ∈ (atlas e v).2.2.2.1 ∧
                   Q = (atlas e v).2.2.2.2.2.2.2.2.2.1 (p s)
               ∀ (act : D → MPt → ι → F1ZSym → OpModSec → OpModSec)
                 (maps : D → MPt → ι → ι → OpModSec → OpModSec),
               let O := fun s => { O s with modAct := act s, tauMod := maps s }
               ∀ B : Set (D × MPt), IsCompact B → B ⊆ shaft →
               ∀ G' : Set (D × MPt), IsOpen G' → B ⊆ G' → G' ⊆ G →
               (∀ s ∈ G', OpIsLocallyStandardModuleAtV2 (O s.1) s.2) →
               let G := G'
               ∀ {K : Type} (slot : K → Fin M) (W : K → Set (D × MPt)) (V : K → Set H3ModQ)
                 (F : D × MPt → K → H3FibreWindowV5),
               (∀ k, IsOpen (W k) ∧ IsOpen (V k) ∧
                 ∀ s ∈ W k, H3FibreWindowFitsV5 O (p s) (mark (slot k)) (N₀ (slot k)) (F s k) ∧
                   V k ⊆ (F s k).V) →
               (∀ s ∈ B, ∀ i u, closedBall (p s,u) η ⊆ core i → ∃ k, slot k = i ∧ s ∈ W k ∧ u ∈ V k) →
               (∀ k l, ∀ s ∈ W k ∩ W l, ∀ u ∈ V k,
                 h3FibreMoveV5 (O (p s).1) (mark (slot k)) (mark (slot l)) u ∈ V l →
                 AnalyticAt ℂ (fun y => opModPrincipal 0 ((F y k).read
                   ((O (p y).1).tauMod (p y).2 (mark (slot k)) (mark (slot l)) ((F y l).back opModGen0))) (u 0,u 1) 1) s) →
               ∃ (L : Finset ↥B) (P : ↥B → Set (D × MPt)), (B ⊆ ⋃ b ∈ L, P b) ∧
               ∀ b ∈ L, let S := P b
                 IsOpen S ∧ b.val ∈ S ∧ S ⊆ G ∧
                 ∃ (α : Type) (_ : Fintype α) (idx : α → K) (Z : α → Set F1QuadricPt),
                   let l := slot ∘ idx
                   let lab := mark ∘ l
                   let N := N₀ ∘ l
                   let A := fun s i => F s (idx i)
                   let J := fun s i j => val s (l i) (l j)
                   let q := fun i z => (h1FrameConePointV1 (angle (l i),false) z).1
                   let U := fun i => f1SkyConeSet ∩ Z i
                   let c := fun s i j z => h3FibreRatioV5 (O (p s).1) (p s).2 (lab i) (lab j) (A s i) (A s j)
                     (J s i j) (q i z)
                   let solves := fun s (r : α → ℂ) =>
                     ∀ i j, ∀ z ∈ U i ∩ U j, r i * c s i j z = r j
                   (∀ i, S ⊆ W (idx i) ∧ IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
                     ContinuousOn (q i) (U i) ∧
                     ∀ z ∈ U i, q i z ∈ V (idx i) ∧ ∀ s ∈ S, (p s,q i z) ∈ core (l i)) ∧
                   (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
                   (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S ∧
                     ∀ s ∈ S, ∃ R, hit s (l i) (l j) (q i z) R) ∧
                   ∀ o : α,
                   (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
                   (∀ s ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) ∧
                   ∀ f g : D × MPt → ℂ, AnalyticOnNhd ℂ f S → AnalyticOnNhd ℂ g S →
                     (∀ s ∈ S, f s ≠ 0 ∧ g s ≠ 0) →
                     ∃ b : D × MPt → α → ℂ,
                       (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
                       ∀ s ∈ S, b s o * f s = g s ∧ (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
                         (∀ t, solves s t → t o * f s = g s → t = b s) ∧
                         (∀ i, (b s i)⁻¹ * b s i = 1 ∧ b s i * (b s i)⁻¹ = 1) ∧
                         ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                           H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
                           let u := q i z
                           let w := h3FibreMoveV5 (O (p s).1) (lab i) (lab j) u
                           ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                             ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                               IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                               let Wi := h1SymbolCone X
                               let Wj := h1SymbolCone W
                               OpModOvPair (O (p s).1) (p s).2 (lab i) (lab j) Wj Wi ∧
                               OpModOvPair (O (p s).1) (p s).2 (lab j) (lab i) Wi Wj ∧
                               (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                               ∀ d v, opModIsAnalytic d Wj v →
                                 opModEqOn Wi
                                   (opModSmul (b s i) ((A s i).read ((O (p s).1).tauMod (p s).2 (lab i) (lab j) ((A s j).back v))))
                                   (Q' (opModSmul (b s j) v))) ∧              (∀ {α : Type}
                  (S : Set (D × MPt)) (Z : α → Set F1QuadricPt) (o : α)
                  (I₀ : α → F1ConeCoverIdx) (V : α → Set H3ModQ) (anchor : α → F1QuadricPt)
                  (A B : (D × MPt) → α → α → F1QuadricPt → Set H3ModQ)
                  (τ υ : (D × MPt) → α → α → F1QuadricPt → OpModSec → OpModSec)
                  (R Q J₀ : (D × MPt) → α → α → F1QuadricPt → ℂ) (u v : (D × MPt) → α → F1QuadricPt → ℂ)
                  (σ : (D × MPt) → F1QuadricPt) (x y : (D × MPt) → α → ℂ),
                  let U := fun i => f1SkyConeSet ∩ Z i
                  let W := h1SymbolCone
                  let p := fun i => h1RootOpMarkV1 (I₀ i)
                  let read := fun i z w => opModPrincipal 0 w (p i z).1 (p i z).2
                  let lead := fun (F : (D × MPt) → α → α → F1QuadricPt → OpModSec → OpModSec) s i j z =>
                    read i z (F s i j z opModGen0)
                  let e := lead τ
                  let f := lead υ
                  let semi := fun X Y r t φ F =>
                    h4IsOpModSemiOn (h3Tube X r t) (W X) (W Y) h4GermStdModAct h4GermStdModAct φ F
                  let localHom := fun (F₁ : α → OpModSec → OpModSec) =>
                    ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
                      ∃ r t, 0 < r ∧ 0 < t ∧ semi X X r t id (F₁ i)
                  let glue := fun (T H : (D × MPt) → α → α → F1QuadricPt → OpModSec → OpModSec)
                      s (F₁ : α → OpModSec → OpModSec) =>
                    ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (A s i j z)) w →
                      opModEqOn (W (B s i j z)) (F₁ i (T s i j z w)) (H s i j z (F₁ j w))
                  let carries := fun s (F₁ : α → OpModSec → OpModSec) =>
                    ∀ i, σ s ∈ U i → read i (σ s) (F₁ i (opModSmul (x s i) opModGen0)) = y s i
                  let framed := fun (L : (D × MPt) → α → α → F1QuadricPt → ℂ) (w : (D × MPt) → α → ℂ) =>
                    (∀ s ∈ S, ∀ i, σ s ∈ U i → w s i ≠ 0 ∧ AnalyticAt ℂ (fun a => w a i) s) ∧
                    ∀ s ∈ S, ∀ i j, σ s ∈ U i ∩ U j → w s i = L s i j (σ s) * w s j
                  let roots := fun (L H : (D × MPt) → α → α → F1QuadricPt → ℂ)
                      (g : (D × MPt) → α → F1QuadricPt → ℂ) =>
                    (∀ s ∈ S, ∀ i, ∀ z ∈ U i, g s i z ≠ 0 ∧ AnalyticAt ℂ (fun a => g a i z) s) ∧
                    (∀ s ∈ S, ∀ i j, ContinuousOn (L s i j) (U i ∩ U j) ∧
                      (∀ z ∈ U i ∩ U j, L s i j z ≠ 0 ∧
                        L s i j z * g s j z = H s i j z * g s i z ∧
                        H s i j z ^ 2 * g s i z ^ 2 = J₀ s i j z * g s j z ^ 2) ∧
                      ∀ k, ∀ z ∈ U i ∩ U j ∩ U k, H s i j z * H s j k z = H s i k z) ∧
                    ∀ i j, ∀ z ∈ U i ∩ U j, ContinuousOn (fun s => L s i j z) S
                  let eqMap := fun (F₁ F : α → OpModSec → OpModSec) =>
                    ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
                      ∀ d w, opModIsAnalytic d (W X) w → opModEqOn (W X) (F₁ i w) (F i w)
                  IsOpen S →
                  (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsPreconnected (U i) ∧
                    IsOpen (V i) ∧ IsPreconnected (V i) ∧
                    ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (I₀ i) ∧ p i z ∈ W (V i)) →
                  (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
                  AnalyticOnNhd ℂ σ S → MapsTo σ S f1SkyConeSet →
                  framed e x → framed f y → roots e R u → roots f Q v →
                  (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
                    let X := A s i j z
                    let Y := B s i j z
                    let T := τ s i j z
                    IsOpen X ∧ IsPreconnected X ∧ X ⊆ V j ∧ p j z ∈ W X ∧
                    IsOpen Y ∧ IsPreconnected Y ∧ Y ⊆ V i ∧ p i z ∈ W Y ∧
                    ∃ (label : J) (a : ↥(L label)),
                      let tile := atlas label a
                      let w := l label
                      let op := send (left label) (right label) s
                      a ∈ keep label ∧ s ∈ tile.1 ∧ X = Vs w ∧ Y ⊆ tile.2.2.2.1 ∧
                      T = tile.2.2.2.2.2.2.2.2.2.1 s ∧
                      semi X Y (zs w) (ts w) op (υ s i j z) ∧
                      semi X tile.2.1 (zs w) (ts w) op (υ s i j z)) →
                  ∃ (b : (D × MPt) → α → ℂ) (k : (D × MPt) → ℂ),
                    let raw := fun s i z => b s i * u s i z / v s i z
                    let scale := fun s i => k s * b s i
                    let G := fun s i => opModSmul (b s i)
                    let N := fun s i => opModSmul (scale s i)
                    let M := fun s i => opModSmul (scale s i)⁻¹
                    (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧
                      AnalyticOnNhd ℂ (fun s => scale s i) S ∧
                      ∀ z ∈ U i, AnalyticOnNhd ℂ (fun s => raw s i z) S) ∧
                    AnalyticOnNhd ℂ k S ∧
                    (∀ s ∈ S, b s o = 1 ∧ k s ≠ 0 ∧
                      (∀ i, b s i ^ 2 = 1 ∧ scale s i ≠ 0 ∧
                        (∀ z ∈ U i, raw s i z ^ 2 * v s i z ^ 2 = u s i z ^ 2) ∧
                        (∀ z ∈ U i, ∀ j, z ∈ U j →
                          raw s i z * R s i j z = Q s i j z * raw s j z) ∧
                        (σ s ∈ U i → scale s i * x s i = y s i ∧
                          (scale s i ^ 2 = 1 ↔ y s i ^ 2 = x s i ^ 2))) ∧
                      localHom (G s) ∧ glue τ υ s (G s) ∧
                      localHom (N s) ∧ localHom (M s) ∧ glue τ υ s (N s) ∧ glue υ τ s (M s) ∧
                      carries s (N s) ∧ (∀ i w, M s i (N s i w) = w ∧ N s i (M s i w) = w) ∧
                      (∀ F₁, localHom F₁ → glue τ υ s F₁ →
                        ∃! l : ℂ, eqMap F₁ (fun i w => opModSmul l (N s i w))) ∧
                      (∀ F₁, localHom F₁ → glue τ υ s F₁ → carries s F₁ → eqMap F₁ (N s))) ∧
                    (∀ F₁ : (D × MPt) → α → OpModSec → OpModSec,
                      (∀ s ∈ S, localHom (F₁ s) ∧ glue τ υ s (F₁ s)) →
                      AnalyticOnNhd ℂ (fun s => read o (anchor o) (F₁ s o opModGen0)) S →
                      ∃ l : (D × MPt) → ℂ, AnalyticOnNhd ℂ l S ∧
                        ∀ s ∈ S, eqMap (F₁ s) (fun i w => opModSmul (l s) (N s i w))) ∧
                    ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
                      ∀ d w, h4JointModuleFamilyV1 S X d w →
                      h4JointModuleFamilyV1 S X d (fun s => N s i (w s)) ∧
                      h4JointModuleFamilyV1 S X d (fun s => M s i (w s)) ∧
                      ∀ F₁ F : (D × MPt) → α → OpModSec → OpModSec,
                        (∀ s ∈ S, localHom (F₁ s) ∧ glue τ υ s (F₁ s) ∧ carries s (F₁ s) ∧
                          localHom (F s) ∧ ∀ d' w', opModIsAnalytic d' (W X) w' →
                            opModEqOn (W X) (F s i (F₁ s i w')) w') →
                        h4JointModuleFamilyV1 S X d (fun s => F₁ s i (w s)) ∧
                        h4JointModuleFamilyV1 S X d (fun s => F s i (w s)) ∧
                        ∀ r n, ∀ z ∈ S ×ˢ h3ConeDom X,
                          h5JetEq n z (fun p : (D × MPt) × H3ModPt => opModToH3Form d (F₁ p.1 i (w p.1)) r p.2.1 p.2.2)
                            (fun p => opModToH3Form d (N p.1 i (w p.1)) r p.2.1 p.2.2) ∧
                          h5JetEq n z (fun p : (D × MPt) × H3ModPt => opModToH3Form d (F p.1 i (w p.1)) r p.2.1 p.2.2)
                            (fun p => opModToH3Form d (M p.1 i (w p.1)) r p.2.1 p.2.2)) ∧
              ∀ {β : Type} [Fintype β]
                (S : Set (D × MPt)) (lab : β → F1ConeCoverIdx) (Z : β → Set F1QuadricPt)
                (V : β → Set H3ModQ) (r t : β → ℝ) (anchor : β → F1QuadricPt)
                (g₁ g₂ : (D × MPt) → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
                (u v : (D × MPt) → β → F1QuadricPt → ℂ)
                (ψ : (D × MPt) → β → F1ZSym → F1ZSym)
                (F G : (D × MPt) → β → OpModSec → OpModSec)
                (υ : (D × MPt) → β → β → OpModSec → OpModSec) (P : (D × MPt) → β → β → F1ZSym)
                (X Y : (D × MPt) → β → β → F1QuadricPt → Set H3ModQ)
                (σ : (D × MPt) → F1QuadricPt) (m : (D × MPt) → β) (x y : (D × MPt) → ℂ)
                (edge : β → β → J) (patch : β → β → Tile),
                let τ := fun s i j => (patch i j).2.2.2.2.2.2.2.2.2.1 s
                let U := fun i => f1SkyConeSet ∩ Z i
                let W := h1SymbolCone
                let p := fun i => h1RootOpMarkV1 (lab i)
                let read := fun i z (w : OpModSec) => opModPrincipal 0 w (p i z).1 (p i z).2
                let a := fun s i => read i (anchor i) (F s i opModGen0) * v s i (anchor i) / u s i (anchor i)
                let T := fun s i j w => h4GermStdModAct (P s i j) (υ s i j w)
                let semi := fun A B z l f H =>
                  h4IsOpModSemiOn (h3Tube A z l) (W A) (W B) h4GermStdModAct h4GermStdModAct f H
                let inv := fun A B (H K : OpModSec → OpModSec) =>
                  (∀ d w, opModIsAnalytic d (W A) w → opModEqOn (W A) (K (H w)) w) ∧
                  (∀ d w, opModIsAnalytic d (W B) w →
                    opModIsAnalytic d (W A) (K w) ∧ opModEqOn (W B) (H (K w)) w) ∧
                  (∀ d w w', opModIsAnalytic d (W B) w → opModIsAnalytic d (W B) w' →
                    opModEqOn (W B) w w' → opModEqOn (W A) (K w) (K w')) ∧
                  (∀ d c w, opModIsAnalytic d (W B) w →
                    opModEqOn (W A) (K (opModSmul c w)) (opModSmul c (K w)))
                let glue := fun s (testMod : β → OpModSec → OpModSec) =>
                  ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (X s i j z)) w →
                    opModEqOn (W (Y s i j z)) (testMod i (τ s i j w)) (T s i j (testMod j w))
                let localHom := fun s (testMod : β → OpModSec → OpModSec) =>
                  (∀ i, semi (V i) (V i) (r i) (t i) (ψ s i) (testMod i)) ∧
                  ∀ i j, ∀ z ∈ U i ∩ U j, read i z (testMod i (τ s i j opModGen0)) =
                    read i z (testMod i opModGen0) * read i z (τ s i j opModGen0)
                let carries := fun s (testMod : β → OpModSec → OpModSec) =>
                  let i := m s
                  read i (σ s) (testMod i (opModSmul (x s / u s i (σ s)) opModGen0)) = y s / v s i (σ s)
                let J := fun s a b z =>
                  let pt := p a z
                  value (left (edge a b)) (right (edge a b)) s ![pt.1.1,pt.1.2]
                (∀ a b, ∀ z ∈ U a ∩ U b,
                  (∃ r ∈ keep (edge a b), patch a b = atlas (edge a b) r) ∧
                  S ⊆ (patch a b).1 ∧ p a z ∈ W (patch a b).2.1) →
                g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
                (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
                  0 < r i ∧ 0 < t i ∧ ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (lab i) ∧ p i z ∈ W (V i)) →
                (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
                AnalyticOnNhd ℂ σ S → (∀ s ∈ S, σ s ∈ U (m s)) →
                (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, lab (m s') = lab (m s)) →
                g4IsWholeParamFrame S (fun s => lab (m s)) σ x →
                g4IsWholeParamFrame S (fun s => lab (m s)) σ y →
                (∀ i, AnalyticOnNhd ℂ (fun s => u s i (anchor i)) S ∧
                  AnalyticOnNhd ℂ (fun s => v s i (anchor i)) S ∧
                  h4JointModuleFamilyV1 S (V i) 0 (fun s => F s i opModGen0) ∧
                  (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                    h4JointModuleFamilyV1 S (V i) d (fun s => F s i (w s)) ∧
                    h4JointModuleFamilyV1 S (V i) d (fun s => G s i (w s)))) →
                (∀ s ∈ S, ∀ i,
                  semi (V i) (V i) (r i) (t i) (ψ s i) (F s i) ∧ inv (V i) (V i) (F s i) (G s i) ∧
                  (∀ l Q, f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) Q →
                    f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) (ψ s i Q)) ∧
                  (∀ z ∈ U i, u s i z ≠ 0 ∧ v s i z ≠ 0 ∧ read i z (F s i opModGen0) ≠ 0 ∧
                    read i z (F s i opModGen0) * v s i z = a s i * u s i z)) →
                (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
                  let A := X s i j z
                  let B := Y s i j z
                  let L := F s i ∘ τ s i j
                  let R := T s i j ∘ F s j
                  IsOpen A ∧ IsPreconnected A ∧ A ⊆ V j ∧ p j z ∈ W A ∧
                  IsOpen B ∧ B ⊆ V i ∧ p i z ∈ W B ∧
                  ∃ (b c e f : ℝ) (φ : F1ZSym → F1ZSym) (K : OpModSec → OpModSec),
                    0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < f ∧
                    semi A B b c φ L ∧ semi A B b c φ R ∧ inv A B L K ∧
                    f1ZIsAnalytic 0 (h3Tube B e f) (P s i j) ∧ f1FirstUnitClass (h3Tube B e f) (P s i j) ∧
                    (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) (F s j w)) ∧
                    (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W B) (υ s i j w)) ∧
                    (∀ d w w', opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) w' →
                      opModEqOn (W A) w w' → opModEqOn (W B) (υ s i j w) (υ s i j w')) ∧
                    (∀ d l w, opModIsAnalytic d (W A) w →
                      opModEqOn (W B) (υ s i j (opModSmul l w)) (opModSmul l (υ s i j w))) ∧
                    J s i j z * u s i z = g₁ s (lab i) (lab j) z * u s j z ∧
                    read i z (L opModGen0) =
                      read i z (F s i opModGen0) * read i z (τ s i j opModGen0) ∧
                    ∀ w, opModIsAnalytic 0 (W (V j)) w → read i z (υ s i j w) * v s i z =
                      g₂ s (lab i) (lab j) z * (read j z w * v s j z)) →
                (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j, read i z (τ s i j opModGen0) = J s i j z) ∧
                ∃ (b : (D × MPt) → F1ConeCoverIdx → ℂ) (k : (D × MPt) → ℂ),
                  let scale := fun s i => k s * b s (lab i) / a s i
                  let N := fun s i w => opModSmul (scale s i) (F s i w)
                  let M := fun s i w => opModSmul (scale s i)⁻¹ (G s i w)
                  g4IsRelConeLocalSystemIso S g₂ g₁ (fun s J _ => b s J) ∧
                  AnalyticOnNhd ℂ k S ∧ (∀ s ∈ S, k s ≠ 0) ∧
                  g4PreservesWholeFrame S (fun s => lab (m s)) σ y x (fun s J _ => k s * b s J) ∧
                  (∀ i, AnalyticOnNhd ℂ (fun s => a s i) S ∧ AnalyticOnNhd ℂ (fun s => scale s i) S ∧
                    (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                      h4JointModuleFamilyV1 S (V i) d (fun s => N s i (w s)) ∧
                      h4JointModuleFamilyV1 S (V i) d (fun s => M s i (w s)))) ∧
                  (∀ s ∈ S, (∀ i, scale s i ≠ 0 ∧
                    semi (V i) (V i) (r i) (t i) (ψ s i) (N s i) ∧
                    inv (V i) (V i) (N s i) (M s i) ∧
                    ∀ z ∈ U i, read i z (N s i opModGen0) * v s i z = k s * b s (lab i) * u s i z) ∧
                    localHom s (N s) ∧ glue s (N s) ∧ carries s (N s)) ∧
                  (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                    localHom s testMod → glue s testMod →
                    ∃! l : ℂ, ∀ i d w, opModIsAnalytic d (W (V i)) w →
                      opModEqOn (W (V i)) (testMod i w) (opModSmul l (N s i w))) ∧
                  (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                    localHom s testMod → glue s testMod → carries s testMod →
                    ∀ i d w, opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod i w) (N s i w)) ∧
                  (∀ testMod : (D × MPt) → β → OpModSec → OpModSec,
                    (∀ s ∈ S, localHom s (testMod s) ∧ glue s (testMod s)) →
                    (∀ i, AnalyticOnNhd ℂ (fun s => read i (anchor i) (testMod s i opModGen0)) S) →
                    ∃ l : (D × MPt) → ℂ, AnalyticOnNhd ℂ l S ∧ ∀ s ∈ S, ∀ i d w,
                      opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod s i w) (opModSmul (l s) (N s i w))) ∧
                  ∀ l : (D × MPt) → ℂ, (∀ s ∈ S, l s * b s (lab (m s)) * x s = y s) → EqOn l k S;
    -- Local readout for any supplied H.2 parent, including a moving physical comparison.
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        {ι κ : Type} (O_s : E → IndependentOperatorTuple ι)
        (h : E → CalibratedAffineHom ι κ) (i : ι) (j : κ)
        (Ω : Set E) (Vs Vt : Set H3ModQ) (rZ rTh RZ RTh : ℝ)
        (Ubig Urev : Set F1PhasePt)
        (phase_sInv phase_t phase_tInv phase_s physicalInv : E → F1PhasePt → F1PhasePt)
        (LsInv Lt LtInv Ls K KInv Kold KoldInv : E → F1ZSym → F1ZSym)
        (A AInv B BInv : E → OpModSec → OpModSec)
        (root : E → (ℂ × ℂ) × ℂ) (J : E → ℂ),
        let Us := h3Tube Vs rZ rTh
        let Ut := h3Tube Vt RZ RTh
        let Ws := h1SymbolCone Vs
        let Wt := h1SymbolCone Vt
        let Φ := fun μ p => phase_sInv μ (opCompPhaseMap (O_s μ) (h μ) i j (phase_t μ p))
        let ΦInv := fun μ p => phase_tInv μ (physicalInv μ (phase_s μ p))
        let k := fun μ P => Lt μ (K μ (LsInv μ P))
        let kInv := fun μ P => Ls μ (KInv μ (LtInv μ P))
        let φ := fun μ P => Lt μ (Kold μ (LsInv μ P))
        let φInv := fun μ P => Ls μ (KoldInv μ (LtInv μ P))
        IsOpen Ω → IsOpen Vs → IsPreconnected Vs → Vs.Nonempty → IsOpen Vt →
        0 < rZ → 0 < rTh → 0 < RZ → 0 < RTh →
        Urev ⊆ Us → Urev ⊆ f1ConicSector → Ut ⊆ Ubig →
        h4H2FamilyLiftOnV1 Ω Urev Ut Φ k →
        h4H2FamilyLiftOnV1 Ω Ubig Urev ΦInv kInv →
        (∀ μ ∈ Ω, f1IsSheafLocalOpMap Ubig Urev (kInv μ) (ΦInv μ)) →
        (∀ μ ∈ Ω, f1IsSheafLocalOpMap Us Ubig (φ μ) (Φ μ)) →
        (∀ μ ∈ Ω, ContinuousOn (Φ μ) Ubig ∧
          (∀ p ∈ Ubig, ∀ c : ℂ, c ≠ 0 →
            Φ μ (p.1, c • p.2) = ((Φ μ p).1, c • (Φ μ p).2)) ∧
          Set.MapsTo (Φ μ) Ubig Us ∧ Set.MapsTo (Φ μ) Ut Urev ∧
          Set.MapsTo (ΦInv μ) Urev Ubig ∧ (∀ p ∈ Urev, Φ μ (ΦInv μ p) = p)) →
        (∀ μ ∈ Ω, ∀ m Q, f1ZIsAnalytic m Ubig Q → f1ZEqOn Ut (k μ (kInv μ Q)) Q) →
        (∀ l : Fin 3, h2FamilyIsAnalytic 0 Ω Ubig (fun μ => φ μ (f1ZCoordY l))) →
        (∀ μ ∈ Ω, ∀ m Q, f1ZIsAnalytic m Ut Q → f1ZIsAnalytic m Us (φInv μ Q) ∧
          f1ZEqOn Ut (φ μ (φInv μ Q)) Q) →
        (∀ μ ∈ Ω, h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct (k μ) (A μ) ∧
          h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct (φ μ) (B μ) ∧
          (∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (AInv μ w) ∧
            opModEqOn Wt (A μ (AInv μ w)) w) ∧
          (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (BInv μ (B μ v)) v) ∧
          (∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (BInv μ w) ∧
            opModEqOn Wt (B μ (BInv μ w)) w) ∧
          (∀ d w w', opModIsAnalytic d Wt w → opModIsAnalytic d Wt w' →
            opModEqOn Wt w w' → opModEqOn Ws (BInv μ w) (BInv μ w')) ∧
          (∀ d (c : ℂ) w, opModIsAnalytic d Wt w →
            opModEqOn Ws (BInv μ (opModSmul c w)) (opModSmul c (BInv μ w))) ∧
          root μ ∈ Wt ∧ J μ ≠ 0 ∧
          opModPrincipal 0 (A μ opModGen0) (root μ).1 (root μ).2 = J μ ∧
          opModPrincipal 0 (B μ opModGen0) (root μ).1 (root μ).2 = J μ) →
        h4JointModuleFamilyV1 Ω Vt 0 (fun μ => A μ opModGen0) →
        (∀ (d : ℤ) (w : E → OpModSec), h4JointModuleFamilyV1 Ω Vt d w →
          h4JointModuleFamilyV1 Ω Vs d (fun μ => AInv μ (w μ))) →
        ∃ P : E → F1ZSym,
          h2FamilyIsAnalytic 0 Ω Ut P ∧
          h2FamilyIsAnalytic 0 Ω Ut (fun μ => f1ZAdjoint 0 (P μ)) ∧
          (∀ μ ∈ Ω, f1FirstUnitClass Ut (P μ) ∧
            f1ZEqOn Ut (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
            f1ZEqOn Ut (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne) ∧
          (∀ (d : ℤ) (v : E → OpModSec), h4JointModuleFamilyV1 Ω Vs d v →
            let u := fun μ => B μ (v μ)
            let w := fun μ => h4GermStdModAct (P μ) (A μ (v μ))
            h4JointModuleFamilyV1 Ω Vt d u ∧ h4JointModuleFamilyV1 Ω Vt d w ∧
            (∀ μ ∈ Ω, opModEqOn Wt (u μ) (w μ)) ∧
            (∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom Vt, h5JetEq n y
              (fun x : E × H3ModPt => opModToH3Form d (u x.1) r x.2.1 x.2.2)
              (fun x => opModToH3Form d (w x.1) r x.2.1 x.2.2)) ∧
            ∀ D : E → OpModSec → OpModSec,
              (∀ μ ∈ Ω, h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct (φ μ) (D μ) ∧
                opModPrincipal 0 (D μ opModGen0) (root μ).1 (root μ).2 = J μ) →
              h4JointModuleFamilyV1 Ω Vt d (fun μ => D μ (v μ)) ∧
              (∀ μ ∈ Ω, ∀ d' z, opModIsAnalytic d' Ws z → opModEqOn Wt (D μ z) (B μ z)) ∧
              ∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom Vt, h5JetEq n y
                (fun x : E × H3ModPt => opModToH3Form d (D x.1 (v x.1)) r x.2.1 x.2.2)
                (fun x => opModToH3Form d (u x.1) r x.2.1 x.2.2)) ∧
          ∀ (d : ℤ) (w : E → OpModSec), h4JointModuleFamilyV1 Ω Vt d w →
            let u := fun μ => BInv μ (w μ)
            let z := fun μ => AInv μ (h4GermStdModAct (f1ZAdjoint 0 (P μ)) (w μ))
            h4JointModuleFamilyV1 Ω Vs d u ∧ h4JointModuleFamilyV1 Ω Vs d z ∧
            (∀ μ ∈ Ω, opModEqOn Ws (u μ) (z μ)) ∧
            ∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom Vs, h5JetEq n y
              (fun x : E × H3ModPt => opModToH3Form d (u x.1) r x.2.1 x.2.2)
              (fun x => opModToH3Form d (z x.1) r x.2.1 x.2.2)) ∧
    (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
      (O : B → IndependentOperatorTuple ι) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
      H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh →
      K.Nonempty → IsCompact K → (∀ b ∈ K, (b,(0 : MPt)) ∈ V) →
      (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
      ∀ marks : Set B, (∀ b ∈ Ω, b ∈ marks → H3OriginAlgebraV4 (L b) (O b)) →
      Extension Ω K V L O marks) ∧
    (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      (s : RelativeContactSeed B ι) (A : H3InitialSimpleV4 s.central), A.Valid →
      ∀ Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
        (
          Q 0 = s.sky ∧
          (∀ᶠ ρ in 𝓝 (0 : B), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
            (s.c ρ) (fun x => Q (ρ,x))) ∧
          (∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V ∧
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
              let f := fun p : (B × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
              let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
              let derivFamily := fderiv ℂ (fun p : (B × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
              Function.Surjective d ∧ Function.Surjective derivFamily ∧
              Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
              Module.finrank ℂ (LinearMap.ker derivFamily.toLinearMap) = 1) ∧
          let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
          (∀ᶠ t in 𝓝 (0 : (B × MPt) × MPt),
            (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
              (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)) →
        Descent s Q ∧ Original s Q ∧
        ∀ (Ω : Set B) (L : B → ℂ) (C : B → CalibratedAffineTuple ι)
          (τ : ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
          (c : ι → ι → MPt → ℂ),
        IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
        (∀ b ∈ Ω, (C b).U = s.U b ∧ (C b).O = s.O b ∧ (C b).phi = s.phi b ∧
          (C b).alpha = s.alpha b ∧ (C b).c = s.c b ∧ (C b).Q = fun x => Q (b,x)) →
        (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (C b)) →
        (∀ i j, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => (C p.1).a i j p.2)
          {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
        (∀ i j, τ i j 0 = A.rootTrans i j) → (∀ i j, c i j 0 = A.baseCanonFactor i j) →
        let J := A.along (fun x => Q (0,x)) τ c
        let O₀ := { J with tau := (C 0).tau }
        opToCalibratedAffine O₀ = C 0 →
        h4ReindexPointV1 J (fun _ => 0) = A.central ∧ H3OriginAlgebraV4 (L 0) O₀ ∧
        (∃ O : B → IndependentOperatorTuple ι,
          O 0 = O₀ ∧ (∀ b, opToCalibratedAffine (O b) = C b)) ∧
        ∃ (K : Set B) (V : Set (B × MPt)) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
          K ∈ 𝓝 0 ∧ IsCompact K ∧ (∀ b ∈ K, (b,(0 : MPt)) ∈ V) ∧
          H1RelativeContactSkyCoordinatesV1 Ω V C Qh ∧
          ∀ O : B → IndependentOperatorTuple ι,
            O 0 = O₀ → (∀ b, opToCalibratedAffine (O b) = C b) →
            H3OriginAlgebraV4 (L 0) (O 0) ∧
            Extension Ω K V L O ({0} : Set B)) ∧
    ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      (s : RelativeContactSeed B ι) (Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
      (
        Q 0 = s.sky ∧
        (∀ᶠ ρ in 𝓝 (0 : B), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
          (s.c ρ) (fun x => Q (ρ,x))) ∧
        (∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V ∧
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
            let f := fun p : (B × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
            let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
            let derivFamily := fderiv ℂ (fun p : (B × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
            Function.Surjective d ∧ Function.Surjective derivFamily ∧
            Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
            Module.finrank ℂ (LinearMap.ker derivFamily.toLinearMap) = 1) ∧
        let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
        (∀ᶠ t in 𝓝 (0 : (B × MPt) × MPt),
          (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
            (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)) →
      ∀ (Ω : Set B) (L : B → ℂ) (S : B → RawCentralContactSeed ι)
        (A : ∀ b, H3InitialSimpleV4 (S b))
        (τ : B → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
        (c : B → ι → ι → MPt → ℂ) (lift : B → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
      IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
      (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
        (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
      (∀ b ∈ Ω, (A b).Valid ∧
        (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
        (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
      (∀ i j, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => (A p.1).u1Shift i j p.2)
        {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
      let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
      let O := fun b => { J b with tau := lift b }
      (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
      (∀ b ∈ Ω, h4ReindexPointV1 (J b) (fun _ => 0) = (A b).central ∧
        OpIsLocallyStandardModuleAtV2 (O b) 0 ∧
        H3OriginAlgebraV4 (L b) (O b) ∧
        (H3RootDataV4 (O b) → IsH3PointAlgebroidV4 (L b) (O b) ∧ HasH3PointTransportV4 (O b))) ∧
      ∃ (K : Set B) (V : Set (B × MPt)) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
        K ∈ 𝓝 0 ∧ IsCompact K ∧ (∀ b ∈ K, (b,(0 : MPt)) ∈ V) ∧
        H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh ∧
        Extension Ω K V L O univ

end ProjectiveTwistorEinsteinGerms.Cards
end
