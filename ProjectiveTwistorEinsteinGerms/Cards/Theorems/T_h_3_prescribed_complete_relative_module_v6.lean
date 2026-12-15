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

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix

/-- The complete relative module of H.3 for any prescribed relative incidence.
Only geometric regularity and separation of the four marked images are
used. The ten-dimensional auxiliary normalization is not imposed on the sky. -/
def T_h_3_prescribed_complete_relative_module_v6 : Prop :=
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
