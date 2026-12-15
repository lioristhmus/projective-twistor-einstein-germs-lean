module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_1_conditioned_diagram_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

/-!
# Theorem 2.4 Pillar 4B Packaging Definitions (`D_2_4_pillar4b_family_defs_v1`)

Pure definition card packaging the Pillar 4B (Definition 2.1 conditioned finite diagrams, bounded
holomorphic families, finite Taylor jets, and Lorentz-real common real domains, manuscript L244–245)
propositions parameterized by a single fixed `P : GenerationPresentation`:
- `HasSinglePConditionedDiagramCommonDomain P` (`T_2_1_conditioned_diagram_common_domain_v1` at `P`)
- `HasSinglePLorentzRealFamilyCommonDomain P` (`T_2_1_lorentz_real_family_common_domain_v1` at `P`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open scoped Topology BigOperators

/-- Single-`P` Definition 2.1 conditioned finite diagram common-domain and finite Taylor jet package. -/
def HasSinglePConditionedDiagramCommonDomain (P : GenerationPresentation) : Prop :=
    HasSinglePFinitePrefixDetermination P ∧
    ∀ (k : ℕ) (a : GenerationInput k),
      IsGenerationInput a →
      ∃ (E_tr : Sec5ExecutionTranscript k)
        (F_norm : FiniteGenerationNormalization k),
        HasFamilyUniformSec5TranscriptV3 P a F_norm.nearby E_tr ∧
        HasFixedRuleSec5Transcript P a E_tr ∧
        HasNonCircularSec5TrialStages P a E_tr ∧
        IsFullFiniteSourceNormalizationV2 P a E_tr F_norm ∧
        HasFiniteSixComponentSectionProlongation P a E_tr F_norm ∧
        ∀ (Tc Tb Tin : ℝ),
          1 < Tc → Tc < Tb → Tb < Tin →
          ∀ (V E U C : Type) [Fintype V] [Fintype E] [Fintype U] [Fintype C]
            (D : ConditionedDiagramData k V E U C),
            IsConditionedFiniteDiagram a Tin D →
            let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball (0 : ℂ) Tin
            ∃ (W : CartanGenerationWitness k)
              (B : AnalyticGenerationNormalization k)
              (ℓ ℓMax K_opt Cc : ℝ)
              (r₀ M_rec : ℝ) (X_rec : GenerationParam k → Record r₀)
              (G_spin F_spin : GenerationParam k × Point → Matrix Index Index ℂ)
              (U_common : Set (GenerationParam k))
              (rCommon uCommon MCommon : ℝ),
              -- (1) Common open parameter neighborhood, common positive radius, unit margin, and bound
              IsOpen U_common ∧
              a.retained ⊆ U_common ∧
              U_common ⊆ a.base ∧
              U_common ⊆ F_norm.nearby ∧
              U_common ⊆ B.nearby ∧
              0 < rCommon ∧
              0 < uCommon ∧
              0 ≤ MCommon ∧
              rCommon ≤ W.radius ∧
              rCommon ≤ B.D.pointRadius ∧
              rCommon ≤ ℓ ∧
              uCommon ≤ (1 / 2 : ℝ) ∧
              -- (2) Unified §6 analytic witness, normalization, comparison & ε = 1 ray bridge on U_common
              IsProp61AnalyticWitness P a Tb Tin W ∧
              B.Tc = Tc ∧
              IsUniformAnalyticNormalization P a W B ℓ ℓMax K_opt Cc ∧
              FNCUniformFreshOpticsShrinkable P W B ℓMax K_opt ∧
              StoredTupleAgreementStrictV2 a F_norm B ∧
              HasSixComponentAnalyticComparison P a E_tr F_norm W B ∧
              (∀ p ∈ U_common, IsGeneratedRayAtOne a W B p ∧ HasAnalyticEinsteinScaleAtOne a W B p) ∧
              -- (3) Proposition 4.1 uniform normal spin-domain family on a.base × ball 0 rCommon
              0 < r₀ ∧ 0 ≤ M_rec ∧
              AnalyticOnNhd ℂ X_rec a.base ∧
              (∀ p ∈ a.base,
                ‖X_rec p‖ ≤ M_rec ∧
                scalarField (toFamily r₀ (X_rec p)) = a.label p ∧
                ∀ r : ℕ, freeFields (toFamily r₀ (X_rec p)) r =
                  (generationPlus (a.input p) r, generationMinus (a.input p) r)) ∧
              (∀ i j, AnalyticOnNhd ℂ (fun v => G_spin v i j) (a.base ×ˢ Metric.ball (0 : Point) rCommon)) ∧
              (∀ i j, AnalyticOnNhd ℂ (fun v => F_spin v i j) (a.base ×ˢ Metric.ball (0 : Point) rCommon)) ∧
              (∀ p ∈ a.base,
                IsMarkedEinsteinGerm (a.label p) (fun x => G_spin (p, x)) ∧
                IsMarkedNormalEinsteinOn (a.label p) (fun x => G_spin (p, x)) rCommon ∧
                IsRadialFrameOn (fun x => G_spin (p, x)) rCommon (fun x => F_spin (p, x)) ∧
                ∀ r : ℕ,
                  germPlusRecord (a.label p) (fun x => G_spin (p, x)) r =
                    generationPlus (a.input p) r ∧
                  germMinusRecord (a.label p) (fun x => G_spin (p, x)) r =
                    generationMinus (a.input p) r) ∧
              -- (4) Conditioned finite diagram simultaneously accommodated by (rCommon, uCommon, MCommon)
              (∀ v : V,
                rCommon ≤ D.coordBuf v ∧
                rCommon ≤ D.conicBuf v ∧
                (∀ z ∈ D.core v, Metric.closedBall z (rCommon / 2) ⊆ D.parent v) ∧
                (∀ z ∈ D.conicCore v, Metric.closedBall z (rCommon / 2) ⊆ D.conicParent v)) ∧
              (∀ e : E, D.mapBound e ≤ MCommon) ∧
              (∀ u : U,
                uCommon ≤ D.unitLower u ∧
                D.unitUpper u ≤ MCommon ∧
                AnalyticOnNhd ℂ
                  (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
                    (D.unitVal u x.1.1 x.1.2 x.2)⁻¹)
                  (Ω ×ˢ D.parent (D.unitVertex u)) ∧
                ∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) Tin, ∀ z ∈ D.parent (D.unitVertex u),
                  D.unitVal u p ε z ≠ 0 ∧
                  D.unitVal u p ε z * (D.unitVal u p ε z)⁻¹ = 1 ∧
                  ‖(D.unitVal u p ε z)⁻¹‖ ≤ uCommon⁻¹) ∧
              (∀ c : C,
                rCommon ≤ D.compBuf c ∧
                AnalyticOnNhd ℂ
                  (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.compStart c)) → ℂ) =>
                    pathEval D x.1.1 x.1.2 (D.compPath c) x.2)
                  (Ω ×ˢ D.compDomain c) ∧
                ∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) Tin, ∀ z ∈ D.compDomain c,
                  Metric.ball (pathEval D p ε (D.compPath c) z) rCommon ⊆ D.parent (D.compEnd c) ∧
                  Metric.closedBall (pathEval D p ε (D.compPath c) z) (rCommon / 2) ⊆
                    D.parent (D.compEnd c)) ∧
              -- (5) Theorem 3.1 common annular Čech normal form, residue family, and flat contour radius
              (IsBoundedGenerationInput a →
                ∃ (δ' ρ' δContour : ℝ)
                  (Up : GenerationParam k → (r : ℕ) → Spinor.FreePlus ℂ r)
                  (Um : GenerationParam k → (r : ℕ) → Spinor.FreeMinus ℂ r)
                  (aNP aSP aNM aSM : GenerationParam k → CechPt → ℂ),
                  0 < δ' ∧ 1 < ρ' ∧ 0 < δContour ∧ rCommon ≤ δContour ∧
                  IsResidueHoloPlusFamily k a.base Up ∧
                  IsResidueHoloMinusFamily k a.base Um ∧
                  DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => aNP q.1 q.2)
                    (a.base ×ˢ cechChartDomain δ' ρ') ∧
                  DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => aSP q.1 q.2)
                    (a.base ×ˢ cechChartDomain δ' ρ') ∧
                  DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => aNM q.1 q.2)
                    (a.base ×ˢ cechChartDomain δ' ρ') ∧
                  DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => aSM q.1 q.2)
                    (a.base ×ˢ cechChartDomain δ' ρ') ∧
                  (∀ p ∈ a.base,
                    (∀ q ∈ cechOverlapDomain δ' ρ',
                      HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up p)) n q)
                        ((a.input p).1.2.2 q - cechDiff 2 (aNP p) (aSP p) q) ∧
                      HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um p)) n q)
                        ((a.input p).2.2.2 q - cechDiff (-6) (aNM p) (aSM p) q)) ∧
                    (∀ (A : Fin 4 → Fin 2) (n : ℕ),
                      ContDiffOn ℂ n (fun x => residueFlatContourPlus (a.input p).1.2.2 x A)
                        (Metric.ball (0 : ResidueFlatPoint) δContour) ∧
                      ContDiffOn ℂ n (fun x => residueFlatContourMinus (a.input p).2.2.2 x A)
                        (Metric.ball (0 : ResidueFlatPoint) δContour)) ∧
                    (∀ r : ℕ, generationPlus (a.input p) r = Up p r ∧
                      generationMinus (a.input p) r = Um p r))) ∧
              -- (6) Finite Taylor jet compatibility: simultaneous order-d derivative bounds and JetAlgebra d
              (∀ (d : ℕ)
                (K : (v : V) → Set (Fin (D.dim v) → ℂ))
                (Kc : (c : C) → Set (Fin (D.dim (D.compStart c)) → ℂ)),
                (∀ v : V, IsCompact (K v) ∧ K v ⊆ D.parent v) →
                (∀ c : C, IsCompact (Kc c) ∧ Kc c ⊆ D.compDomain c) →
                ∃ Cd : ℝ, 0 ≤ Cd ∧
                  ∀ m ≤ d,
                    (∀ p ∈ a.retained, ‖iteratedFDeriv ℂ m a.label p‖ ≤ Cd) ∧
                    ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc,
                      (∀ e : E,
                        (∀ z ∈ K (D.src e),
                          ‖iteratedFDeriv ℂ m
                            (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.src e)) → ℂ) =>
                              D.edgeMap e x.1.1 x.1.2 x.2) ((p, ε), z)‖ ≤ Cd) ∧
                        (∀ w ∈ K (D.tgt e),
                          ‖iteratedFDeriv ℂ m
                            (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.tgt e)) → ℂ) =>
                              D.edgeInv e x.1.1 x.1.2 x.2) ((p, ε), w)‖ ≤ Cd)) ∧
                      (∀ u : U, ∀ z ∈ K (D.unitVertex u),
                        ‖iteratedFDeriv ℂ m
                          (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
                            D.unitVal u x.1.1 x.1.2 x.2) ((p, ε), z)‖ ≤ Cd ∧
                        ‖iteratedFDeriv ℂ m
                          (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
                            (D.unitVal u x.1.1 x.1.2 x.2)⁻¹) ((p, ε), z)‖ ≤ Cd) ∧
                      (∀ c : C, ∀ z ∈ Kc c,
                        ‖iteratedFDeriv ℂ m
                          (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.compStart c)) → ℂ) =>
                            pathEval D x.1.1 x.1.2 (D.compPath c) x.2) ((p, ε), z)‖ ≤ Cd) ∧
                      (∀ x ∈ Metric.ball (0 : Point) (rCommon / 2), ∀ i j : Index,
                        ‖iteratedFDeriv ℂ m (fun v : (GenerationParam k × ℂ) × Point =>
                          W.metric v.1.1 v.1.2 v.2 i j) ((p, ε), x)‖ ≤ Cd ∧
                        ‖iteratedFDeriv ℂ m (fun v : (GenerationParam k × ℂ) × Point =>
                          (W.metric v.1.1 v.1.2 v.2)⁻¹ i j) ((p, ε), x)‖ ≤ Cd ∧
                        ‖iteratedFDeriv ℂ m (fun v : (GenerationParam k × ℂ) × Point =>
                          W.frame v.1.1 v.1.2 v.2 i j) ((p, ε), x)‖ ≤ Cd ∧
                        ‖iteratedFDeriv ℂ m (fun v : (GenerationParam k × ℂ) × Point =>
                          (W.frame v.1.1 v.1.2 v.2)⁻¹ i j) ((p, ε), x)‖ ≤ Cd) ∧
                      (∀ u ∈ flowDom (W.chartRadius / 2) (W.velocityBound / 2) (W.timeRadius / 2),
                        ‖iteratedFDeriv ℂ m (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
                          W.geodesic v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2) ((p, ε), u)‖ ≤ Cd ∧
                        ∀ l n : Fin 6,
                          ‖iteratedFDeriv ℂ m (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
                            W.parallelTractor v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2 l n) ((p, ε), u)‖ ≤ Cd ∧
                          ‖iteratedFDeriv ℂ m (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
                            (W.parallelTractor v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2)⁻¹ l n) ((p, ε), u)‖ ≤
                              Cd)) ∧
              (∀ (d : ℕ) (γp : ℂ → GenerationParam k) (γε : ℂ → ℂ),
                AnalyticAt ℂ γp 0 → AnalyticAt ℂ γε 0 →
                γp 0 ∈ a.base → γε 0 ∈ Metric.ball (0 : ℂ) Tin →
                (∀ (u : U) (z : ℂ → Fin (D.dim (D.unitVertex u)) → ℂ),
                  AnalyticAt ℂ z 0 → z 0 ∈ D.parent (D.unitVertex u) →
                  jetTrunc d (fun t => D.unitVal u (γp t) (γε t) (z t)) *
                    jetTrunc d (fun t => (D.unitVal u (γp t) (γε t) (z t))⁻¹) = 1 ∧
                  uCommon ≤ ‖residue d (jetTrunc d (fun t => D.unitVal u (γp t) (γε t) (z t)))‖) ∧
                (∀ (e : E),
                  (∀ z : ℂ → Fin (D.dim (D.src e)) → ℂ,
                    AnalyticAt ℂ z 0 → (∀ᶠ t in 𝓝 (0 : ℂ), z t ∈ D.core (D.src e)) →
                    jetTruncVec d (fun t => D.edgeInv e (γp t) (γε t) (D.edgeMap e (γp t) (γε t) (z t))) =
                      jetTruncVec d z) ∧
                  (∀ w : ℂ → Fin (D.dim (D.tgt e)) → ℂ,
                    AnalyticAt ℂ w 0 → (∀ᶠ t in 𝓝 (0 : ℂ), w t ∈ D.core (D.tgt e)) →
                    jetTruncVec d (fun t => D.edgeMap e (γp t) (γε t) (D.edgeInv e (γp t) (γε t) (w t))) =
                      jetTruncVec d w)) ∧
                (∀ (c : C) (γp' : ℂ → GenerationParam k) (γε' : ℂ → ℂ)
                  (z z' : ℂ → Fin (D.dim (D.compStart c)) → ℂ),
                  AnalyticAt ℂ γp' 0 → AnalyticAt ℂ γε' 0 →
                  AnalyticAt ℂ z 0 → AnalyticAt ℂ z' 0 →
                  z 0 ∈ D.compDomain c →
                  jetTruncVec d γp = jetTruncVec d γp' →
                  jetTrunc d γε = jetTrunc d γε' →
                  jetTruncVec d z = jetTruncVec d z' →
                  jetTruncVec d (fun t => pathEval D (γp t) (γε t) (D.compPath c) (z t)) =
                    jetTruncVec d (fun t => pathEval D (γp' t) (γε' t) (D.compPath c) (z' t))) ∧
                (∀ γp' : ℂ → GenerationParam k,
                  AnalyticAt ℂ γp' 0 →
                  jetTruncVec d γp = jetTruncVec d γp' →
                  jetTrunc d (fun t => a.label (γp t)) = jetTrunc d (fun t => a.label (γp' t)) ∧
                  residue d (jetTrunc d (fun t => a.label (γp t))) = a.label (γp 0)))

/-- Universal and single-`P` Lorentz-real bounded real-analytic family common-domain package. -/
def HasSinglePLorentzRealFamilyCommonDomain (P : GenerationPresentation) : Prop :=
  -- Part 1: Universal over any CartanGenerationWitness W and real-compatible conditioned diagram D
  (∀ (P₀ : GenerationPresentation) (k : ℕ) (a : GenerationInput k)
    (realBase realRetained : Set (Fin k → ℝ)) (Tb Tin : ℝ)
    (W : CartanGenerationWitness k)
    (V E U C : Type) [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (D : ConditionedDiagramData k V E U C),
    1 < Tb → Tb < Tin →
    IsLorentzRealGenerationFamily a realBase realRetained →
    W.Tb = Tb → W.Tin = Tin →
    IsCartanGenerationWitness P₀ a W →
    IsRealCompatibleDiagram a Tin realBase D →
    let gR : (Fin k → ℝ) → ℝ → RealMetricField :=
      fun s t => restrictToRealMetric (W.metric (ofRealVec s) (t : ℂ))
    let ΩR : Set ((Fin k → ℝ) × ℝ) := realBase ×ˢ Metric.ball (0 : ℝ) Tin
    ∃ rReal : ℝ, 0 < rReal ∧ rReal ≤ W.radius ∧
      (∀ u ∈ Metric.ball (0 : RealPoint) rReal,
        PhysicalFrame.coordinatesToPoint (ofRealVec u) ∈ Metric.ball (0 : Point) W.radius) ∧
      (∀ i j : Fin 4,
        AnalyticOnNhd ℝ
          (fun v : (Fin k → ℝ) × ℝ × RealPoint => gR v.1 v.2.1 v.2.2 i j)
          (realBase ×ˢ (Metric.ball (0 : ℝ) Tin ×ˢ Metric.ball (0 : RealPoint) rReal))) ∧
      (∀ s ∈ realBase, ∀ t ∈ Metric.closedBall (0 : ℝ) Tb,
        IsLorentzRealGerm (W.metric (ofRealVec s) (t : ℂ)) ∧
        IsMarkedRealLorentzEinsteinGerm (t * (a.label (ofRealVec s)).re) (gR s t) ∧
        IsComplexificationOf (W.metric (ofRealVec s) (t : ℂ)) (gR s t)) ∧
      (∀ s ∈ realBase,
        IsLorentzRealGerm (W.metric (ofRealVec s) 1) ∧
        IsMarkedRealLorentzEinsteinGerm ((a.label (ofRealVec s)).re) (gR s 1) ∧
        IsComplexificationOf (W.metric (ofRealVec s) 1) (gR s 1) ∧
        (∀ (gR' : RealMetricField) (g' : MetricField) (δ₀ ρ₀ : ℝ),
          IsMarkedRealLorentzEinsteinGerm ((a.label (ofRealVec s)).re) gR' →
          IsComplexificationOf g' gR' →
          IsOriginalInput (germInput (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' δ₀ ρ₀) →
          OriginalInputEquiv
            (germInput (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' δ₀ ρ₀)
            (a.input (ofRealVec s)) →
          RealFixedMarkIsometric (gR s 1) gR' ∧ RealFixedMarkIsometric gR' (gR s 1))) ∧
      (∀ e : E,
        AnalyticOnNhd ℝ
          (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
            realStepEval D x.1.1 x.1.2 (.fwd e) x.2)
          (ΩR ×ˢ realSliceSet (D.parent (D.src e))) ∧
        AnalyticOnNhd ℝ
          (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
            realStepEval D x.1.1 x.1.2 (.bwd e) x.2)
          (ΩR ×ˢ realSliceSet (D.parent (D.tgt e))) ∧
        ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
          (∀ x ∈ realSliceSet (D.core (D.src e)),
            realStepEval D s t (.fwd e) x ∈ realSliceSet (D.parent (D.tgt e)) ∧
            realStepEval D s t (.bwd e) (realStepEval D s t (.fwd e) x) = x) ∧
          (∀ y ∈ realSliceSet (D.core (D.tgt e)),
            realStepEval D s t (.bwd e) y ∈ realSliceSet (D.parent (D.src e)) ∧
            realStepEval D s t (.fwd e) (realStepEval D s t (.bwd e) y) = y)) ∧
      (∀ c : C,
        rReal ≤ D.compBuf c ∧
        AnalyticOnNhd ℝ
          (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
            realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
          (ΩR ×ˢ realSliceSet (D.compDomain c)) ∧
        ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
          ∀ x ∈ realSliceSet (D.compDomain c),
            ofRealVec (realPathEval D s t (D.compPath c) x) =
              pathEval D (ofRealVec s) (t : ℂ) (D.compPath c) (ofRealVec x) ∧
            Metric.ball (realPathEval D s t (D.compPath c) x) rReal ⊆
              realSliceSet (D.parent (D.compEnd c)) ∧
            Metric.closedBall (realPathEval D s t (D.compPath c) x) (rReal / 2) ⊆
              realSliceSet (D.parent (D.compEnd c)))) ∧
  -- Part 2: Unified fixed-P real generation with ε = 1 generated ray and Prop 8.4 connection
  (
    ∀ (k : ℕ) (a : GenerationInput k) (realBase realRetained : Set (Fin k → ℝ))
      (Tc Tb Tin : ℝ)
      (V E U C : Type) [Fintype V] [Fintype E] [Fintype U] [Fintype C]
      (D : ConditionedDiagramData k V E U C),
      1 < Tc → Tc < Tb → Tb < Tin →
      IsLorentzRealGenerationFamily a realBase realRetained →
      IsRealCompatibleDiagram a Tin realBase D →
      ∃ (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
        (realU : Set (Fin k → ℝ)) (rReal : ℝ),
        let gR : (Fin k → ℝ) → ℝ → RealMetricField :=
          fun s t => restrictToRealMetric (W.metric (ofRealVec s) (t : ℂ))
        let ΩRU : Set ((Fin k → ℝ) × ℝ) := realU ×ˢ Metric.ball (0 : ℝ) Tin
        IsOpen realU ∧
        realRetained ⊆ realU ∧
        realU ⊆ realBase ∧
        ofRealVec '' realU ⊆ B.nearby ∧
        0 < rReal ∧
        rReal ≤ W.radius ∧
        rReal ≤ B.D.pointRadius ∧
        IsProp61AnalyticWitness P a Tb Tin W ∧
        B.Tc = Tc ∧
        (∀ i j : Fin 4,
          AnalyticOnNhd ℝ
            (fun v : (Fin k → ℝ) × ℝ × RealPoint => gR v.1 v.2.1 v.2.2 i j)
            (realU ×ˢ (Metric.ball (0 : ℝ) Tin ×ˢ Metric.ball (0 : RealPoint) rReal))) ∧
        (∀ s ∈ realU, ∀ t ∈ Metric.closedBall (0 : ℝ) Tb,
          IsLorentzRealGerm (W.metric (ofRealVec s) (t : ℂ)) ∧
          IsMarkedRealLorentzEinsteinGerm (t * (a.label (ofRealVec s)).re) (gR s t) ∧
          IsComplexificationOf (W.metric (ofRealVec s) (t : ℂ)) (gR s t)) ∧
        (∀ s ∈ realU,
          IsGeneratedRayAtOne a W B (ofRealVec s) ∧
          IsLorentzRealGerm (W.metric (ofRealVec s) 1) ∧
          IsMarkedRealLorentzEinsteinGerm ((a.label (ofRealVec s)).re) (gR s 1) ∧
          IsComplexificationOf (W.metric (ofRealVec s) 1) (gR s 1) ∧
          (∀ (gR' : RealMetricField) (g' : MetricField) (δ₀ ρ₀ : ℝ),
            IsMarkedRealLorentzEinsteinGerm ((a.label (ofRealVec s)).re) gR' →
            IsComplexificationOf g' gR' →
            IsOriginalInput (germInput (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' δ₀ ρ₀) →
            OriginalInputEquiv
              (germInput (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' δ₀ ρ₀)
              (a.input (ofRealVec s)) →
            RealFixedMarkIsometric (gR s 1) gR' ∧ RealFixedMarkIsometric gR' (gR s 1)) ∧
          ∃ (gR_gen : RealMetricField) (g_gen : MetricField) (ρ_gen : ℝ),
            IsMarkedRealLorentzEinsteinGerm ((a.label (ofRealVec s)).re) gR_gen ∧
            IsMarkedNormalEinsteinOn (((a.label (ofRealVec s)).re : ℝ) : ℂ) g_gen ρ_gen ∧
            IsComplexificationOf g_gen gR_gen ∧
            (∃ δ₀ ρ₀ : ℝ,
              IsOriginalInput (germInput (((a.label (ofRealVec s)).re : ℝ) : ℂ) g_gen δ₀ ρ₀) ∧
              OriginalInputEquiv
                (germInput (((a.label (ofRealVec s)).re : ℝ) : ℂ) g_gen δ₀ ρ₀)
                (a.input (ofRealVec s))) ∧
            RealFixedMarkIsometric (gR s 1) gR_gen ∧
            RealFixedMarkIsometric gR_gen (gR s 1)) ∧
        (∀ e : E,
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
              realStepEval D x.1.1 x.1.2 (.fwd e) x.2)
            (ΩRU ×ˢ realSliceSet (D.parent (D.src e))) ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
              realStepEval D x.1.1 x.1.2 (.bwd e) x.2)
            (ΩRU ×ˢ realSliceSet (D.parent (D.tgt e))) ∧
          ∀ s ∈ realU, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
            (∀ x ∈ realSliceSet (D.core (D.src e)),
              realStepEval D s t (.fwd e) x ∈ realSliceSet (D.parent (D.tgt e)) ∧
              realStepEval D s t (.bwd e) (realStepEval D s t (.fwd e) x) = x) ∧
            (∀ y ∈ realSliceSet (D.core (D.tgt e)),
              realStepEval D s t (.bwd e) y ∈ realSliceSet (D.parent (D.src e)) ∧
              realStepEval D s t (.fwd e) (realStepEval D s t (.bwd e) y) = y)) ∧
        (∀ c : C,
          rReal ≤ D.compBuf c ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
              realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
            (ΩRU ×ˢ realSliceSet (D.compDomain c)) ∧
          ∀ s ∈ realU, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
            ∀ x ∈ realSliceSet (D.compDomain c),
              ofRealVec (realPathEval D s t (D.compPath c) x) =
                pathEval D (ofRealVec s) (t : ℂ) (D.compPath c) (ofRealVec x) ∧
              Metric.ball (realPathEval D s t (D.compPath c) x) rReal ⊆
                realSliceSet (D.parent (D.compEnd c)) ∧
              Metric.closedBall (realPathEval D s t (D.compPath c) x) (rReal / 2) ⊆
                realSliceSet (D.parent (D.compEnd c))))

end ProjectiveTwistorEinsteinGerms.Cards

end
