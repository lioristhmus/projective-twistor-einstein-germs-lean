module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_1_conditioned_diagram_v1

/-!
# Core Conditioned Finite Diagram Theorem (`T_2_1_diagram_core_v1`)

Unconditional core properties of Definition 2.1 conditioned finite diagrams
(the v1.1 manuscript, L168):

1. **Common positive buffers, unit margins, and joint holomorphy**: existence of uniform positive
   minima `rBuf > 0`, `uMin > 0`, and upper bound `MCommon ≥ 0` over the finite diagram, with
   jointly holomorphic unit reciprocals bounded by `uMin⁻¹` and jointly holomorphic finite path
   composites landing in their assigned parent domains with buffer `rBuf`.
2. **Finite Taylor jet compatibility**:
   - (2a) uniform bounds on all joint `iteratedFDeriv ℂ m` (`m ≤ d`) over arbitrary compact
     parameter-amplitude-coordinate sets `a.retained × closedBall 0 Tc × K` for `a.label`, maps,
     inverses, units, unit reciprocals, and specified finite composites;
   - (2b) 1D Taylor jet-ring (`JetAlgebra d = ℂ[t]/(t^{d+1})`) restriction functoriality: unit
     invertibility in `JetAlgebra d` with residue norm `≥ uMin`, two-sided jet inverse identities
     on `core`, strict order-`d` jet determination of every specified finite composite `pathEval`,
     and well-defined jet determination and residue matching of `a.label` (allowing
     `a.label (γp 0) = 0`, no inverse needed).
3. **Real-slice real-analytic compatibility**: for every open real parameter slice
   `ofRealVec '' realBase ⊆ a.base`, joint `AnalyticOnNhd ℝ` of all real-slice restrictions, and
   under `IsRealCompatibleDiagram`, real-valued `AnalyticOnNhd ℝ` composites `realPathEval`
   commuting with `ofRealVec`, preserving two-sided real inverses, and retaining the exact same
   uniform real buffer `rBuf > 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Amplitude
open scoped Topology

/-- Core common-buffer, finite-Taylor-jet, and real-slice theorem for Definition 2.1 conditioned
finite diagrams. -/
def T_2_1_diagram_core_v1 : Prop :=
  ∀ (k : ℕ) (a : GenerationInput k) (Tin : ℝ) (V E U C : Type)
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (D : ConditionedDiagramData k V E U C),
    IsGenerationInput a →
    IsConditionedFiniteDiagram a Tin D →
    let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    ∃ (rBuf uMin MCommon : ℝ),
      0 < rBuf ∧ 0 < uMin ∧ 0 ≤ MCommon ∧
      -- (1) Common minima/maxima, unit reciprocals, and joint holomorphy of finite composites
      (∀ v : V,
        rBuf ≤ D.coordBuf v ∧
        rBuf ≤ D.conicBuf v ∧
        (∀ z ∈ D.core v, Metric.closedBall z (rBuf / 2) ⊆ D.parent v) ∧
        (∀ z ∈ D.conicCore v, Metric.closedBall z (rBuf / 2) ⊆ D.conicParent v)) ∧
      (∀ e : E, D.mapBound e ≤ MCommon) ∧
      (∀ u : U,
        uMin ≤ D.unitLower u ∧
        D.unitUpper u ≤ MCommon ∧
        AnalyticOnNhd ℂ
          (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
            (D.unitVal u x.1.1 x.1.2 x.2)⁻¹)
          (Ω ×ˢ D.parent (D.unitVertex u)) ∧
        ∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) Tin, ∀ z ∈ D.parent (D.unitVertex u),
          D.unitVal u p ε z ≠ 0 ∧
          D.unitVal u p ε z * (D.unitVal u p ε z)⁻¹ = 1 ∧
          ‖(D.unitVal u p ε z)⁻¹‖ ≤ uMin⁻¹) ∧
      (∀ c : C,
        rBuf ≤ D.compBuf c ∧
        AnalyticOnNhd ℂ
          (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.compStart c)) → ℂ) =>
            pathEval D x.1.1 x.1.2 (D.compPath c) x.2)
          (Ω ×ˢ D.compDomain c) ∧
        ∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) Tin, ∀ z ∈ D.compDomain c,
          Metric.ball (pathEval D p ε (D.compPath c) z) rBuf ⊆ D.parent (D.compEnd c) ∧
          Metric.closedBall (pathEval D p ε (D.compPath c) z) (rBuf / 2) ⊆
            D.parent (D.compEnd c)) ∧
      -- (2a) Multivariate compact order-d derivative bounds (including a.label)
      (∀ (Tc : ℝ), 1 < Tc → Tc < Tin →
        ∀ (d : ℕ)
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
                      pathEval D x.1.1 x.1.2 (D.compPath c) x.2) ((p, ε), z)‖ ≤ Cd)) ∧
      -- (2b) 1D Taylor jet-ring (JetAlgebra d) restriction compatibility (including a.label)
      (∀ (d : ℕ) (γp : ℂ → GenerationParam k) (γε : ℂ → ℂ),
        AnalyticAt ℂ γp 0 → AnalyticAt ℂ γε 0 →
        γp 0 ∈ a.base → γε 0 ∈ Metric.ball (0 : ℂ) Tin →
        (∀ (u : U) (z : ℂ → Fin (D.dim (D.unitVertex u)) → ℂ),
          AnalyticAt ℂ z 0 → z 0 ∈ D.parent (D.unitVertex u) →
          jetTrunc d (fun t => D.unitVal u (γp t) (γε t) (z t)) *
            jetTrunc d (fun t => (D.unitVal u (γp t) (γε t) (z t))⁻¹) = 1 ∧
          uMin ≤ ‖residue d (jetTrunc d (fun t => D.unitVal u (γp t) (γε t) (z t)))‖) ∧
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
          residue d (jetTrunc d (fun t => a.label (γp t))) = a.label (γp 0))) ∧
      -- (3) Real-slice real-analytic compatibility
      (∀ (realBase : Set (Fin k → ℝ)),
        IsOpen realBase → ofRealVec '' realBase ⊆ a.base →
        let ΩR : Set ((Fin k → ℝ) × ℝ) := realBase ×ˢ Metric.ball (0 : ℝ) Tin
        (∀ e : E,
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
              D.edgeMap e (ofRealVec x.1.1) (x.1.2 : ℂ) (ofRealVec x.2))
            (ΩR ×ˢ realSliceSet (D.parent (D.src e))) ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
              D.edgeInv e (ofRealVec x.1.1) (x.1.2 : ℂ) (ofRealVec x.2))
            (ΩR ×ˢ realSliceSet (D.parent (D.tgt e)))) ∧
        (∀ u : U,
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.unitVertex u)) → ℝ) =>
              D.unitVal u (ofRealVec x.1.1) (x.1.2 : ℂ) (ofRealVec x.2))
            (ΩR ×ˢ realSliceSet (D.parent (D.unitVertex u))) ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.unitVertex u)) → ℝ) =>
              (D.unitVal u (ofRealVec x.1.1) (x.1.2 : ℂ) (ofRealVec x.2))⁻¹)
            (ΩR ×ˢ realSliceSet (D.parent (D.unitVertex u)))) ∧
        (∀ c : C,
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
              pathEval D (ofRealVec x.1.1) (x.1.2 : ℂ) (D.compPath c) (ofRealVec x.2))
            (ΩR ×ˢ realSliceSet (D.compDomain c))) ∧
        (IsRealCompatibleDiagram a Tin realBase D →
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
            AnalyticOnNhd ℝ
              (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
                realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
              (ΩR ×ˢ realSliceSet (D.compDomain c)) ∧
            ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
              ∀ x ∈ realSliceSet (D.compDomain c),
                ofRealVec (realPathEval D s t (D.compPath c) x) =
                  pathEval D (ofRealVec s) (t : ℂ) (D.compPath c) (ofRealVec x) ∧
                Metric.ball (realPathEval D s t (D.compPath c) x) rBuf ⊆
                  realSliceSet (D.parent (D.compEnd c)) ∧
                Metric.closedBall (realPathEval D s t (D.compPath c) x) (rBuf / 2) ⊆
                  realSliceSet (D.parent (D.compEnd c)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
