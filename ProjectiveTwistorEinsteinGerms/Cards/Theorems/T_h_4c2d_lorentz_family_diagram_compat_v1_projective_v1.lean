module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 / S3 Helper Card S3.5c: Complex & Real-Slice Conditioned Finite Diagram Compatibility and Simultaneous Derivative Bounds
(`T_h_4c2d_lorentz_family_diagram_compat_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`)
formalizing Leaf S3.5c of Audit Item S3:

1. Complex conditioned finite diagram `D` compatibility on `Ω_cov ⊆ a.base ×ˢ ball 0 Tin`:
   common positive buffers `(rCommon, uCommon, MCommon)`, unit reciprocals, path composition
   analyticity and buffer margins, and simultaneous order-`d` complex Fréchet derivative bounds
   `iteratedFDeriv ℂ` covering `L`, `D`, `gN`, `F_N`, `γ_N`, and `P_LT`;
2. Real-slice Lorentzian Einstein family `gR` (`AnalyticOnNhd ℝ`, `IsLorentzRealGerm`,
   `IsMarkedRealLorentzEinsteinGerm`, `IsComplexificationOf`), real-compatible conditioned
   diagram `D` accommodation (`realStepEval`, `realPathEval`), positive buffers
   `(rReal, uReal, MReal)`, and simultaneous order-`d` real Fréchet derivative bounds
   `iteratedFDeriv ℝ` covering `L.re`, `D`, `gR`, `F_N`, `γ_N`, and `P_LT`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.5c: complex conditioned finite diagram compatibility & simultaneous `ℂ`
order-`d` derivative bounds (Clause 2 of `IsLorentzRealFamilyJetsAndDiagramCompatV1`), and
real-slice Lorentzian Einstein family `gR` + real-compatible conditioned diagram `D` &
simultaneous `ℝ` order-`d` derivative bounds (Clause 2 of `IsRealSliceDiagramAndRealAnalyticCompatV1Projective`). -/
def T_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1 : Prop :=
  -- (1) Complex conditioned finite diagram D compatibility + simultaneous order-d ℂ derivative bounds
  (∀ {k : ℕ} {V E U C : Type} [Fintype V] [Fintype E] [Fintype U] [Fintype C]
      (a : GenerationInput k) (Tin : ℝ) (D : ConditionedDiagramData k V E U C)
      (L : GenerationParam k → ℂ → ℂ)
      (Ω_cov : Set (H1PassiveParameterV1 k))
      (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      IsOpen a.base →
      IsConditionedFiniteDiagram a Tin D →
      Ω_cov ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) Ω_cov →
      IsCurvedLorentzDualityFamilyV1 L Ω_cov r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT →
      ∃ (rCommon uCommon MCommon : ℝ),
        0 < rCommon ∧ 0 < uCommon ∧ 0 ≤ MCommon ∧
        rCommon ≤ ρ_N ∧ rCommon ≤ r_N ∧
        (∀ v : V,
          rCommon ≤ D.coordBuf v ∧ rCommon ≤ D.conicBuf v ∧
          (∀ z ∈ D.core v, Metric.closedBall z (rCommon / 2) ⊆ D.parent v) ∧
          (∀ z ∈ D.conicCore v, Metric.closedBall z (rCommon / 2) ⊆ D.conicParent v)) ∧
        (∀ e : E, D.mapBound e ≤ MCommon) ∧
        (∀ u : U,
          uCommon ≤ D.unitLower u ∧ D.unitUpper u ≤ MCommon ∧
          AnalyticOnNhd ℂ
            (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
              (D.unitVal u x.1.1 x.1.2 x.2)⁻¹)
            (Ω_cov ×ˢ D.parent (D.unitVertex u)) ∧
          ∀ p ∈ Ω_cov, ∀ z ∈ D.parent (D.unitVertex u),
            D.unitVal u p.1 p.2 z ≠ 0 ∧ ‖(D.unitVal u p.1 p.2 z)⁻¹‖ ≤ uCommon⁻¹) ∧
        (∀ c : C,
          rCommon ≤ D.compBuf c ∧
          AnalyticOnNhd ℂ
            (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.compStart c)) → ℂ) =>
              pathEval D x.1.1 x.1.2 (D.compPath c) x.2)
            (Ω_cov ×ˢ D.compDomain c) ∧
          ∀ p ∈ Ω_cov, ∀ z ∈ D.compDomain c,
            Metric.ball (pathEval D p.1 p.2 (D.compPath c) z) rCommon ⊆ D.parent (D.compEnd c) ∧
            Metric.closedBall (pathEval D p.1 p.2 (D.compPath c) z) (rCommon / 2) ⊆
              D.parent (D.compEnd c)) ∧
        (∀ (d : ℕ) (K_p : Set (H1PassiveParameterV1 k))
          (K_v : (v : V) → Set (Fin (D.dim v) → ℂ))
          (K_c : (c : C) → Set (Fin (D.dim (D.compStart c)) → ℂ)),
          IsCompact K_p → K_p ⊆ Ω_cov →
          (∀ v : V, IsCompact (K_v v) ∧ K_v v ⊆ D.parent v) →
          (∀ c : C, IsCompact (K_c c) ∧ K_c c ⊆ D.compDomain c) →
          ∃ Cd : ℝ, 0 ≤ Cd ∧
            ∀ j ≤ d, ∀ p ∈ K_p,
              ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k => L q.1 q.2) p‖ ≤ Cd ∧
              (∀ e : E,
                (∀ z ∈ K_v (D.src e),
                  ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.src e)) → ℂ) =>
                    D.edgeMap e x.1.1 x.1.2 x.2) (p, z)‖ ≤ Cd) ∧
                (∀ w ∈ K_v (D.tgt e),
                  ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.tgt e)) → ℂ) =>
                    D.edgeInv e x.1.1 x.1.2 x.2) (p, w)‖ ≤ Cd)) ∧
              (∀ c : C, ∀ z ∈ K_c c,
                ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.compStart c)) → ℂ) =>
                  pathEval D x.1.1 x.1.2 (D.compPath c) x.2) (p, z)‖ ≤ Cd) ∧
              (∀ x ∈ Metric.closedBall (0 : Point) (rCommon / 2), ∀ a b : Index,
                ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k × Point => gN q a b) (p, x)‖ ≤ Cd ∧
                ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k × Point => F_N q a b) (p, x)‖ ≤ Cd) ∧
              (∀ u ∈ Metric.closedBall (0 : Point) (r_N / 2) ×ˢ
                  (Metric.closedBall (0 : Point) (K_N / 2) ×ˢ Metric.closedBall (0 : ℂ) (Tm_N / 2)),
                ‖iteratedFDeriv ℂ j γ_N (p, u)‖ ≤ Cd ∧
                ∀ a b : Fin 4,
                  ‖iteratedFDeriv ℂ j
                    (fun q : H1PassiveParameterV1 k × (Point × Point × ℂ) => P_LT q a b) (p, u)‖ ≤ Cd))) ∧
  -- (2) Real-analytic Lorentzian Einstein family gR & real-compatible conditioned diagram D on common realU
  (∀ {k : ℕ} {V E U C : Type} [Fintype V] [Fintype E] [Fintype U] [Fintype C]
      (a : GenerationInput k) (Tin Rrad : ℝ) (D : ConditionedDiagramData k V E U C)
      (L : GenerationParam k → ℂ → ℂ)
      (realBase realRetained : Set (Fin k → ℝ))
      (Ω_cov : Set (H1PassiveParameterV1 k))
      (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      IsOpen a.base →
      IsRealCompatibleDiagram a Tin realBase D →
      IsCompact realRetained → realRetained ⊆ realBase → 0 ≤ Rrad → Rrad < Tin →
      realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad ⊆ h4OfRealParamV1 ⁻¹' Ω_cov →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) Ω_cov →
      IsCurvedLorentzDualityFamilyV1 L Ω_cov r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT →
      let realΩ_cov : Set ((Fin k → ℝ) × ℝ) := h4OfRealParamV1 ⁻¹' Ω_cov
      let gR : (Fin k → ℝ) → ℝ → RealMetricField :=
        fun s t => restrictToRealMetric (fun x : Point => gN (h4OfRealParamV1 (s, t), x))
      ∃ (realU : Set ((Fin k → ℝ) × ℝ)) (rReal uReal MReal : ℝ),
        IsOpen realU ∧
        realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad ⊆ realU ∧
        realU ⊆ realΩ_cov ∧
        (∀ st ∈ realU, st.1 ∈ realBase) ∧
        0 < rReal ∧ rReal ≤ ρ_N ∧ rReal ≤ r_N ∧ 0 < uReal ∧ 0 ≤ MReal ∧
        (∀ u ∈ Metric.ball (0 : RealPoint) rReal,
          PhysicalFrame.coordinatesToPoint (ofRealVec u) ∈ Metric.ball (0 : Point) ρ_N) ∧
        (∀ a b : Fin 4,
          AnalyticOnNhd ℝ (fun v : ((Fin k → ℝ) × ℝ) × RealPoint => gR v.1.1 v.1.2 v.2 a b)
            (realU ×ˢ Metric.ball (0 : RealPoint) rReal)) ∧
        (∀ st ∈ realU,
          let p : H1PassiveParameterV1 k := h4OfRealParamV1 st
          IsLorentzRealGerm (fun x : Point => gN (p, x)) ∧
          IsMarkedRealLorentzEinsteinGerm (L p.1 p.2).re (gR st.1 st.2) ∧
          IsComplexificationOf (fun x : Point => gN (p, x)) (gR st.1 st.2)) ∧
        (∀ e : E,
          D.mapBound e ≤ MReal ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
              realStepEval D x.1.1 x.1.2 (.fwd e) x.2)
            (realU ×ˢ realSliceSet (D.parent (D.src e))) ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
              realStepEval D x.1.1 x.1.2 (.bwd e) x.2)
            (realU ×ˢ realSliceSet (D.parent (D.tgt e))) ∧
          ∀ st ∈ realU,
            (∀ x ∈ realSliceSet (D.core (D.src e)),
              realStepEval D st.1 st.2 (.fwd e) x ∈ realSliceSet (D.parent (D.tgt e)) ∧
              realStepEval D st.1 st.2 (.bwd e) (realStepEval D st.1 st.2 (.fwd e) x) = x) ∧
            (∀ y ∈ realSliceSet (D.core (D.tgt e)),
              realStepEval D st.1 st.2 (.bwd e) y ∈ realSliceSet (D.parent (D.src e)) ∧
              realStepEval D st.1 st.2 (.fwd e) (realStepEval D st.1 st.2 (.bwd e) y) = y)) ∧
        (∀ u : U, uReal ≤ D.unitLower u ∧ D.unitUpper u ≤ MReal) ∧
        (∀ c : C,
          rReal ≤ D.compBuf c ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
              realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
            (realU ×ˢ realSliceSet (D.compDomain c)) ∧
          ∀ st ∈ realU, ∀ x ∈ realSliceSet (D.compDomain c),
            ofRealVec (realPathEval D st.1 st.2 (D.compPath c) x) =
              pathEval D (ofRealVec st.1) (st.2 : ℂ) (D.compPath c) (ofRealVec x) ∧
            Metric.ball (realPathEval D st.1 st.2 (D.compPath c) x) rReal ⊆
              realSliceSet (D.parent (D.compEnd c)) ∧
            Metric.closedBall (realPathEval D st.1 st.2 (D.compPath c) x) (rReal / 2) ⊆
              realSliceSet (D.parent (D.compEnd c))) ∧
        (∀ (d : ℕ) (K_v : (v : V) → Set (Fin (D.dim v) → ℝ))
          (K_c : (c : C) → Set (Fin (D.dim (D.compStart c)) → ℝ)),
          (∀ v : V, IsCompact (K_v v) ∧ K_v v ⊆ realSliceSet (D.parent v)) →
          (∀ c : C, IsCompact (K_c c) ∧ K_c c ⊆ realSliceSet (D.compDomain c)) →
          ∃ Cd : ℝ, 0 ≤ Cd ∧
            ∀ j ≤ d, ∀ st ∈ realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad,
              ‖iteratedFDeriv ℝ j (fun q : (Fin k → ℝ) × ℝ => (L (ofRealVec q.1) (q.2 : ℂ)).re) st‖ ≤ Cd ∧
              (∀ e : E,
                (∀ x ∈ K_v (D.src e),
                  ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
                    realStepEval D v.1.1 v.1.2 (.fwd e) v.2) (st, x)‖ ≤ Cd) ∧
                (∀ y ∈ K_v (D.tgt e),
                  ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
                    realStepEval D v.1.1 v.1.2 (.bwd e) v.2) (st, y)‖ ≤ Cd)) ∧
              (∀ c : C, ∀ x ∈ K_c c,
                ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
                  realPathEval D v.1.1 v.1.2 (D.compPath c) v.2) (st, x)‖ ≤ Cd) ∧
              (∀ x ∈ Metric.closedBall (0 : RealPoint) (rReal / 2), ∀ a b : Fin 4,
                ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × RealPoint =>
                  gR v.1.1 v.1.2 v.2 a b) (st, x)‖ ≤ Cd) ∧
              (∀ x ∈ Metric.closedBall (0 : Point) (rReal / 2), ∀ a b : Index,
                ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × Point =>
                  F_N (h4OfRealParamV1 v.1, v.2) a b) (st, x)‖ ≤ Cd) ∧
              (∀ u ∈ Metric.closedBall (0 : Point) (r_N / 2) ×ˢ
                  (Metric.closedBall (0 : Point) (K_N / 2) ×ˢ Metric.closedBall (0 : ℂ) (Tm_N / 2)),
                ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Point × Point × ℂ) =>
                  γ_N (h4OfRealParamV1 v.1, v.2)) (st, u)‖ ≤ Cd ∧
                ∀ a b : Fin 4,
                  ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Point × Point × ℂ) =>
                    P_LT (h4OfRealParamV1 v.1, v.2) a b) (st, u)‖ ≤ Cd)))

end ProjectiveTwistorEinsteinGerms.Cards

end
