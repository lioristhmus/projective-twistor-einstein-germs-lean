module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The fixed-algebroid moving edge, with its jointly analytic tangent generator and
its physical action on the reference Legendrian, uses the supplied chart clocks. -/
def T_h_3_actual_edge_from_shared_clocks_v3_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R : ℝ) (U V X Y Uc Vc : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y)
    (F : H3ActualChartClockV1 G R Uc) (J : H3ActualChartClockV1 K R Vc)
    (Θ₀ : Set MPt) (E₀ N : Set F1PhasePt),
    let A := Metric.ball (0 : ℂ) R
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let g' := K.JInv ∘ g ∘ G.J
    let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
    let P := ajInv ∘ f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ ai
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    let Φi := h4ContractionPhaseV1 G.contracted 1
    let Ψj := h4ContractionPhaseV1 K.contracted (-1)
    let Bi := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
    let Bj := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
    let ψ := fun a μ => F.L a μ ∘ φ ∘ J.K a μ
    let Δ := fun a μ => f1ZSub (Bi a μ) (ψ a μ (Bj a μ))
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    1 < R → Uc ⊆ U → Vc ⊆ V → U ⊆ f1ConicSector → V ⊆ f1ConicSector →
    IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y → Y ⊆ O.UOp j →
    ContinuousOn ai U → ContinuousOn aiInv X → ContinuousOn ajInv Y →
    (∀ p ∈ J.Inv, h3BaseQ p ∈ K.VNew) →
    IsOpen Θ₀ → (0 : MPt) ∈ Θ₀ →
    IsOpen E₀ → f1IsConic E₀ → p₀ ∈ E₀ →
    IsOpen N → f1IsConic N → p₀ ∈ N → N ⊆ J.Inv →
    ∃ (Θ : Set MPt) (W : Set F1PhasePt),
      IsOpen Θ ∧ (0 : MPt) ∈ Θ ∧ Θ ⊆ Θ₀ ∧
      IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E₀ ∧ W ⊆ F.Tgt ∧ W ⊆ f1ConicSector ∧
      (∀ m (Q : ℂ × MPt → F1ZSym), f4FamilyIsAnalytic m (A ×ˢ Θ) N Q →
        f4FamilyIsAnalytic m (A ×ˢ Θ) W (fun p => ψ p.1 p.2 (Q p))) ∧
      f4FamilyIsAnalytic 1 (A ×ˢ Θ) W (fun p : ℂ × MPt => Δ p.1 p.2) ∧
      (∀ μ ∈ Θ, ∀ m Q, f1ZIsAnalytic m N Q →
        f4FamilyIsAnalytic m A W (fun a => ψ a μ Q) ∧
        ∀ a ∈ A, ∀ p ∈ W, ∀ d : ℤ,
          HasDerivAt (fun s => ψ s μ Q d p.1 p.2)
            (f1ZComm 1 m (Δ a μ) (ψ a μ Q) d p.1 p.2) a) ∧
      (f1IsLocalOpMap N W φ (fun f p => f (P p))) ∧
      (∀ μ ∈ Θ, ∀ m Q, f1ZIsAnalytic m N Q → f1ZEqOn W (ψ 0 μ Q) (φ Q)) ∧
      ∀ a ∈ A, ∀ μ ∈ Θ,
        f1IsLocalOpMap N W (ψ a μ) (fun f p => f (Ψj a μ (P (Φi a μ p)))) ∧
        h3IsTangentSkewOp W (Δ a μ) ∧
        ∀ p ∈ W ∩ h3Lambda0Set,
          let z := x + a • μ
          let q := h3BaseQ p
          let w := G.U (z,q)
          let y := G.point z w
          let q' := (K.point z w).2.1
          let t' := (c' y)⁻¹ * p.2 0
          q' ∈ K.VNew ∧ K.U (z,q') = w ∧ t' ≠ 0 ∧
          Ψj a μ (P (Φi a μ p)) = h4ReferenceSkyPhaseV1 q' t'

end ProjectiveTwistorEinsteinGerms.Cards
