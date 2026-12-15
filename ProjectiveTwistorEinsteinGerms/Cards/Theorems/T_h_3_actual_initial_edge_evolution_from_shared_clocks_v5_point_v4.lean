module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The data of one actual fixed-edge evolution, with the analytic
coefficients of the same tangent generator and the guarded module edge retained. -/
def H3ActualInitialEdgeEvolutionAtV5AtPointV4 {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R : ℝ) (U V X Y Uc Vc : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y)
    (F : H3ActualChartClockV1 G R Uc) (KClock : H3ActualChartClockV1 K R Vc)
    (Θ₀ : Set MPt) (E₀ N : Set F1PhasePt) (A₀ : Set G1Q) (M MI : OpModSec → OpModSec) : Prop :=
    let A := Metric.ball (0 : ℂ) R
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
    let P := ajInv ∘ f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ ai
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    let Φi := h4ContractionPhaseV1 G.contracted 1
    let Ψj := h4ContractionPhaseV1 K.contracted (-1)
    let Γ := fun a μ p => Ψj a μ (P (Φi a μ p))
    let Bi := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
    let Bj := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
    let ψ := fun a μ => F.L a μ ∘ φ ∘ KClock.K a μ
    let Δ := fun a μ => f1ZSub (Bi a μ) (ψ a μ (Bj a μ))
    ∃ (Ω : Set MPt) (W : Set F1PhasePt),
      IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ Ω ⊆ Θ₀ ∧
      IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E₀ ∧ W ⊆ F.Tgt ∧ W ⊆ f1ConicSector ∧
      (∀ A', IsOpen A' → A' ⊆ A₀ →
        let Z := h1SymbolCone A'
        h4IsOpModSemiOn N Z Z h4GermStdModAct h4GermStdModAct φ M ∧
        (∀ d v, opModIsAnalytic d Z v →
          opModIsAnalytic d Z (M v) ∧ opModIsAnalytic d Z (MI v) ∧
          opModEqOn Z (MI (M v)) v ∧ opModEqOn Z (M (MI v)) v) ∧
        (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
          opModEqOn Z (M v) (M w) ∧ opModEqOn Z (MI v) (MI w))) ∧
      f4FamilyIsAnalytic 1 (A ×ˢ Ω) W (fun z : ℂ × MPt => Δ z.1 z.2) ∧
      (∀ μ ∈ Ω, ∀ m Q, f1ZIsAnalytic m N Q →
        f4FamilyIsAnalytic m A W (fun a => ψ a μ Q) ∧
        ∀ a ∈ A, ∀ p ∈ W, ∀ d : ℤ,
          HasDerivAt (fun s => ψ s μ Q d p.1 p.2)
            (f1ZComm 1 m (Δ a μ) (ψ a μ Q) d p.1 p.2) a) ∧
      f1IsLocalOpMap N W φ (fun f p => f (P p)) ∧
      (∀ μ ∈ Ω, ∀ m Q, f1ZIsAnalytic m N Q → f1ZEqOn W (ψ 0 μ Q) (φ Q)) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω, f1IsLocalOpMap N W (ψ a μ) (fun f p => f (Γ a μ p)) ∧
        h3IsTangentSkewOp W (Δ a μ)) ∧
      let h := fun a μ q => h3BaseQ (Γ a μ (h4ReferenceSkyPhaseV1 q 1))
      let k := fun a μ q => (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0
      ∃ (r : ℝ) (Ω' : Set MPt) (r₀ r₁ r₂ rB s₀ s₁ s₂ : ℝ)
        (χ η : ℂ → MPt → G1Q → G1Q) (lam J : ℂ → MPt → G1Q → ℂ),
        let D := Metric.ball (0 : ℂ) r
        let V₀ := Metric.ball (0 : G1Q) r₀
        let V₁ := Metric.ball (0 : G1Q) r₁
        let V₂ := Metric.ball (0 : G1Q) r₂
        let V_B := Metric.ball (0 : G1Q) rB
        let L₀ := Metric.ball (0 : G1Q) s₀
        let L₁ := Metric.ball (0 : G1Q) s₁
        let L₂ := Metric.ball (0 : G1Q) s₂
        let Z₀ := h1SymbolCone L₀
        let Z₁ := h1SymbolCone L₁
        let Z₂ := h1SymbolCone L₂
        let S := fun μ a m => g2TangentEvol (fun t => Δ t μ)
          (fun t => χ t μ) (fun t => η t μ) (fun t => lam t μ) (fun t => J t μ) m a
        let SInv := fun μ a m => g2TangentEvolInv (fun t => Δ t μ)
          (fun t => χ t μ) (fun t => η t μ) (fun t => lam t μ) (fun t => J t μ) a m
        1 < r ∧ r < R ∧ IsOpen Ω' ∧ 0 ∈ Ω' ∧ Ω' ⊆ Ω ∧
        0 < r₀ ∧ r₀ < r₁ ∧ r₁ < r₂ ∧ r₂ < rB ∧
        0 < s₀ ∧ s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < r₀ ∧
        g1Tube V_B rB rB ⊆ W ∧ V_B ⊆ A₀ ∧
        (∀ i : Fin 2,
          AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => χ x.1.1 x.1.2 x.2 i) ((D ×ˢ Ω') ×ˢ V_B) ∧
          AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => η x.1.1 x.1.2 x.2 i) ((D ×ˢ Ω') ×ˢ V_B)) ∧
        AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => lam x.1.1 x.1.2 x.2) ((D ×ˢ Ω') ×ˢ V_B) ∧
        AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => J x.1.1 x.1.2 x.2) ((D ×ˢ Ω') ×ˢ V_B) ∧
        (∀ μ ∈ Ω', g2IsTangentConeFlow D V₀ V₁ V₂ V_B (fun a => Δ a μ)
          (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ)) ∧
        (∀ μ ∈ Ω', g2IsTangentConeFlow D L₀ L₁ L₂ V_B (fun a => Δ a μ)
          (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ)) ∧
        (∀ a ∈ D, ∀ μ ∈ Ω', MapsTo (χ a μ) L₂ V₀) ∧
        (∀ a ∈ D, ∀ μ ∈ Ω', ∀ q ∈ V_B,
          let z := x + a • μ
          χ a μ q = h a μ q ∧ h 0 μ q = q ∧
          χ a μ q = (K.point z (G.U (z,q))).2.1 ∧
          z ∈ G.W ∧ z ∈ K.W ∧ q ∈ G.VNew ∧ G.U (z,q) ∈ K.VOld ∧ k a μ q ≠ 0 ∧
          η a μ q = (G.point z (K.U (z,q))).2.1 ∧
          lam a μ q = k a μ q / k 0 μ (χ a μ q) ∧
          ∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
            h4ReferenceSkyPhaseV1 (χ a μ q) (k a μ q * t)) ∧
        ∃ E EI : MPt → ℂ → OpModSec → OpModSec,
          let τ := fun μ a => E μ a ∘ M
          let τInv := fun μ a => MI ∘ EI μ a
          (∀ μ ∈ Ω', ∀ a ∈ D, ∀ d v, opModIsAnalytic d Z₂ v →
            opModIsAnalytic d Z₁ (τ μ a v) ∧ opModIsAnalytic d Z₁ (τInv μ a v) ∧
            opModEqOn Z₁ (τ μ a v) (opModOfH3Form d (S μ a (opModToH3Form d (M v)))) ∧
            opModEqOn Z₁ (τInv μ a v) (MI (opModOfH3Form d (SInv μ a (opModToH3Form d v)))) ∧
            opModEqOn Z₀ (τInv μ a (τ μ a v)) v ∧ opModEqOn Z₀ (τ μ a (τInv μ a v)) v) ∧
          (∀ μ ∈ Ω', ∀ d v, opModIsAnalytic d Z₂ v → opModEqOn Z₁ (τ μ 0 v) (M v)) ∧
          (∀ μ ∈ Ω', ∀ a ∈ D, ∀ d v, opModIsAnalytic d Z₂ v →
            ∀ qt ∈ g1ConeDom L₁, τ μ a v d (qt.1 0,qt.1 1) qt.2 =
              J a μ qt.1 * (M v) d (χ a μ qt.1 0,χ a μ qt.1 1) (lam a μ qt.1 * qt.2)) ∧
          (∀ μ ∈ Ω', ∀ a ∈ D,
            h4IsOpModSemiOn N Z₂ Z₁ h4GermStdModAct h4GermStdModAct (ψ a μ) (τ μ a)) ∧
          (∀ μ ∈ Ω', ∀ a ∈ D,
            (let Guard := fun (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
              (φ : F1ZSym → F1ZSym) (τ : ℤ → G1ModForm → G1ModForm) =>
              (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
                g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ d f) (τ d g)) ∧
              (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ d f)) ∧
              (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
                g1ModEqOn W_tgt (τ d (g1ModAdd f g)) (g1ModAdd (τ d f) (τ d g))) ∧
              (∀ d c f, g1ModIsAnalytic d W_src f →
                g1ModEqOn W_tgt (τ d (g1ModSmul c f)) (g1ModSmul c (τ d f))) ∧
              (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
                g1ModEqOn W_tgt (τ (m+d) (g1Act m P f)) (g1Act m (φ P) (τ d f)))
            Guard N (g1ConeDom L₂) (g1ConeDom L₁) (ψ a μ)
              (fun d f => S μ a (opModToH3Form d (M (opModOfH3Form d f)))))) ∧
          ∀ μ ∈ Ω', ∀ a ∈ D, ∀ m d P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z₂ v →
            opModIsAnalytic (m+d) Z₂ (h4GermStdModAct P v) ∧
            opModIsAnalytic (m+d) Z₁ (h4GermStdModAct (ψ a μ P) (τ μ a v)) ∧
            opModEqOn Z₁ (τ μ a (h4GermStdModAct P v))
              (h4GermStdModAct (ψ a μ P) (τ μ a v))


/-- Evolve the supplied central module edge using the exact operator path
from the same specified graph clocks. Both angular buffers use one flow. -/
def T_h_3_actual_initial_edge_evolution_from_shared_clocks_v5_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R : ℝ) (U V X Y Uc Vc : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y)
    (F : H3ActualChartClockV1 G R Uc) (KClock : H3ActualChartClockV1 K R Vc)
    (Θ₀ : Set MPt) (E₀ N : Set F1PhasePt) (A₀ : Set G1Q) (M MI : OpModSec → OpModSec),
    let _A := Metric.ball (0 : ℂ) R
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
    let P := ajInv ∘ f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ ai
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    let Φi := h4ContractionPhaseV1 G.contracted 1
    let Ψj := h4ContractionPhaseV1 K.contracted (-1)
    let _Γ := fun a μ p => Ψj a μ (P (Φi a μ p))
    let Bi := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
    let Bj := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
    let ψ := fun a μ => F.L a μ ∘ φ ∘ KClock.K a μ
    let _Δ := fun a μ => f1ZSub (Bi a μ) (ψ a μ (Bj a μ))
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    1 < R → Uc ⊆ U → Vc ⊆ V → U ⊆ f1ConicSector → V ⊆ f1ConicSector →
    IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y → Y ⊆ O.UOp j →
    ContinuousOn ai U → ContinuousOn aiInv X → ContinuousOn ajInv Y →
    (∀ p ∈ KClock.Inv, h3BaseQ p ∈ K.VNew) →
    IsOpen Θ₀ → (0 : MPt) ∈ Θ₀ →
    IsOpen E₀ → f1IsConic E₀ → p₀ ∈ E₀ →
    IsOpen N → f1IsConic N → p₀ ∈ N → N ⊆ KClock.Inv →
    E₀ ⊆ N →
    (∀ q, h4ReferenceSkyPhaseV1 q 1 ∈ E₀ → q ∈ A₀) →
    (∀ A', IsOpen A' → A' ⊆ A₀ →
      let Z := h1SymbolCone A'
      h4IsOpModSemiOn N Z Z h4GermStdModAct h4GermStdModAct φ M ∧
      (∀ d v, opModIsAnalytic d Z v →
        opModIsAnalytic d Z (M v) ∧ opModIsAnalytic d Z (MI v) ∧
        opModEqOn Z (MI (M v)) v ∧ opModEqOn Z (M (MI v)) v) ∧
      (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
        opModEqOn Z (M v) (M w) ∧ opModEqOn Z (MI v) (MI w))) →
    H3ActualInitialEdgeEvolutionAtV5AtPointV4 G K R U V X Y Uc Vc Qi Qj F KClock Θ₀ E₀ N A₀ M MI

end ProjectiveTwistorEinsteinGerms.Cards
