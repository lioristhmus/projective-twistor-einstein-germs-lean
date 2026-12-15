module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Exact conjugation by the original associator carried through the same
three central quantizations and the same chart transports on a common
time and parameter neighborhood. -/
def T_h_3_actual_shared_moving_operator_associator_v4_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt},
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    ∀ (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
      (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
      (U X : Fin 3 → Set F1PhasePt)
      (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a)),
      let p₀ := h4ReferenceSkyPhaseV1 0 1
      let ai := fun a => h4CentralContactLiftV1 (G a).J (G a).d
      let aiInv := fun a => h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)
      (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ p₀ ∈ U a ∧
        IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧
        ContinuousOn (ai a) (U a) ∧ ContinuousOn (aiInv a) (X a)) →
      ∀ R : ℝ, 1 < R →
      ∃ (Ω : Set MPt) (Parent D Y : Fin 3 → Set F1PhasePt)
        (clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a)),
        let A := Metric.ball (0 : ℂ) R
        let oldEdge := fun a b => f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
        let P := fun a b => aiInv b ∘ oldEdge a b ∘ ai a
        let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
        let Φ := fun (a : Fin 3) => h4ContractionPhaseV1 (G a).contracted 1
        let Ψ := fun (a : Fin 3) => h4ContractionPhaseV1 (G a).contracted (-1)
        let C := fun t μ => (clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
        let ψ := fun (a b : Fin 3) t μ => (clock a).L t μ ∘ φ a b ∘ (clock b).K t μ
        let Out := (clock 0).Tgt
        let In := (clock 2).Inv
        IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
        (∀ a, Ω ⊆ (clock a).Ωclose ∧ Parent a ⊆ U a ∧
          IsOpen (D a) ∧ f1IsConic (D a) ∧ D a ⊆ X a ∧
          IsOpen (Y a) ∧ f1IsConic (Y a) ∧ Y a ⊆ X a ∧
          MapsTo (ai a) (clock a).Src (D a) ∧ MapsTo (aiInv a) (D a) (clock a).Src ∧
          MapsTo (ai a) (clock a).Eval (Y a) ∧ MapsTo (aiInv a) (Y a) (clock a).Eval) ∧
        (∀ a b, a < b → D a ⊆ O.OOp (I a) (I b) ∧ MapsTo (oldEdge a b) (D a) (Y b) ∧
          MapsTo (P a b) (clock a).Src (clock b).Eval ∧
          f1IsLocalOpMap (clock b).Eval (clock a).Src (φ a b) (fun f p => f (P a b p))) ∧
        (∀ t ∈ A, ∀ μ ∈ Ω,
          (∀ a b, a < b →
            f1IsLocalOpMap (clock b).Inv (clock a).Tgt (ψ a b t μ)
              (fun f p => f (Ψ b t μ (P a b (Φ a t μ p))))) ∧
          f1ZIsAnalytic 0 Out (C t μ) ∧ f1FirstUnitClass Out (C t μ) ∧
          f1ZEqOn Out (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
          f1ZEqOn Out (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
          ∀ m P, f1ZIsAnalytic m In P →
            f1ZEqOn Out (ψ 0 1 t μ (ψ 1 2 t μ P))
              (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
        ∀ Vin Vout : Set F1PhasePt, IsOpen Vin → f1IsConic Vin → p₀ ∈ Vin → Vin ⊆ In →
          IsOpen Vout → f1IsConic Vout → p₀ ∈ Vout →
          ∀ r : ℝ, 1 < r → r < R →
          ∃ (Θ : Set MPt) (W : Set F1PhasePt),
            IsOpen Θ ∧ (0 : MPt) ∈ Θ ∧ Θ ⊆ Ω ∧
            IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ Vout ∧ W ⊆ Out ∧
            ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m Vin P →
              f1ZEqOn W (ψ 0 1 t μ (ψ 1 2 t μ P))
                (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))


end ProjectiveTwistorEinsteinGerms.Cards
