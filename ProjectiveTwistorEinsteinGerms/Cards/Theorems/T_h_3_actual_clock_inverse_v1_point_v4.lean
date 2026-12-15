module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The actual central inverse and its two operator round trips
through the specified clocks on buffered refinements. -/
def H3ActualClockInverseAtV3AtPointV4
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (H : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R : ℝ) (U V X Y Uc Vc : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 H.J H.JInv H.d V Y)
    (F : H3ActualChartClockV1 G R Uc) (J : H3ActualChartClockV1 H R Vc) : Prop :=
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let ajInv := h4CentralContactLiftV1 H.JInv (fun y => (H.d (H.JInv y))⁻¹)
    let P := ajInv ∘ f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ ai
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    let g := H.JInv ∘ (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))) ∘ G.J
    let gi := G.JInv ∘ (fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))) ∘ H.J
    let c := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / H.d (g y)
    let Q := h4CentralContactLiftV1 gi (fun y => (c (gi y))⁻¹)
    let Φi := h4ContractionPhaseV1 G.contracted 1
    let Ψi := h4ContractionPhaseV1 G.contracted (-1)
    let Φj := h4ContractionPhaseV1 H.contracted 1
    let Ψj := h4ContractionPhaseV1 H.contracted (-1)
    let ψ := fun t μ => F.L t μ ∘ φ ∘ J.K t μ
    ∃ (S T : Set F1PhasePt) (φInv : F1ZSym → F1ZSym),
      let ψInv := fun t μ => J.L t μ ∘ φInv ∘ F.K t μ
      IsOpen S ∧ f1IsConic S ∧ p₀ ∈ S ∧ S ⊆ V ∧ IsOpen T ∧ f1IsConic T ∧ p₀ ∈ T ∧ T ⊆ U ∧
      ContinuousOn P T ∧ ContinuousOn Q S ∧
      (∀ p ∈ T, ∀ z : ℂ, z ≠ 0 → P (p.1,z • p.2) = ((P p).1,z • (P p).2)) ∧
      (∀ p ∈ S, ∀ z : ℂ, z ≠ 0 → Q (p.1,z • p.2) = ((Q p).1,z • (Q p).2)) ∧
      (∃ z ≠ 0, P p₀ = h4ReferenceSkyPhaseV1 0 z) ∧
      (∃ z ≠ 0, Q p₀ = h4ReferenceSkyPhaseV1 0 z) ∧
      LeftInvOn Q P T ∧ LeftInvOn P Q S ∧
      f1IsSheafLocalOpMap S T φ P ∧ f1IsSheafLocalOpMap T S φInv Q ∧
      (∀ B, IsOpen B → f1IsConic B → B ⊆ S → ∀ m Aop, f1ZIsAnalytic m B Aop →
        f1ZEqOn B (φInv (φ Aop)) Aop) ∧
      (∀ B, IsOpen B → f1IsConic B → B ⊆ T → ∀ m Aop, f1ZIsAnalytic m B Aop →
        f1ZEqOn B (φ (φInv Aop)) Aop) ∧
      let P' := h4CentralContactLiftV1 g c
      EqOn P' P T ∧ MapsTo P T S ∧ MapsTo Q S T ∧
      AnalyticOnNhd ℂ P' T ∧ AnalyticOnNhd ℂ Q S ∧ h1ChosenStraighteningLiouvilleV1 P' T ∧
      (∀ A B, IsOpen A → f1IsConic A → A ⊆ S →
        IsOpen B → f1IsConic B → B ⊆ T → MapsTo P' B A →
        ∀ D : Set ℂ, ∀ m R, h2FamilyIsAnalytic m D A R → h2FamilyIsAnalytic m D B (fun a => φ (R a))) ∧
      (∀ A B, IsOpen A → f1IsConic A → A ⊆ S →
        IsOpen B → f1IsConic B → B ⊆ T → MapsTo Q A B →
        ∀ D : Set ℂ, ∀ m R, h2FamilyIsAnalytic m D B R → h2FamilyIsAnalytic m D A (fun a => φInv (R a))) ∧
      ∀ (N E : Set F1PhasePt), IsOpen N → f1IsConic N → p₀ ∈ N → N ⊆ J.Inv → N ⊆ S →
        IsOpen E → f1IsConic E → p₀ ∈ E →
        ∀ r : ℝ, 0 < r → r < R →
        ∃ (Ω : Set MPt) (W N₀ W₀ : Set F1PhasePt),
          IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
          IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E ∧ W ⊆ F.Inv ∧
          IsOpen N₀ ∧ f1IsConic N₀ ∧ p₀ ∈ N₀ ∧ N₀ ⊆ N ∧
          IsOpen W₀ ∧ f1IsConic W₀ ∧ p₀ ∈ W₀ ∧ W₀ ⊆ W ∧
          ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Ω,
            f1IsLocalOpMap N W (ψ t μ) (fun f p => f (Ψj t μ (P (Φi t μ p)))) ∧
            f1IsLocalOpMap W N₀ (ψInv t μ) (fun f p => f (Ψi t μ (Q (Φj t μ p)))) ∧
            f1IsLocalOpMap N₀ W₀ (ψ t μ) (fun f p => f (Ψj t μ (P (Φi t μ p)))) ∧
            (∀ m Aop, f1ZIsAnalytic m N Aop → f1ZEqOn N₀ (ψInv t μ (ψ t μ Aop)) Aop) ∧
            ∀ m Bop, f1ZIsAnalytic m W Bop → f1ZEqOn W₀ (ψ t μ (ψInv t μ Bop)) Bop

/-- Obtain the actual central operator inverse from the specified pair of
quantizations, then transport it with the supplied clocks on buffered refinements. -/
def T_h_3_actual_clock_inverse_v1_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (H : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R : ℝ) (U V X Y Uc Vc : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 H.J H.JInv H.d V Y)
    (F : H3ActualChartClockV1 G R Uc) (J : H3ActualChartClockV1 H R Vc),
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    let ajInv := h4CentralContactLiftV1 H.JInv (fun y => (H.d (H.JInv y))⁻¹)
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y → Y ⊆ O.UOp j →
    ContinuousOn aiInv X → ContinuousOn ajInv Y →
    IsOpen U → f1IsConic U → p₀ ∈ U → ContinuousOn ai U →
    IsOpen V → f1IsConic V → p₀ ∈ V →
    H3ActualClockInverseAtV3AtPointV4 G H R U V X Y Uc Vc Qi Qj F J

end ProjectiveTwistorEinsteinGerms.Cards
