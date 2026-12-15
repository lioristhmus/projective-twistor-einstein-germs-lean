module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- With both given central quantizations held fixed, the underlying exact
contact edge supplies a sheaf map and its finite-dimensional family bounds. -/
def T_h_3_given_quantized_edge_family_marked_ray_v1_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (U V X Y T S : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y),
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
    let Φold := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let Φ := ajInv ∘ Φold ∘ ai
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y → Y ⊆ O.UOp j →
    ContinuousOn aiInv X → ContinuousOn ajInv Y →
    IsOpen T → f1IsConic T → T ⊆ U → p₀ ∈ T → ContinuousOn ai T →
    IsOpen S → f1IsConic S → S ⊆ V → p₀ ∈ S →
    ∃ T' S' : Set F1PhasePt,
      IsOpen T' ∧ f1IsConic T' ∧ T' ⊆ T ∧ p₀ ∈ T' ∧
      IsOpen S' ∧ f1IsConic S' ∧ S' ⊆ S ∧ Φ p₀ ∈ S' ∧
      (let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
       let g' := K.JInv ∘ g ∘ G.J
       let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
       EqOn (h4CentralContactLiftV1 g' c') Φ T') ∧
      (∃ s : ℂ, s ≠ 0 ∧ Φ p₀ = h4ReferenceSkyPhaseV1 0 s) ∧
      ContinuousOn Φ T' ∧ f1IsSheafLocalOpMap S' T' φ Φ ∧
      ∀ (Xi Xj : Set F1PhasePt), IsOpen Xi → f1IsConic Xi → Xi ⊆ T' →
        IsOpen Xj → f1IsConic Xj → Xj ⊆ S' → MapsTo Φ Xi Xj →
        ∀ (D : Set (ℂ × MPt)) (m : ℤ) (P : ℂ × MPt → F1ZSym),
          f4FamilyIsAnalytic m D Xj P → f4FamilyIsAnalytic m D Xi (fun p => φ (P p))

end ProjectiveTwistorEinsteinGerms.Cards
