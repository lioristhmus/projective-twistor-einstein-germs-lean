module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- The actual fixed edge with its graph-contraction evolution, including its
initial value on every compatible open conic restriction of the two evaluation
domains. The initial value uses the same fixed central-chart quantizations. -/
def T_h_4c2c_actual_sky_quantized_local_operator_path_v1_point_v4 : Prop :=
  ∀ (ι : Type) (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∃ W_sky : Set MPt, W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      ∀ x₀ ∈ W_sky, ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (i j : ι),
        AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i →
        AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) j →
        ∀ (R : ℝ), 0 < R →
        ∃ (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
          (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j)
          (U V X Y : Set F1PhasePt)
          (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
          (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y)
          (Ω : Set MPt) (Yj Xj Xi W : Set F1PhasePt)
          (Li Kj : ℂ → MPt → F1ZSym → F1ZSym),
          let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
          let g' := K.JInv ∘ g ∘ G.J
          let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
          let Φ := h4CentralContactLiftV1 g' c'
          let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
          let Φi := h4ContractionPhaseV1 G.contracted 1
          let Ψi := h4ContractionPhaseV1 G.contracted (-1)
          let Φj := h4ContractionPhaseV1 K.contracted 1
          let Ψj := h4ContractionPhaseV1 K.contracted (-1)
          let Bi := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
          let Bj := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
          let A := Metric.ball (0 : ℂ) R
          let p₀ := h4ReferenceSkyPhaseV1 0 1
          IsOpen Ω ∧ 0 ∈ Ω ∧
          (∀ D ∈ ({U,V,X,Y,Yj,Xj,Xi,W} : Set (Set F1PhasePt)), IsOpen D ∧ f1IsConic D ∧ D ⊆ f1ConicSector) ∧
          p₀ ∈ W ∩ Xi ∧ Φ p₀ ∈ Xj ∩ Yj ∧ W ⊆ U ∧ Xi ⊆ U ∧ Xj ⊆ V ∧ Yj ⊆ V ∧
          X ⊆ O.OOp i j ∧ Y ⊆ O.OOp j i ∧
          MapsTo Φ Xi Xj ∧ f1IsSheafLocalOpMap V U φ Φ ∧
          (∀ (D : Set ℂ) (m : ℤ) (P : ℂ → F1ZSym),
            f4FamilyIsAnalytic m D Xj P → f4FamilyIsAnalytic m D Xi (fun a => φ (P a))) ∧
          f4FamilyIsAnalytic 1 (A ×ˢ Ω) W (fun p : ℂ × MPt => Bi p.1 p.2) ∧
          f4FamilyIsAnalytic 1 (A ×ˢ Ω) Yj (fun p : ℂ × MPt => Bj p.1 p.2) ∧
          (∀ (D : Set (ℂ × MPt)) (m : ℤ) (P : ℂ × MPt → F1ZSym),
            f4FamilyIsAnalytic m D Xj P → f4FamilyIsAnalytic m D Xi (fun x => φ (P x))) ∧
          (∀ (m : ℤ) (P : ℂ × MPt → F1ZSym), f4FamilyIsAnalytic m (A ×ˢ Ω) Yj P →
            f4FamilyIsAnalytic m (A ×ˢ Ω) W (fun x : ℂ × MPt =>
              Li x.1 x.2 (φ (Kj x.1 x.2 (P x))))) ∧
          f4FamilyIsAnalytic 1 (A ×ˢ Ω) W (fun x : ℂ × MPt =>
            f1ZSub (Bi x.1 x.2) (Li x.1 x.2 (φ (Kj x.1 x.2 (Bj x.1 x.2))))) ∧
          (∀ a ∈ A, ∀ μ ∈ Ω,
            MapsTo (Φi a μ) W Xi ∧ MapsTo (Ψj a μ) Xj Yj ∧
            f1IsLocalOpMap Xi W (Li a μ) (fun f p => f (Φi a μ p)) ∧
            f1IsLocalOpMap Yj Xj (Kj a μ) (fun f p => f (Ψj a μ p))) ∧
          (∀ a ∈ A, ∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym),
            (f1ZIsAnalytic m Xi P →
              f1ZEqOn W (Li a μ P)
                (f4NormalTransportZ (fun s => Bi s μ) (fun s => Φi s μ) (fun s => Ψi s μ) m P a) ∧
              ∀ p ∈ W, ∀ d : ℤ, HasDerivAt (fun s => Li s μ P d p.1 p.2)
                (f1ZComm 1 m (Bi a μ) (Li a μ P) d p.1 p.2) a) ∧
            (f1ZIsAnalytic m Yj P →
              f1ZEqOn Xj (Kj a μ P)
                (f4NormalTransportZ (fun s => f1ZSmul (-1) (Bj (a-s) μ))
                  (f4RevPhi (fun s => Φj s μ) (fun s => Ψj s μ) a)
                  (f4RevPsi (fun s => Φj s μ) (fun s => Ψj s μ) a) m P a) ∧
              ∀ p ∈ Xj, ∀ d : ℤ, HasDerivAt (fun s => Kj s μ P d p.1 p.2)
                (-(Kj a μ (f1ZComm 1 m (Bj a μ) P) d p.1 p.2)) a)) ∧
          (∀ a ∈ A, ∀ μ ∈ Ω,
            let ψ := Li a μ ∘ φ ∘ Kj a μ
            f1IsLocalOpMap Yj W ψ (fun f p => f (Ψj a μ (Φ (Φi a μ p)))) ∧
            h3IsTangentSkewOp W (f1ZSub (Bi a μ) (ψ (Bj a μ))) ∧
            ∀ p ∈ W ∩ h3Lambda0Set,
              let x := x₀ + a • μ
              let q := h3BaseQ p
              let u := G.U (x,q)
              let y := G.point x u
              let q' := (K.point x u).2.1
              let t' := (c' y)⁻¹ * p.2 0
              q' ∈ K.VNew ∧ K.U (x,q') = u ∧ t' ≠ 0 ∧
              Ψj a μ (Φ (Φi a μ p)) = h4ReferenceSkyPhaseV1 q' t') ∧
          (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m Yj P →
            let ψ := fun a => Li a μ ∘ φ ∘ Kj a μ
            f4FamilyIsAnalytic m A W (fun a => ψ a P) ∧
            ∀ a ∈ A, ∀ p ∈ W, ∀ d : ℤ,
              HasDerivAt (fun s => ψ s P d p.1 p.2)
                (f1ZComm 1 m (f1ZSub (Bi a μ) (ψ a (Bj a μ))) (ψ a P) d p.1 p.2) a) ∧
          EqOn Φ (h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹) ∘
            f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ h4CentralContactLiftV1 G.J G.d) U ∧
          (∃ t : ℂ, t ≠ 0 ∧ Φ p₀ = h4ReferenceSkyPhaseV1 0 t) ∧
          (∀ μ ∈ Ω, ∀ (S T : Set F1PhasePt),
            IsOpen S → f1IsConic S → S ⊆ Xj ∩ Yj →
            IsOpen T → f1IsConic T → T ⊆ W ∩ Xi → MapsTo Φ T S →
            ∀ m P, f1ZIsAnalytic m S P →
              f1ZIsAnalytic m T (φ P) ∧ f1ZIsAnalytic m T (Li 0 μ (φ (Kj 0 μ P))) ∧
              f1ZEqOn T (Li 0 μ (φ (Kj 0 μ P))) (φ P)) ∧
          ∀ (N : Set F1PhasePt), IsOpen N → f1IsConic N → Φ p₀ ∈ N →
            ∃ (Ω' : Set MPt) (W' : Set F1PhasePt),
              IsOpen Ω' ∧ 0 ∈ Ω' ∧ Ω' ⊆ Ω ∧
              IsOpen W' ∧ f1IsConic W' ∧ p₀ ∈ W' ∧ W' ⊆ W ∧ MapsTo Φ W' N ∧
              (∀ a ∈ A, ∀ μ ∈ Ω',
                MapsTo (fun p => Ψj a μ (Φ (Φi a μ p))) W' N ∧
                f1IsLocalOpMap N W' (Li a μ ∘ φ ∘ Kj a μ)
                  (fun f p => f (Ψj a μ (Φ (Φi a μ p))))) ∧
              ∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m N P →
                let ψ := fun a => Li a μ ∘ φ ∘ Kj a μ
                f1ZIsAnalytic m W' (φ P) ∧ f1ZEqOn W' (ψ 0 P) (φ P) ∧
                f4FamilyIsAnalytic m A W' (fun a => ψ a P) ∧
                ∀ a ∈ A, ∀ p ∈ W', ∀ d : ℤ,
                  HasDerivAt (fun s => ψ s P d p.1 p.2)
                    (f1ZComm 1 m (f1ZSub (Bi a μ) (ψ a (Bj a μ))) (ψ a P) d p.1 p.2) a


end ProjectiveTwistorEinsteinGerms.Cards
