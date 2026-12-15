module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_projective_parent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- The actual central inverse and its two operator round trips
through the specified clocks on buffered refinements. -/
def H3ThreeEvolvedClockInverseV2AtPointV4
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

/-- The data of one actual fixed-edge evolution, with the analytic
coefficients of the same tangent generator and the guarded module edge retained. -/
def H3ThreeEvolvedEdgeV2AtPointV4 {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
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

/-- One central triple and one set of clocks supplies the three actual
forward evolutions on prescribed source phase windows, the moving operator
associator, the true operator inverse of each comparison transported in
the same clocks, the nondegenerate chart-window/individual-straightening data,
and the calibrated shared physical-label root frames and cocycle. -/
def T_h_3_three_evolved_calibrated_edges_v2_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∃ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) ∧ IsOpen W₀ ∧
      ∀ x ∈ W₀, OpIsLocallyStandardModuleAtV2 O x → ∀ (Rcal : H3GeometricRootV4 O) (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι),
        x ∈ Rcal.base →
        (∀ a, (p1p1Coord β (O.modPatch (I a)) (u 0,u 1), (1 : ℂ)) ∈ O.modDom x (I a)) →
        (∀ a, AtlasInChart O.OY (O.Q x β.1 β.2 (u 0,u 1)) (I a)) →
        (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧
          (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
        ∀ R : ℝ, 1 < R →
        ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
          (U X U' X' Parent : Fin 3 → Set F1PhasePt)
          (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
          (Q' : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U' a) (X' a))
          (F FInv : Fin 3 → OpModSec → OpModSec)
          (clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a)) (Ω Z : Set MPt)
          (Vroot Vnew : Set H3ModQ) (frame : Fin 3 → MPt × H3ModQ → ℂ)
          (Astd : Set H3ModQ) (Cstd Dstd : Fin 3 → Set F1PhasePt),
          let p₀ := h4ReferenceSkyPhaseV1 0 1
          let A := Metric.ball (0 : ℂ) R
          let C := fun t μ => (clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
          let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
          let ψ := fun a b t μ => (clock a).L t μ ∘ φ a b ∘ (clock b).K t μ
          let M := fun a b => F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
          let Out := (clock 0).Tgt
          let In := (clock 2).Inv
          let angle := fun a (p : MPt × H3ModQ) => ((G a).point p.1 p.2).2.1
          let label := fun a (p : MPt × H3ModQ) => (p.1,(G a).U p)
          let oldAngle := fun a (p : MPt × H3ModQ) =>
            p1p1Coord β (O.modPatch (I a)) (((G a).U p) 0, ((G a).U p) 1)
          let χ := fun a b z q => angle b (label a (z,q))
          let root := fun a b (p : MPt × H3ModQ) =>
            O.rootTrans (I a) (I b) p.1 β.1 β.2 (p.2 0,p.2 1)
          let rawRoot := fun a b (p : MPt × H3ModQ) =>
            root a b p * frame b (p.1,angle b p) / frame a (p.1,angle a p)
          let rRoot := fun a b p => rawRoot a b (label a p)
          h3PointSkyDataV4 O x ∧ IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
          IsOpen Z ∧ x ∈ Z ∧ Z ⊆ Rcal.base ∧ IsOpen Vroot ∧ u ∈ Vroot ∧
          IsOpen Vnew ∧ (0 : H3ModQ) ∈ Vnew ∧
          (∀ a, AnalyticOnNhd ℂ (frame a) (Z ×ˢ Vnew) ∧
            (∀ p ∈ Z ×ˢ Vroot, angle a p ∈ Vnew) ∧
            ∀ p ∈ Z ×ˢ Vnew, frame a p ≠ 0 ∧
              frame a p ^ 2 * Rcal.squareCoord p.1 (I a) (oldAngle a p) *
                (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a (p.1, v), 1)) p.2).det = 1) ∧
          (∀ p ∈ Z ×ˢ Vroot, rawRoot 0 1 p * rawRoot 1 2 p = rawRoot 0 2 p) ∧
          (∀ a b, ∀ P : Set (MPt × H3ModQ), P ⊆ (G a).W ×ˢ (G a).VNew →
            MapsTo (label a) P (Z ×ˢ Vroot) → AnalyticOnNhd ℂ (rRoot a b) P) ∧
          (∀ a b (z : MPt) (q : H3ModQ),
            label a (z,q) ∈ Z ×ˢ Vroot →
            z ∈ (G a).W → z ∈ (G b).W → q ∈ (G a).VNew →
            (G a).U (z,q) ∈ (G b).VOld → χ a b z q ∈ (G b).VNew →
            rRoot a b (z,q) ≠ 0 ∧ (rRoot a b (z,q)) ^ 2 = (g2JacQ (χ a b z) q).det) ∧
          (∀ z, (z,u) ∈ Z ×ˢ Vroot →
            (∀ a, (G a).U (z,angle a (z,u)) = u) ∧
            (∀ a b, rRoot a b (z,angle a (z,u)) ≠ 0) ∧
            rRoot 0 1 (z,angle 0 (z,u)) * rRoot 1 2 (z,angle 1 (z,u)) =
              rRoot 0 2 (z,angle 0 (z,u))) ∧
          (∀ (H : Fin 3 → Set H3ModQ), (∀ a, IsOpen (H a) ∧ 0 ∈ H a) →
            ∀ R : ℝ, 0 < R →
            ∃ Ω' : Set MPt, IsOpen Ω' ∧ (0 : MPt) ∈ Ω' ∧
              ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ μ ∈ Ω',
                x + t • μ ∈ Z ∧ ∀ a, angle a (x + t • μ,u) ∈ H a) ∧
          (∀ a, (Q' a).k = (Q a).k ∧ (Q' a).kInv = (Q a).kInv ∧
            IsOpen (U' a) ∧ f1IsConic (U' a) ∧ U' a ⊆ f1ConicSector ∧ p₀ ∈ U' a ∧
            IsOpen (X' a) ∧ f1IsConic (X' a) ∧ X' a ⊆ O.UOp (I a) ∧ Parent a ⊆ U' a) ∧
          IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
          (∀ a, let χstd := fun q : H3ModQ =>
              let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
            let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
            IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U' a ∧
            IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X' a ∧
            OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
            h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q' a).k (F a) ∧
            h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q' a).kInv (FInv a) ∧
            (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧
            (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
          (∀ t ∈ A, ∀ μ ∈ Ω, f1ZIsAnalytic 0 Out (C t μ) ∧ f1FirstUnitClass Out (C t μ) ∧
            f1ZEqOn Out (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
            f1ZEqOn Out (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne) ∧
          (∀ Vin Vout : Set F1PhasePt, IsOpen Vin → f1IsConic Vin → p₀ ∈ Vin → Vin ⊆ In →
            IsOpen Vout → f1IsConic Vout → p₀ ∈ Vout →
            ∀ r : ℝ, 1 < r → r < R →
            ∃ (Θ : Set MPt) (W : Set F1PhasePt),
              IsOpen Θ ∧ (0 : MPt) ∈ Θ ∧ Θ ⊆ Ω ∧
              IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ Vout ∧ W ⊆ Out ∧
              ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m Vin P →
                f1ZEqOn W (ψ 0 1 t μ (ψ 1 2 t μ P))
                  (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
          (∀ a b : Fin 3, a < b →
            H3ThreeEvolvedClockInverseV2AtPointV4 (G a) (G b) R (U' a) (U' b) (X' a) (X' b)
              (Parent a) (Parent b) (Q' a) (Q' b) (clock a) (clock b)) ∧
          ∀ a b : Fin 3, a < b →
            ∃ MI : OpModSec → OpModSec,
              ∀ Eval N : Set F1PhasePt, IsOpen Eval → f1IsConic Eval → p₀ ∈ Eval →
                IsOpen N → f1IsConic N → p₀ ∈ N → N ⊆ (clock b).Inv →
                ∃ (E₀ : Set F1PhasePt) (A₀ : Set G1Q),
                  E₀ ⊆ Eval ∧ IsOpen A₀ ∧ (0 : G1Q) ∈ A₀ ∧
                  H3ThreeEvolvedEdgeV2AtPointV4 (G a) (G b) R (U' a) (U' b) (X' a) (X' b)
                    (Parent a) (Parent b) (Q' a) (Q' b) (clock a) (clock b) Ω E₀ N A₀ (M a b) MI

end ProjectiveTwistorEinsteinGerms.Cards
