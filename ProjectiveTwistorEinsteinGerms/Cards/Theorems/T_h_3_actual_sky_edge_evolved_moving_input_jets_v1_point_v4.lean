module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_prepared_h2_generators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- For one fixed actual operator object and chosen straightening, the forward
edge from the original central intertwiner acts jointly holomorphically on
moving analytic input sections on a common source angular parent. The central
map itself preserves this analyticity and the uniform drop bounds on the
retained input cone. The evolved family has one factorial bound on each compact
product, and its actual coefficient germs have the jets of the same evolution. -/
def T_h_3_actual_sky_edge_evolved_moving_input_jets_v1_point_v4 : Prop :=
  ∀ (ι : Type) (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∃ W_sky : Set MPt, W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      ∀ x₀ ∈ W_sky, OpIsLocallyStandardModuleAtV2 O x₀ → ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (i j : ι),
        AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i →
        AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) j →
        ∀ (R : ℝ), 1 < R →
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
          let Ψj := h4ContractionPhaseV1 K.contracted (-1)
          let Bi := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
          let Bj := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
          let D := Metric.ball (0 : ℂ) R
          let p₀ := h4ReferenceSkyPhaseV1 0 1
          let ψ := fun a μ => Li a μ ∘ φ ∘ Kj a μ
          let B := fun a μ => f1ZSub (Bi a μ) (ψ a μ (Bj a μ))
          IsOpen Ω ∧ 0 ∈ Ω ∧
          (∀ D' ∈ ({U,V,X,Y,Yj,Xj,Xi,W} : Set (Set F1PhasePt)),
            IsOpen D' ∧ f1IsConic D' ∧ D' ⊆ f1ConicSector) ∧
          p₀ ∈ W ∩ Xi ∧ Φ p₀ ∈ Xj ∩ Yj ∧
          f4FamilyIsAnalytic 1 (D ×ˢ Ω) W (fun x : ℂ × MPt => B x.1 x.2) ∧
          (∀ a ∈ D, ∀ μ ∈ Ω,
            f1IsLocalOpMap Yj W (ψ a μ) (fun f p => f (Ψj a μ (Φ (Φi a μ p)))) ∧
            h3IsTangentSkewOp W (B a μ) ∧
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
            f4FamilyIsAnalytic m D W (fun a => ψ a P) ∧
            ∀ a ∈ D, ∀ p ∈ W, ∀ d : ℤ,
              HasDerivAt (fun s => ψ s P d p.1 p.2)
                (f1ZComm 1 m (f1ZSub (Bi a μ) (ψ a (Bj a μ))) (ψ a P) d p.1 p.2) a) ∧
          EqOn Φ (h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹) ∘
            f1ContactSymplect (O.phiY i j) (O.cY i j) ∘ h4CentralContactLiftV1 G.J G.d) U ∧
          (∃ t : ℂ, t ≠ 0 ∧ Φ p₀ = h4ReferenceSkyPhaseV1 0 t) ∧
              (((b₁,b₂).1 ≠ (O.modPatch i).1 → u₀ 0 ≠ 0) → ((b₁,b₂).2 ≠ (O.modPatch i).2 → u₀ 1 ≠ 0) →
              ((b₁,b₂).1 ≠ (O.modPatch j).1 → u₀ 0 ≠ 0) → ((b₁,b₂).2 ≠ (O.modPatch j).2 → u₀ 1 ≠ 0) →
              let gOld := f1ContactSymplect (O.phiY i j) (O.cY i j)
              let gInv := f1ContactSymplect (O.phiY j i) (O.cY j i)
              let χold (l : ι) (q : H3ModQ) :=
                let w := p1p1Coord (b₁,b₂) (O.modPatch l) ((q+u₀) 0,(q+u₀) 1)
                (![w.1,w.2] : H3ModQ)
              let z₀ (l : ι) := p1p1Coord (b₁,b₂) (O.modPatch l) (u₀ 0,u₀ 1)
              ∀ (Vi Vj : Set H3ModQ) (zi θi zj θj : ℝ)
                (si sj : F1PhasePt → F1PhasePt) (sti stj : F1ZSym → F1ZSym)
                (isoi isoiInv isoj isojInv : OpModSec → OpModSec),
              H1ChosenStraighteningV1 O x₀ i (z₀ i) Vi zi θi si sti isoi isoiInv →
              H1ChosenStraighteningV1 O x₀ j (z₀ j) Vj zj θj sj stj isoj isojInv →
              ∃ (A Si Sj : Set H3ModQ) (Ci Cj Di Dj : Set F1PhasePt)
                (τi τiInv τj τjInv τoldInv : OpModSec → OpModSec),
                let ai := h4CentralContactLiftV1 G.J G.d
                let aj := h4CentralContactLiftV1 K.J K.d
                let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
                let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
                let Fi := τi ∘ isoi
                let Fj := τj ∘ isoj
                let FiInv := isoiInv ∘ τiInv
                let FjInv := isojInv ∘ τjInv
                let M := Fi ∘ O.tauMod x₀ i j ∘ FjInv
                let MInv := Fj ∘ τoldInv ∘ FiInv
                let φ₀ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
                let Wa := h1SymbolCone A
                let Wi := h1SymbolCone Si
                let Wj := h1SymbolCone Sj
                IsOpen A ∧ 0 ∈ A ∧ IsOpen Si ∧ IsOpen Sj ∧ Si = χold i '' A ∧ Sj = χold j '' A ∧
                (∀ D ∈ ({Ci,Cj,Di,Dj} : Set (Set F1PhasePt)), IsOpen D ∧ f1IsConic D) ∧
                Ci ⊆ U ∧ Cj ⊆ V ∧ Di ⊆ X ∩ O.OOp i j ∧ Dj ⊆ Y ∩ O.OOp j i ∧
                MapsTo ai Ci Di ∧ MapsTo aiInv Di Ci ∧ MapsTo aj Cj Dj ∧ MapsTo ajInv Dj Cj ∧
                MapsTo gOld Di Dj ∧ MapsTo gInv Dj Di ∧
                (∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ Ci ∩ Cj) ∧
                (∀ t : ℂ, t ≠ 0 →
                  ((χold i 0 0,χold i 0 1),t) ∈ Wi ∧ ((χold j 0 0,χold j 0 1),t) ∈ Wj) ∧
                OpModOvPair O x₀ i j Wj Wi ∧ OpModOvPair O x₀ j i Wi Wj ∧
                (∃ (hLi : OpModDomLiftsInto O x₀ i Di Wi) (hLj : OpModDomLiftsInto O x₀ j Dj Wj),
                  h4IsOpModSemiOn Di Wi Wa (O.modAct x₀ i) h4GermStdModAct Qi.k Fi ∧
                  h4IsOpModSemiOn Ci Wa Wi h4GermStdModAct (O.modAct x₀ i) Qi.kInv FiInv ∧
                  h4IsOpModSemiOn Dj Wj Wa (O.modAct x₀ j) h4GermStdModAct Qj.k Fj ∧
                  h4IsOpModSemiOn Cj Wa Wj h4GermStdModAct (O.modAct x₀ j) Qj.kInv FjInv ∧
                  h4IsOpModSemiOn Cj Wa Wa h4GermStdModAct h4GermStdModAct φ₀ M ∧
                  (∀ d w, opModIsAnalytic d Wa w → opModIsAnalytic d Wa (MInv w)) ∧
                  (∀ d w, opModIsAnalytic d Wa w → opModEqOn Wa (MInv (M w)) w) ∧
                  (∀ d w, opModIsAnalytic d Wa w → opModEqOn Wa (M (MInv w)) w) ∧
                  (∀ (B' : Set G1Q), IsOpen B' → B' ⊆ A →
                    let Z := h1SymbolCone B'
                    (∀ d v, opModIsAnalytic d Z v →
                      opModIsAnalytic d Z (M v) ∧ opModIsAnalytic d Z (MInv v) ∧
                      opModEqOn Z (MInv (M v)) v ∧ opModEqOn Z (M (MInv v)) v) ∧
                    (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
                      opModEqOn Z (M v) (M w) ∧ opModEqOn Z (MInv v) (MInv w))) ∧
                  ∀ (R : H1GradedRootCalibrationV1 O) (hx : x₀ ∈ R.base)
                    (I J : F1ConeCoverIdx) (z : F1QuadricPt),
                    I.1 = O.modPatch i → J.1 = O.modPatch j →
                    z ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J →
                    ∀ (hi : h1RootOpMarkV1 I z ∈ Wi) (hj : h1RootOpMarkV1 J z ∈ Wj),
                    ∀ w, opModIsAnalytic 0 Wa w →
                      ∃ (hu : opModIsAnalytic 0 Wi (FiInv (M w))) (hv : opModIsAnalytic 0 Wj (FjInv w)),
                        (R.chart x₀ hx i Di Wi _ hLi hi).rootRead (Quot.mk _ ⟨FiInv (M w),hu⟩) =
                          (O.rootTrans i j x₀ (O.modPatch i).1 (O.modPatch i).2 (h1RootOpMarkV1 I z).1 *
                            O.coneLocSys x₀ I J z) *
                          (R.chart x₀ hx j Dj Wj _ hLj hj).rootRead (Quot.mk _ ⟨FjInv w,hv⟩)) ∧
                ∀ (N : Set F1PhasePt), IsOpen N → f1IsConic N → Φ p₀ ∈ N →
                  ∃ (Ω' : Set MPt) (W' : Set F1PhasePt) (A' : Set G1Q),
                    IsOpen Ω' ∧ 0 ∈ Ω' ∧ Ω' ⊆ Ω ∧
                    IsOpen W' ∧ f1IsConic W' ∧ p₀ ∈ W' ∧ W' ⊆ W ∧ MapsTo Φ W' N ∧
                    IsOpen A' ∧ 0 ∈ A' ∧ A' ⊆ A ∧
                    (∀ B' : Set G1Q, IsOpen B' → B' ⊆ A' →
                      h4IsOpModSemiOn N (h1SymbolCone B') (h1SymbolCone B')
                        h4GermStdModAct h4GermStdModAct φ M) ∧
                    (∀ a ∈ D, ∀ μ ∈ Ω',
                      MapsTo (fun p => Ψj a μ (Φ (Φi a μ p))) W' N ∧
                      f1IsLocalOpMap N W' (ψ a μ) (fun f p => f (Ψj a μ (Φ (Φi a μ p))))) ∧
                    (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m N P →
                      f1ZIsAnalytic m W' (φ P) ∧ f1ZEqOn W' (ψ 0 μ P) (φ P) ∧
                      f4FamilyIsAnalytic m D W' (fun a => ψ a μ P) ∧
                      ∀ a ∈ D, ∀ p ∈ W', ∀ d : ℤ,
                        HasDerivAt (fun s => ψ s μ P d p.1 p.2)
                          (f1ZComm 1 m (B a μ) (ψ a μ P) d p.1 p.2) a) ∧
                    ∃ (r : ℝ) (Ω'' : Set MPt) (rB s₀ s₁ s₂ : ℝ)
                      (χ η : ℂ → MPt → G1Q → G1Q) (lam J : ℂ → MPt → G1Q → ℂ)
                      (F H : MPt → ℂ → OpModSec → OpModSec),
                      let D' := Metric.ball (0 : ℂ) r
                      let L₀ := Metric.ball (0 : G1Q) s₀
                      let L₁ := Metric.ball (0 : G1Q) s₁
                      let L₂ := Metric.ball (0 : G1Q) s₂
                      let V_B := Metric.ball (0 : G1Q) rB
                      let U_B := g1Tube V_B rB rB
                      let Z₀ := h1SymbolCone L₀
                      let Z₁ := h1SymbolCone L₁
                      let Z₂ := h1SymbolCone L₂
                      let Γ := fun a μ p => Ψj a μ (Φ (Φi a μ p))
                      let k := fun a μ q => (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0
                      let S := fun μ a m => g2TangentEvol (fun b => B b μ)
                        (fun b => χ b μ) (fun b => η b μ) (fun b => lam b μ) (fun b => J b μ) m a
                      let SInv := fun μ a m => g2TangentEvolInv (fun b => B b μ)
                        (fun b => χ b μ) (fun b => η b μ) (fun b => lam b μ) (fun b => J b μ) a m
                      let τ := fun μ a => F μ a ∘ M
                      let τInv := fun μ a => MInv ∘ H μ a
                      1 < r ∧ r < R ∧ IsOpen Ω'' ∧ 0 ∈ Ω'' ∧ Ω'' ⊆ Ω' ∧
                      0 < s₀ ∧ s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < rB ∧ V_B ⊆ A' ∧ U_B ⊆ W' ∩ N ∧ U_B ⊆ Xi ∩ Xj ∧
                      (∀ μ ∈ Ω'', g2IsTangentConeFlow D' L₀ L₁ L₂ V_B (fun b => B b μ)
                        (fun b => χ b μ) (fun b => η b μ) (fun b => lam b μ) (fun b => J b μ)) ∧
                      (∀ a ∈ D', ∀ μ ∈ Ω'', ∀ q ∈ V_B, k a μ q ≠ 0 ∧
                        (∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
                          h4ReferenceSkyPhaseV1 (χ a μ q) (k a μ q * t)) ∧
                        lam a μ q = k a μ q / k 0 μ (χ a μ q)) ∧
                      (∀ μ ∈ Ω'', ∀ a ∈ D', ∀ d v, opModIsAnalytic d Z₂ v →
                        opModIsAnalytic d Z₁ (τ μ a v) ∧ opModIsAnalytic d Z₁ (τInv μ a v) ∧
                        opModEqOn Z₁ (τ μ a v) (opModOfH3Form d (S μ a (opModToH3Form d (M v)))) ∧
                        opModEqOn Z₁ (τInv μ a v)
                          (MInv (opModOfH3Form d (SInv μ a (opModToH3Form d v)))) ∧
                        opModEqOn Z₀ (τInv μ a (τ μ a v)) v ∧ opModEqOn Z₀ (τ μ a (τInv μ a v)) v) ∧
                      (∀ μ ∈ Ω'', ∀ d v, opModIsAnalytic d Z₂ v → opModEqOn Z₁ (τ μ 0 v) (M v)) ∧
                      (∀ μ ∈ Ω'', ∀ a ∈ D', ∀ d v, opModIsAnalytic d Z₂ v →
                        ∀ qt ∈ g1ConeDom L₁, τ μ a v d (qt.1 0,qt.1 1) qt.2 =
                          J a μ qt.1 * (M v) d (χ a μ qt.1 0,χ a μ qt.1 1) (lam a μ qt.1 * qt.2)) ∧
                      (∀ μ ∈ Ω'', ∀ a ∈ D', ∀ m d P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z₂ v →
                        opModIsAnalytic (m+d) Z₂ (h4GermStdModAct P v) ∧
                        opModIsAnalytic (m+d) Z₁ (h4GermStdModAct (ψ a μ P) (τ μ a v)) ∧
                        opModEqOn Z₁ (τ μ a (h4GermStdModAct P v))
                          (h4GermStdModAct (ψ a μ P) (τ μ a v))) ∧
                      ∀ (Vsrc : Set G1Q),
                        MapsTo (fun p : F1PhasePt => (h3BaseQ p,p.2 0)) Xj (h3ConeDom Vsrc) →
                        ∀ d (v : MPt → OpModSec), h4JointModuleFamilyV1 Ω'' Vsrc d v →
                        let E := (MPt × ℂ) × G1ModPt
                        let Q := (Ω'' ×ˢ D') ×ˢ g1ConeDom L₁
                        let f (k : ℤ) (p : E) := τ p.1.1 p.1.2 (v p.1.1) k (p.2.1 0,p.2.1 1) p.2.2
                        let g (k : ℤ) (p : E) :=
                          opModOfH3Form d (S p.1.1 p.1.2 (opModToH3Form d (M (v p.1.1))))
                            k (p.2.1 0,p.2.1 1) p.2.2
                        h4JointModuleFamilyV1 Ω'' L₂ d (fun μ => M (v μ)) ∧
                        (∀ k, AnalyticOnNhd ℂ (f k) Q) ∧
                        (∀ (Kμ : Set MPt) (Ka : Set ℂ) (Kqt : Set G1ModPt),
                          IsCompact Kμ → Kμ ⊆ Ω'' → IsCompact Ka → Ka ⊆ D' →
                          IsCompact Kqt → Kqt ⊆ g1ConeDom L₁ →
                          ∃ C A : ℝ, g1ModHasUniformGevrey (Kμ ×ˢ Ka) Kqt
                            (fun p => opModToH3Form d (τ p.1 p.2 (v p.1))) C A) ∧
                        (∀ k (p : E), p ∈ Q → ∀ Njet : ℕ, ∀ n ≤ Njet,
                          iteratedFDeriv ℂ n (f k) p = iteratedFDeriv ℂ n (g k) p ∧
                          iteratedFDeriv ℝ n (f k) p = iteratedFDeriv ℝ n (g k) p))


end ProjectiveTwistorEinsteinGerms.Cards
