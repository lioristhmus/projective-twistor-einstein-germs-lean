module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Topology Metric

/-- H.3. Choose a finite angular refinement from the marked module alone.
It covers the whole sky. Use the *closed* stars for every ordered triple,
with repetitions, independently of the square chart and the clock bound.
Each local three-edge evolution uses those very labels and the original
associator. The same positive displacement works for all stars. -/
def T_h_3_original_closed_stars_v5 : Prop :=
  ∀ {ι : Type} (O : IndependentOperatorTuple ι),
    IsSkyIncidence O.UY O.OY O.phiY O.alphaY O.cY O.Q →
    OpIsLocallyStandardModuleAtV2 O 0 →
    HasH3PointTransportV4 O →
    let x : MPt := 0
    ∃ (n : ℕ) (j : Fin n → ι) (z : Fin n → ℂ × ℂ) (r : Fin n → ℝ),
      let same := fun (β : P1P1Chart) (w : ℂ × ℂ) (l : Fin n) (y : ℂ × ℂ) =>
        P1P1Same β.1 β.2 w (O.modPatch (j l)).1 (O.modPatch (j l)).2 y
      let K := fun (β : P1P1Chart) (a : Fin 3 → Fin n) =>
        {u : H3ModQ | u ∈ closedBall 0 2 ∧ ∀ b, ∃ y ∈ closedBall (z (a b)) (r (a b)),
          same β (u 0, u 1) (a b) y}
      (∀ l, 0 < r l ∧ ∀ y ∈ closedBall (z l) (r l), (y, (1 : ℂ)) ∈ O.modDom x (j l)) ∧
      (∀ (β : P1P1Chart) w, ∃ l, ∃ y ∈ ball (z l) (r l), same β w l y) ∧
      (∀ β a, IsCompact (K β a)) ∧
      (∀ (a : Fin 3 → Fin n) (β : P1P1Chart) w,
        (∀ b, ∃ y ∈ closedBall (z (a b)) (r (a b)), same β w (a b) y) →
        ∃ γ, ∃ u ∈ K γ a, P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
      ∀ (Rcal : H3GeometricRootV4 O) (R : ℝ), 1 < R →
      let patch := fun (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
          (A : Set H3ModQ) (δ : ℝ) =>
        ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
          (U X Parent : Fin 3 → Set F1PhasePt)
          (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
          (F FInv : Fin 3 → OpModSec → OpModSec)
          (Clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a))
          (frame : Fin 3 → MPt × H3ModQ → ℂ)
          (Ω : Set MPt) (r : ℝ) (V Vouter : Fin 3 → Set G1Q)
          (χ η : Fin 3 → Fin 3 → MPt → ℂ → G1Q → G1Q)
          (lam J : Fin 3 → Fin 3 → MPt → ℂ → G1Q → ℂ)
          (Nphase : Fin 3 → Set F1PhasePt) (rPhase : Fin 3 → ℝ)
          (MI : Fin 3 → Fin 3 → OpModSec → OpModSec)
          (Vflow0 Vflow1 Vflow2 VflowB : Fin 3 → Fin 3 → Set G1Q)
          (Astd : Set H3ModQ) (Cstd Dstd : Fin 3 → Set F1PhasePt),
          (1 + δ < r ∧ closedBall (0 : MPt) δ ⊆ Ω ∧
            ∀ z ∈ closedBall (0 : MPt) (2*δ), ∀ w ∈ A, ∀ a : Fin 3,
              let q := ((G a).point z w).2.1
              z ∈ (G a).W ∧ w ∈ (G a).VOld ∧
              AtlasInChart O.OY (O.Q z β.1 β.2 (w 0,w 1)) (I a) ∧
              q ∈ V a ∧ q ∈ (G a).VNew ∧ (G a).U (z,q) = w) ∧
          (
           let p₀ := h4ReferenceSkyPhaseV1 0 1
           let D := Metric.ball (0 : ℂ) r
           let ai := fun a => h4CentralContactLiftV1 (G a).J (G a).d
           let aiInv := fun a => h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)
           let Γ := fun a b t μ p =>
             h4ContractionPhaseV1 (G b).contracted (-1) t μ
               (aiInv b (f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
                 (ai a (h4ContractionPhaseV1 (G a).contracted 1 t μ p))))
           let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
           let ψ := fun a b t μ => (Clock a).L t μ ∘ φ a b ∘ (Clock b).K t μ
           let B := fun a t μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 (G a).contracted (t,μ,q))
           let Δ := fun a b t μ => f1ZSub (B a t μ) (ψ a b t μ (B b t μ))
           let C := fun t μ => (Clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
           let M := fun a b d f =>
             opModToH3Form d ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (opModOfH3Form d f))
           let raw := fun a b t μ d f =>
             g2TangentEvol (fun v => Δ a b v μ) (χ a b μ) (η a b μ)
               (lam a b μ) (J a b μ) (M a b d f) t
           let point := fun a z => ((G a).point z u).2.1
           let oldAngle := fun a z v =>
             p1p1Coord β (O.modPatch (I a)) (((G a).U (z, v)) 0, ((G a).U (z, v)) 1)
           let e := fun a b t μ => g3LeadingCoeff (raw a b t μ 0) (point a (x + t • μ),1)
           let root := fun a b z q =>
             let w := (G a).U (z,q)
             let q' := ((G b).point z w).2.1
             O.rootTrans (I a) (I b) z β.1 β.2 (w 0,w 1) * frame b (z,q') / frame a (z,q)
           let s := fun a b t μ => root a b (x + t • μ) (point a (x + t • μ))
           let τ := fun a b t μ d f => g1ModSmul (s a b t μ / e a b t μ) (raw a b t μ d f)
           let τInv := fun a b t μ d f =>
             g1ModSmul (e a b t μ / s a b t μ)
               (opModToH3Form d (MI a b (opModOfH3Form d
                 (g2TangentEvolInv (fun v => Δ a b v μ) (χ a b μ) (η a b μ)
                   (lam a b μ) (J a b μ) t f))))
           IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ 1 < r ∧ r < R ∧
           (∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a ∧ V a ⊆ Vouter a ∧ IsOpen (Vouter a)) ∧
           (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ p₀ ∈ U a ∧
             IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧ Parent a ⊆ U a ∧
             0 < rPhase a ∧ IsOpen (Nphase a) ∧ f1IsConic (Nphase a) ∧ p₀ ∈ Nphase a ∧
             g1Tube (Vouter a) (rPhase a) (rPhase a) ⊆ Nphase a) ∧
           Nphase 0 ⊆ (Clock 0).Tgt ∧ Nphase 1 ⊆ (Clock 1).Inv ∧ Nphase 2 ⊆ (Clock 2).Inv ∧
           IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
           (∀ a, let χstd := fun q : H3ModQ =>
               let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
             let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
             IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U a ∧
             IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X a ∧
             OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
             h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
             h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
             (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧
             (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
           (∀ a b : Fin 3, a < b →
             IsOpen (Vflow0 a b) ∧ (0 : G1Q) ∈ Vflow0 a b ∧ V a ⊆ Vflow1 a b ∧ Vflow2 a b ⊆ Vouter b ∧
             (∀ A', IsOpen A' → A' ⊆ VflowB a b →
               let Z := h1SymbolCone A'
               let Mraw := F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
               h4IsOpModSemiOn (Nphase b) Z Z h4GermStdModAct h4GermStdModAct (φ a b) Mraw ∧
               (∀ d v, opModIsAnalytic d Z v →
                 opModIsAnalytic d Z (Mraw v) ∧ opModIsAnalytic d Z (MI a b v) ∧
                 opModEqOn Z (MI a b (Mraw v)) v ∧ opModEqOn Z (Mraw (MI a b v)) v)) ∧
             (F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) opModGen0 0 (0, 0) 1 ≠ 0 ∧
             (∀ i : Fin 2,
               AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => χ a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
               AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => η a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b)) ∧
             AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => lam a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
             AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => J a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
             (∀ μ ∈ Ω, g2IsTangentConeFlow D (Vflow0 a b) (Vflow1 a b) (Vflow2 a b) (VflowB a b)
               (fun t => Δ a b t μ) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) ∧
               ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                 g1ModEqOn (g1ConeDom (Vflow1 a b)) (raw a b 0 μ d f) (M a b d f))) ∧
           (∀ a b : Fin 3, a < b →
             ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
               (∀ n, AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1ModPt =>
                 τ a b p.1.2 p.1.1 d f n p.2.1 p.2.2) ((Ω ×ˢ D) ×ˢ g1ConeDom (Vflow1 a b))) ∧
               (∀ (K : Set MPt) (A : Set ℂ) (B : Set G1ModPt), IsCompact K → K ⊆ Ω →
                 IsCompact A → A ⊆ D → (∀ t ∈ A, ∀ r ∈ Set.Icc (0 : ℝ) 1, (r : ℂ) * t ∈ A) →
                 IsCompact B → B ⊆ g1ConeDom (Vflow1 a b) →
                 ∃ M R, g1ModHasUniformGevrey (K ×ˢ A) B (fun p => τ a b p.2 p.1 d f) M R)) ∧
           ∀ t ∈ D, ∀ μ ∈ Ω,
             let z := x + t • μ
             z ∈ Rcal.base ∧
             (∀ a, point a z ∈ V a ∧ AnalyticOnNhd ℂ (fun q => frame a (z, q)) (V a) ∧
               ∀ q ∈ V a, frame a (z, q) ≠ 0 ∧
                 frame a (z, q) ^ 2 * Rcal.squareCoord z (I a) (oldAngle a z q) *
                   (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a z v, 1)) q).det = 1) ∧
             f1IsLocalOpMap (Nphase 1) (Nphase 0) (ψ 0 1 t μ) (fun f p => f (Γ 0 1 t μ p)) ∧
             f1IsLocalOpMap (Nphase 2) (Nphase 1) (ψ 1 2 t μ) (fun f p => f (Γ 1 2 t μ p)) ∧
             f1IsLocalOpMap (Nphase 2) (Nphase 0) (ψ 0 2 t μ) (fun f p => f (Γ 0 2 t μ p)) ∧
             f1ZIsAnalytic 0 (Nphase 0) (C t μ) ∧ f1FirstUnitClass (Nphase 0) (C t μ) ∧
             f1ZEqOn (Nphase 0) (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
             f1ZEqOn (Nphase 0) (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
             (∀ m P, f1ZIsAnalytic m (Nphase 2) P →
               f1ZEqOn (Nphase 0) (ψ 0 1 t μ (ψ 1 2 t μ P))
                 (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
             s 0 1 t μ * s 1 2 t μ = s 0 2 t μ ∧
             (∀ q ∈ V 0, χ 0 1 μ t q ∈ V 1 →
               root 0 1 z q * root 1 2 z (χ 0 1 μ t q) = root 0 2 z q) ∧
             (∀ a b : Fin 3, a < b →
               let Wsrc := g1ConeDom (Vouter b)
               let Wtgt := g1ConeDom (Vouter a)
               MapsTo (χ a b μ t) (V a) (Vouter b) ∧
               (∀ q ∈ V a, χ a b μ t q = ((G b).point z ((G a).U (z, q))).2.1) ∧
               (∀ q ∈ VflowB a b, η a b μ t q = ((G a).point z ((G b).U (z, q))).2.1) ∧
               e a b t μ ≠ 0 ∧ s a b t μ ≠ 0 ∧
               AnalyticOnNhd ℂ (root a b z) (V a) ∧
               (∀ q ∈ V a, root a b z q ≠ 0 ∧ (root a b z q) ^ 2 = (g2JacQ (χ a b μ t) q).det ∧
                 g3LeadingCoeff (τ a b t μ 0) (q, 1) = root a b z q) ∧
               (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
                 g1ModEqOn Wsrc f g → g1ModEqOn Wtgt (τ a b t μ d f) (τ a b t μ d g)) ∧
               (∀ d f, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wtgt (τ a b t μ d f)) ∧
               (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
                 g1ModEqOn Wtgt (τ a b t μ d (g1ModAdd f g)) (g1ModAdd (τ a b t μ d f) (τ a b t μ d g))) ∧
               (∀ d c f, g1ModIsAnalytic d Wsrc f →
                 g1ModEqOn Wtgt (τ a b t μ d (g1ModSmul c f)) (g1ModSmul c (τ a b t μ d f))) ∧
               (∀ m d P f, f1ZIsAnalytic m (Nphase b) P → g1ModIsAnalytic d Wsrc f →
                 g1ModEqOn Wtgt (τ a b t μ (m + d) (g1Act m P f)) (g1Act m (ψ a b t μ P) (τ a b t μ d f))) ∧
               (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                 g1ModIsAnalytic d (g1ConeDom (Vflow1 a b)) (τInv a b t μ d f) ∧
                 g1ModEqOn (g1ConeDom (Vflow0 a b)) (τInv a b t μ d (τ a b t μ d f)) f ∧
                 g1ModEqOn (g1ConeDom (Vflow0 a b)) (τ a b t μ d (τInv a b t μ d f)) f)) ∧
             (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter 2)) f →
               g1ModEqOn (g1ConeDom (V 0)) (τ 0 1 t μ d (τ 1 2 t μ d f))
                 (g3ActDeg0 (C t μ) (τ 0 2 t μ d f))))
      ∃ δ : ℝ, 0 < δ ∧ 1 + δ < R ∧
        (∀ μ ∈ closedBall (0 : MPt) δ, ∀ t ∈ closedBall (0 : ℂ) (1 + δ),
          x + t • μ ∈ closedBall (0 : MPt) (2 * δ)) ∧
        ∀ β a, ∃ (s : Finset (K β a)) (A : K β a → Set H3ModQ),
          (K β a ⊆ ⋃ u ∈ s, A u) ∧
          ∀ u ∈ s, IsOpen (A u) ∧ u.val ∈ A u ∧
            patch β u (j ∘ a) (A u) δ

end ProjectiveTwistorEinsteinGerms.Cards
end
