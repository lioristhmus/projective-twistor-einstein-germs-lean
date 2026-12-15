module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6 on an actual triple of a fixed quantized cover.
Retain the old phases and rechart all three edges through the same
incidence. Compare with any independent inverse edges agreeing in
phase there. Fix the three normalized gauges before specifying the
independent associator. Its fibrewise normalization and local action
at order zero suffice for the second equation, its adjoint and mixed
jets on every smaller product. The common product also has a lift
through the prescribed old point at the given nonzero scale. -/
def T_9_12_quantized_gauged_triangle_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    ∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (N c)) (q : H3ModQ),
    let P := H1PassiveParameterV1 (k+4)
    let π := fun μ : P => (thm912UnpackPointV1 k μ).1
    let Q := fun μ : P => O (π μ).1 (π μ).2
    let p₀ := thm912PackPointV1 s
    let A := O s.1.1 s.1.2
    let idx := F.base.rootAtlas.index
    let i := idx c
    let w := W c u
    let σ := A.modPatch i
    let y := atlasCoord A.phiY (A.Q s.2 σ.1 σ.2 (q 0,q 1)) i
    let Φ := h912OldPhaseV1 Q
    let φ := h912OldOpV1 Q
    let G := @thm912WindowPhaseV1 k ι
    let Ψ := @thm912WindowPhaseInvV1 k ι
    let root (d : α) (v : Fin (N d)) (r : H3ModQ) :=
      let τ := A.modPatch (idx d)
      (s,r) ∈ F.base.rootCore d ∧ (s,r) ∈ thm912WindowDomainV1 (W d v) ∧
      P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)
    (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
    ∀ (d : α) (v : Fin (N d)) (r : H3ModQ), root d v r →
    let j := idx d
    let wj := W d v
    ∀ (t : ℂ), t ≠ 0 →
      let x := f1ContactToPhase y t
      let xj := Φ i j p₀ x
      ∀ _ : (∀ᶠ a in 𝓝 s, ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y),
      ∀ (e : α) (v' : Fin (N e)) (r' : H3ModQ), root e v' r' →
      let l := idx e
      let wl := W e v'
      let xl := Φ i l p₀ x
      let a := h912RechartOpV1 w.kInv (φ i j) wj.kQ
      let b := h912RechartOpV1 wj.kInv (φ j l) wl.kQ
      let g := h912RechartOpV1 w.kInv (φ i l) wl.kQ
      let ξ := h912RechartPhaseV1 (Ψ w) (Φ i l) (G wl)
      let χ := h912RechartPhaseV1 (Ψ w) (Φ i j) (G wj)
      let η := h912RechartPhaseV1 (Ψ wj) (Φ j l) (G wl)
      let z₀ := G w p₀ x
      let zj := G wj p₀ xj
      let zl := G wl p₀ xl
      let Cs := fun p => (Q p).COp i j l
      π p₀ = s.1 ∧ Q p₀ = A ∧ thm912WindowRayV1 w s q = y ∧
      x ∈ w.inv ∧ xj ∈ wj.inv ∧ xl ∈ wl.inv ∧ Φ j l p₀ xj = xl ∧
      χ p₀ z₀ = zj ∧ η p₀ zj = zl ∧ ξ p₀ z₀ = zl ∧
      ∃ (Ω Ω₂ Ω₃ : Set P) (X J M Z N T X₂ J₂ M₂ Z₂ N₂ X₃ J₃ M₃ Z₃ N₃ : Set F1PhasePt),
        h912OriginalAssociatorV1 Ω M Q i j l ∧
        h912RechartedTriangleLawsV1 Ω T Z ξ a b g w.kInv Cs ∧
        h912RechartedEdgeV1 Ω X J M Z N (Ψ w) (Φ i j) (G wj) (Ψ wj)
          w.kInv (φ i j) wj.kQ wj.kInv ∧
        h912RechartedEdgeV1 Ω₂ X₂ J₂ M₂ Z₂ N₂ (Ψ wj) (Φ j l) (G wl) (Ψ wl)
          wj.kInv (φ j l) wl.kQ wl.kInv ∧
        h912RechartedEdgeV1 Ω₃ X₃ J₃ M₃ Z₃ N₃ (Ψ w) (Φ i l) (G wl) (Ψ wl)
          w.kInv (φ i l) wl.kQ wl.kInv ∧
        ∀ {A₁ A₂ A₃ : Set P} {S₁ D₁ V₁ W₁ S₂ D₂ V₂ W₂ S₃ D₃ V₃ W₃ : Set F1PhasePt}
          {f h m f' h' m' : P → F1PhasePt → F1PhasePt} {a' b' g' R₁ R₂ R₃ : P → F1ZSym → F1ZSym},
        h912InverseEdgeV1 A₁ S₁ D₁ V₁ W₁ f f' a' R₁ →
        h912InverseEdgeV1 A₂ S₂ D₂ V₂ W₂ h h' b' R₂ →
        h912InverseEdgeV1 A₃ S₃ D₃ V₃ W₃ m m' g' R₃ →
        p₀ ∈ A₁ → p₀ ∈ A₂ → p₀ ∈ A₃ → z₀ ∈ W₁ → zj ∈ W₂ → z₀ ∈ W₃ →
        (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,z₀), χ y.1 y.2 = f y.1 y.2) →
        (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,zj), η y.1 y.2 = h y.1 y.2) →
        (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,z₀), ξ y.1 y.2 = m y.1 y.2) →
        ∃ (B₁ B₂ B₃ : Set P) (G₁ G₂ G₃ : Set F1PhasePt) (Uij Ujl Uil : P → F1ZSym),
          h912GaugedEdgeV1 B₁ X J (N ∩ S₁) G₁ N (Ψ w) (Φ i j) (G wj) (Ψ wj)
            f w.kInv (φ i j) wj.kQ wj.kInv a' Uij ∧
          h912GaugedEdgeV1 B₂ X₂ J₂ (N₂ ∩ S₂) G₂ N₂ (Ψ wj) (Φ j l) (G wl) (Ψ wl)
            h wj.kInv (φ j l) wl.kQ wl.kInv b' Ujl ∧
          h912GaugedEdgeV1 B₃ X₃ J₃ (N₃ ∩ S₃) G₃ N₃ (Ψ w) (Φ i l) (G wl) (Ψ wl)
            m w.kInv (φ i l) wl.kQ wl.kInv g' Uil ∧
          p₀ ∈ B₁ ∧ p₀ ∈ B₂ ∧ p₀ ∈ B₃ ∧ z₀ ∈ G₁ ∧ zj ∈ G₂ ∧ z₀ ∈ G₃ ∧
          B₁ ⊆ Ω ∧ B₂ ⊆ Ω₂ ∧ B₃ ⊆ Ω₃ ∧ G₁ ⊆ Z ∧ G₂ ⊆ Z₂ ∧ G₃ ⊆ Z₃ ∧
          ∀ (B₀ : Set P) (D₀ L₀ : Set F1PhasePt) (Ct : P → F1ZSym),
          IsOpen B₀ → p₀ ∈ B₀ → IsOpen D₀ → f1IsConic D₀ → z₀ ∈ D₀ →
          IsOpen L₀ → f1IsConic L₀ → zl ∈ L₀ →
          (∀ p ∈ B₀, g5IsNormalizedUnitary D₀ (Ct p)) →
          (∀ p ∈ B₀, ∀ V Y, IsOpen V → f1IsConic V → V ⊆ L₀ →
            IsOpen Y → f1IsConic Y → Y ⊆ D₀ → MapsTo (m p) Y V →
            ∀ H, f1ZIsAnalytic 0 V H →
              f1ZEqOn Y (a' p (b' p H)) (g5Ad (Ct p) 0 (g' p H))) →
          ∃ (B : Set P) (D I L Y : Set F1PhasePt),
            IsOpen B ∧ p₀ ∈ B ∧ B ⊆ B₀ ∧ B ⊆ B₁ ∧ B ⊆ B₂ ∧ B ⊆ B₃ ∧
            B ⊆ A₁ ∧ B ⊆ A₂ ∧ B ⊆ A₃ ∧
            IsOpen D ∧ f1IsConic D ∧ z₀ ∈ D ∧ D ⊆ D₀ ∧ D ⊆ G₁ ∧ D ⊆ G₃ ∧ D ⊆ D₁ ∧ D ⊆ D₃ ∧
            IsOpen I ∧ f1IsConic I ∧ zj ∈ I ∧ I ⊆ N ∩ S₁ ∧ I ⊆ G₂ ∧ I ⊆ D₂ ∧
            IsOpen L ∧ f1IsConic L ∧ zl ∈ L ∧ L ⊆ L₀ ∧ L ⊆ T ∧ L ⊆ N₂ ∩ S₂ ∧ L ⊆ N₃ ∩ S₃ ∧
            (∀ p ∈ B, MapsTo (f p) D I ∧ MapsTo (h p) I L ∧ MapsTo (m p) D L ∧
              EqOn (χ p) (f p) D ∧ EqOn (η p) (h p) I ∧ EqOn (ξ p) (m p) D ∧
              ∀ z ∈ D, h p (f p z) = m p z) ∧
            IsOpen Y ∧ f1IsConic Y ∧ x ∈ Y ∧ Y ⊆ M ∧
            (∀ p ∈ B, ∀ z ∈ Y, G w p z ∈ D ∧
              G wj p (Φ i j p z) ∈ I ∧ G wl p (Φ i l p z) ∈ L ∧
              f p (G w p z) = G wj p (Φ i j p z) ∧ m p (G w p z) = G wl p (Φ i l p z) ∧
              Φ j l p (Φ i j p z) = Φ i l p z) ∧
            let R := fun p => f1ZProd 0 0 (Uij p) (a' p (Ujl p))
            let X' := fun p => f1ZProd 0 0 (R p) (Ct p)
            let Y' := fun p => f1ZProd 0 0 (w.kInv p (Cs p)) (Uil p)
            ∀ Δ H, IsOpen Δ → Δ ⊆ B → IsOpen H → f1IsConic H → H ⊆ D →
              (∀ p ∈ Δ, g5IsNormalizedUnitary H (X' p) ∧ g5IsNormalizedUnitary H (Y' p)) ∧
              h912SymbolEquationV1 0 Δ H X' Y' ∧
              h912SymbolEquationV1 0 Δ H (fun p => f1ZAdjoint 0 (X' p)) (fun p => f1ZAdjoint 0 (Y' p)) ∧
              h912SymbolEquationV1 0 Δ H Ct (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (R p)) (Y' p)) ∧
              f4FamilyIsAnalytic 0 Δ H (fun p => f1ZAdjoint 0 (Ct p))

end ProjectiveTwistorEinsteinGerms.Cards
end
