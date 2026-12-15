module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.4 and J.6 on any ordered pair of windows of one quantized cover.
The first clause compares on any compatible rechart, including one
obtained on a triple. The gauge is unique already on the old equation,
agrees on overlaps with other such gauges and identifies actual H.4
units for the same operators and phases. The second clause supplies
the rechart and a genuine inverse to its transition through each
retained double angle, without requiring any independent quantization. -/
def T_9_12_quantized_gauged_edge_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {n : α → ℕ} {W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F n W →
    ∀ (c : α) (u : Fin (n c)) (d : α) (v : Fin (n d)),
    let P := H1PassiveParameterV1 (k+4)
    let π := fun μ : P => (thm912UnpackPointV1 k μ).1
    let Q := fun μ : P => O (π μ).1 (π μ).2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let w := W c u
    let wj := W d v
    let Φ := h912OldPhaseV1 Q i j
    let φ := h912OldOpV1 Q i j
    let G := @thm912WindowPhaseV1 k ι
    let Ψ := @thm912WindowPhaseInvV1 k ι
    let χ := h912RechartPhaseV1 (Ψ w) Φ (G wj)
    let K := h912RechartOpV1 w.kInv φ wj.kQ
    let edge (B : Set P) (X J M Z N : Set F1PhasePt) :=
      h912RechartedEdgeV1 B X J M Z N (Ψ w) Φ (G wj) (Ψ wj) w.kInv φ wj.kQ wj.kInv
    (∀ {B X J M Z N}, edge B X J M Z N →
      B ⊆ wj.inner → J ⊆ wj.inv → Z ⊆ w.rev → N ⊆ wj.rev →
      ∀ {Bt St Ut Vt Wt} {f g : P → F1PhasePt → F1PhasePt} {A R : P → F1ZSym → F1ZSym},
      h912InverseEdgeV1 Bt St Ut Vt Wt f g A R →
      ∀ p₀ ∈ B, p₀ ∈ Bt → ∀ z₀ ∈ Z, z₀ ∈ Wt →
      ∀ H : Set (P × F1PhasePt), IsOpen H → (p₀,z₀) ∈ H →
      (∀ y ∈ H, χ y.1 y.2 = f y.1 y.2) →
      ∃ (Ω : Set P) (D : Set F1PhasePt) (U : P → F1ZSym),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bt ∧
        IsOpen D ∧ f1IsConic D ∧ z₀ ∈ D ∧ D ⊆ Z ∧ D ⊆ Wt ∧ D ⊆ f1ConicSector ∧
        (∀ p ∈ Ω, EqOn (χ p) (f p) D) ∧
        h912GaugedEdgeV1 Ω X J (N ∩ St) D N (Ψ w) Φ (G wj) (Ψ wj) f
          w.kInv φ wj.kQ wj.kInv A U ∧
        (∀ p ∈ Ω, ∀ z ∈ D, Ψ w p z ∈ M ∧ Φ p (Ψ w p z) ∈ J ∧
          f p z ∈ N ∩ Vt ∧ f p z ∈ St ∧ Ψ wj p (f p z) = Φ p (Ψ w p z) ∧ g p (f p z) = z) ∧
        (∀ p ∈ Ω, J ⊆ (Q p).UOp j) ∧
        (∀ p ∈ Ω, ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ D →
          ∀ T, g5IsNormalizedUnitary Y T →
          (∀ V, IsOpen V → f1IsConic V → V ⊆ J → MapsTo (fun z => Φ p (Ψ w p z)) Y V →
            ∀ P, f1ZIsAnalytic 0 V P →
              f1ZEqOn Y (w.kInv p (φ p P)) (g5Ad T 0 (A p (wj.kInv p P)))) →
          f1ZEqOn Y T (U p)) ∧
        (∀ {B' X' J' M' Z' N' Ω' S' D' U'}, edge B' X' J' M' Z' N' →
          h912GaugedEdgeV1 Ω' X' J' S' D' N' (Ψ w) Φ (G wj) (Ψ wj) f
            w.kInv φ wj.kQ wj.kInv A U' →
          ∀ p ∈ Ω, p ∈ B' → p ∈ Ω' → ∀ Y, IsOpen Y → f1IsConic Y →
            Y ⊆ D → Y ⊆ Z' → Y ⊆ D' → f1ZEqOn Y (U' p) (U p)) ∧
        (∀ p ∈ Ω, ∀ {κ : Type} (I : IndependentOperatorTuple κ)
            (h : CalibratedAffineHom ι κ) (k : ι → κ → F1ZSym → F1ZSym)
            (T : ι → ι → κ → κ → F1ZSym),
          h4c2cHasOperatorOverlapUnits (Q p) I h k T →
          ∀ a b, w.kInv p = k i a → wj.kInv p = k j b → A p = I.phiOp a b →
          ∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ D → Y ⊆ opCompDov (Q p) I h i j a b →
          EqOn (fun z => opCompPhaseMap (Q p) h j b
            (f1ContactSymplect (I.phiY a b) (I.cY a b) z)) (fun z => Φ p (Ψ w p z)) Y →
          f1ZEqOn Y (T i j a b) (U p)) ∧
        ∀ Δ Y, IsOpen Δ → Δ ⊆ Ω → IsOpen Y → f1IsConic Y → Y ⊆ D →
          ∀ T : P → F1ZSym, (∀ p ∈ Δ, f1ZEqOn Y (T p) (U p)) →
          h912SymbolEquationV1 0 Δ Y U T ∧ h912SymbolEquationV1 0 Δ Y
            (fun p => f1ZAdjoint 0 (U p)) (fun p => f1ZAdjoint 0 (T p))) ∧
    ∀ (s : H1PassivePointV1 k) (q r : H3ModQ),
      let p₀ := thm912PackPointV1 s
      let A := O s.1.1 s.1.2
      let σ := A.modPatch i
      let τ := A.modPatch j
      let y := atlasCoord A.phiY (A.Q s.2 σ.1 σ.2 (q 0,q 1)) i
      (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
      (s,r) ∈ F.base.rootCore d → (s,r) ∈ thm912WindowDomainV1 wj →
      P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
      ∀ t : ℂ, t ≠ 0 →
      let x := f1ContactToPhase y t
      let xj := Φ p₀ x
      let z₀ := G w p₀ x
      let zj := G wj p₀ xj
      Q p₀ = A ∧ thm912WindowRayV1 w s q = y ∧
      x ∈ w.inv ∧ xj ∈ wj.inv ∧ χ p₀ z₀ = zj ∧
      (∃ (B : Set P) (D X J M Z N : Set F1PhasePt),
        IsOpen B ∧ p₀ ∈ B ∧ B ⊆ w.inner ∧ B ⊆ wj.inner ∧
        IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧
        M ⊆ w.inv ∧ J ⊆ wj.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧
        z₀ ∈ Z ∧ zj ∈ N ∧
        (∀ p ∈ B, ∀ z ∈ D, G w p z ∈ Z ∧ Φ p z ∈ J ∧ G wj p (Φ p z) ∈ N ∧
          χ p (G w p z) = G wj p (Φ p z)) ∧ edge B X J M Z N) ∧
      ∃ (Ω : Set P) (S U V I : Set F1PhasePt) (R : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        p₀ ∈ Ω ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧ Ω ⊆ π ⁻¹' F.param ∧
        z₀ ∈ I ∧ zj ∈ V ∧
        h912InverseEdgeV1 Ω S U V I χ
          (h912RechartPhaseV1 (Ψ wj) (h912OldPhaseV1 Q j i) (G w)) K
          (h912RechartOpV1 wj.kInv (R ∘ π) w.kQ)

end ProjectiveTwistorEinsteinGerms.Cards
end
