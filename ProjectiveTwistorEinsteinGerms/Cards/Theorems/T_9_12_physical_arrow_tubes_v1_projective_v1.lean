module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix BigOperators

/-- H.1 and H.4. Conjugate a supplied two-sided physical operator
comparison in two actual moving charts over inverse base maps.
The fixed pointed tubes keep the full punctured axes. Intermediate
phase domains are common but need not be exchanged bijectively.
The Jacobian root is a local auxiliary choice for the universal
intertwiner, independent of the original module calibration. -/
def T_9_12_physical_arrow_tubes_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ ι' V' E' U' C' α' γ' : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    [Fintype ι'] [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C'] [Fintype α'] [Fintype γ']
    {a a' : GenerationInput k} {Tin R Tin' R' : ℝ}
    {D : ConditionedDiagramData k V E U C} {D' : ConditionedDiagramData k V' E' U' C'}
    {L L' : GenerationParam k → ℂ → ℂ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple ι'}
    {sites sites' : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {F' : H1BoundedIndependentFamilyRelativeV2 (α := α') (β := γ') a' Tin' R' D' L' O' sites'}
    {c : α} {d : α'} {si sj : H1PassivePointV1 k} {q r : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c si q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F' d sj r Bj Uj)
    {B Ω₀ B' : Set (H1PassivePointV1 k)} {W₀ : Set H3ModQ}
    {P Rv V'₀ W : Set F1PhasePt}
    {Φ Ψ : H1PassivePointV1 k → F1PhasePt → F1PhasePt}
    {A A' : H1PassivePointV1 k → F1ZSym → F1ZSym}
    (e b : H1PassivePointV1 k → H1PassivePointV1 k)
    (χ η : H1PassivePointV1 k → H3ModQ → H3ModQ)
    (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ),
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let Q' := fun p : H1PassivePointV1 k => O' p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let j := F'.base.rootAtlas.index d
    let y := fun p (z : H3ModQ) => atlasCoord (Q p).phiY
      ((Q p).Q p.2 ((Q p).modPatch i).1 ((Q p).modPatch i).2 (z 0,z 1)) i
    let y' := fun p (z : H3ModQ) => atlasCoord (Q' p).phiY
      ((Q' p).Q p.2 ((Q' p).modPatch j).1 ((Q' p).modPatch j).2 (z 0,z 1)) j
    let r₀ := χ p₀ q₀
    let T₀ := h3Tube (Metric.ball q I.rV) I.rZ I.rTh
    let S₀ := h3Tube (Metric.ball r J.rV) J.rZ J.rTh
    let G := h912RechartPhaseV1 I.phi Φ (J.phiInv ∘ e)
    let H := h912RechartPhaseV1 (J.phi ∘ e) Ψ I.phiInv
    let K := h912RechartOpV1 I.straight A (J.straightInv ∘ e)
    let K' := h912RechartOpV1 (J.straight ∘ e) A' I.straightInv
    let lam := fun p z => (G p (h1ChosenStraighteningAxisV1 z 1)).2 0
    IsOpen Ω₀ → p₀ ∈ Ω₀ → IsOpen W₀ → q₀ ∈ W₀ →
    IsOpen B' → MapsTo e Ω₀ B' → LeftInvOn b e Ω₀ → LeftInvOn e b B' →
    AnalyticOnNhd ℂ e Ω₀ → AnalyticOnNhd ℂ b B' →
    AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × H3ModQ => χ x.1 x.2) (Ω₀ ×ˢ W₀) →
    AnalyticAt ℂ (fun x : H1PassivePointV1 k × H3ModQ => η x.1 x.2) (p₀,r₀) →
    (∀ p ∈ Ω₀, LeftInvOn (η p) (χ p) W₀) →
    (∀ p ∈ Ω₀, ∀ z ∈ W₀, ∀ t : ℂ, t ≠ 0 → ∃ a : ℂ, a ≠ 0 ∧
      Φ p (f1ContactToPhase (y p z) t) = f1ContactToPhase (y' (e p) (χ p z)) a) →
    p₀ ∈ I.Ω → e p₀ ∈ J.Ω → q₀ ∈ Metric.ball q I.rV → r₀ ∈ Metric.ball r J.rV →
    p₀ ∈ B → f1ContactToPhase (y p₀ q₀) 1 ∈ W →
    h912InverseEdgeV1 B P Rv V'₀ W Φ Ψ A A' →
    AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => Φ z.1 z.2) (B ×ˢ Rv) →
    AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => Ψ z.1 z.2) (B ×ˢ V'₀) →
    (∀ p ∈ B, h1ChosenStraighteningLiouvilleV1 (Φ p) Rv) →
    ∃ (Ω : Set (H1PassivePointV1 k)) (ρt ρs zt zs ht hs : ℝ) (X Y M N : Set F1PhasePt)
      (Rj : H1PassivePointV1 k → H3ModQ → ℂ),
      let Vt := Metric.ball q₀ ρt
      let Vs := Metric.ball r₀ ρs
      let T := h3Tube Vt zt ht
      let S := h3Tube Vs zs hs
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ B ∧ Ω ⊆ I.Ω ∧ MapsTo e Ω J.Ω ∧
      0 < ρt ∧ Vt ⊆ W₀ ∧ Vt ⊆ Metric.ball q I.rV ∧
      0 < ρs ∧ Vs ⊆ Metric.ball r J.rV ∧
      0 < zt ∧ zt ≤ I.rZ ∧ 0 < ht ∧ ht ≤ I.rTh ∧
      0 < zs ∧ zs ≤ J.rZ ∧ 0 < hs ∧ hs ≤ J.rTh ∧
      IsOpen T ∧ f1IsConic T ∧ IsOpen S ∧ f1IsConic S ∧
      h912OldTubesV1 Ω T₀ S₀ T S X Y M N I.U_rev J.U_rev W V'₀
        I.phi I.phiInv (J.phi ∘ e) (J.phiInv ∘ e) Φ Ψ ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => G z.1 z.2) (Ω ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => H z.1 z.2) (Ω ×ˢ S) ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × H3ModQ => lam z.1 z.2) (Ω ×ˢ Vt) ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × H3ModQ => η z.1 z.2) (Ω ×ˢ Vs) ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × H3ModQ => Rj z.1 z.2) (Ω ×ˢ Vt) ∧
      (∀ p ∈ Ω,
        (∀ u ∈ T, H p (G p u) = u) ∧
        h1ChosenStraighteningLiouvilleV1 (G p) T ∧
        ∀ z ∈ Vt,
          χ p z ∈ Vs ∧ η p (χ p z) = z ∧ lam p z ≠ 0 ∧ Rj p z ≠ 0 ∧
          (Rj p z) ^ 2 =
            (fderiv ℂ (fun w => χ p w 0) z ![1, 0] * fderiv ℂ (fun w => χ p w 1) z ![0, 1] -
             fderiv ℂ (fun w => χ p w 0) z ![0, 1] * fderiv ℂ (fun w => χ p w 1) z ![1, 0]) ∧
          ∀ t : ℂ, t ≠ 0 →
            G p (h1ChosenStraighteningAxisV1 z t) =
              h1ChosenStraighteningAxisV1 (χ p z) (lam p z * t)) ∧
      h912ForwardEdgeV1 Ω S T G K ∧ h912ForwardEdgeV1 Ω T₀ S H K' ∧
      ∀ p ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        MapsTo (G p) V2 V1 → MapsTo (H p) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' p (K p P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K p (K' p Q)) Q)

end ProjectiveTwistorEinsteinGerms.Cards
end
