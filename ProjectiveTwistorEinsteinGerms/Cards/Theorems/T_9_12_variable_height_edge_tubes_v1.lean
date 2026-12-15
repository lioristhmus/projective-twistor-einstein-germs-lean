module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Matrix BigOperators

/-- H.1, H.4 and J.6. Use the two given standard charts and the actual
generated edge. The new height is the old height multiplied by
the prescribed nowhere vanishing analytic function of parameter and angle.
Shrink around the two marked angles and the common parameter, keeping
the prescribed angular root and this same multiplier. The resulting
operator words act on arbitrary analytic families and cancel on paired
open subcones. The inverse phase may land in the original target tube.
The marked module generator and its comparison are separate data. -/
def T_9_12_variable_height_edge_tubes_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ₀ : E) (q₀ : H3ModQ) (χ η : H3ModQ → H3ModQ) (R : H3ModQ → ℂ)
    (lam : E → H3ModQ → ℂ)
    (Ω₀ : Set E) (Xt Xs : Set H3ModQ)
    (Vi Vj : Set H3ModQ) (ai bi aj bj : ℝ)
    {Bi Bj B : Set E}
    {Ni Li Wi Nj Lj Wj P U V W : Set F1PhasePt}
    {i iInv j jInv Φ Ψ : E → F1PhasePt → F1PhasePt}
    {ki kiInv kj kjInv A A' : E → F1ZSym → F1ZSym},
    let r₀ := χ q₀
    let T₀ := h3Tube Vi ai bi
    let S₀ := h3Tube Vj aj bj
    let G := h912RechartPhaseV1 i Φ jInv
    let H := h912RechartPhaseV1 j Ψ iInv
    let K := h912RechartOpV1 ki A kjInv
    let K' := h912RechartOpV1 kj A' kiInv
    let localForm := fun (q : H3ModQ) (f : E → F1PhasePt → F1PhasePt) =>
      ∃ (D : Set E) (ρ : ℝ), IsOpen D ∧ μ₀ ∈ D ∧ 0 < ρ ∧
        ∀ p ∈ D, h1ChosenStraighteningLiouvilleV1 (f p)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,q 0,0,0,q 1] : P9Pt) ρ}
    IsOpen Ω₀ → μ₀ ∈ Ω₀ → IsOpen Xt → q₀ ∈ Xt → IsOpen Xs → r₀ ∈ Xs →
    AnalyticOnNhd ℂ (fun z : E × H3ModQ => χ z.2) (Ω₀ ×ˢ Xt) →
    AnalyticOnNhd ℂ (fun z : E × H3ModQ => η z.2) (Ω₀ ×ˢ Xs) →
    AnalyticOnNhd ℂ (fun z : E × H3ModQ => R z.2) (Ω₀ ×ˢ Xt) →
    AnalyticOnNhd ℂ (fun z : E × H3ModQ => lam z.1 z.2) (Ω₀ ×ˢ Xt) →
    LeftInvOn η χ Xt →
    (∀ q ∈ Xt, R q ≠ 0 ∧ (R q) ^ 2 =
      (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
       fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0])) →
    IsOpen Vi → q₀ ∈ Vi → 0 < ai → 0 < bi → μ₀ ∈ Bi →
    h912InverseEdgeV1 Bi Ni T₀ Li Wi i iInv ki kiInv →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => i u.1 u.2) (Bi ×ˢ T₀) →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => iInv u.1 u.2) (Bi ×ˢ Ni) →
    (∀ p ∈ Bi, ∀ x ∈ Ni, i p (iInv p x) = x) →
    h1ChosenStraighteningAxisV1 q₀ 1 ∈ Wi → localForm q₀ i →
    IsOpen Vj → r₀ ∈ Vj → 0 < aj → 0 < bj → μ₀ ∈ Bj →
    h912InverseEdgeV1 Bj Nj S₀ Lj Wj j jInv kj kjInv →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => j u.1 u.2) (Bj ×ˢ S₀) →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => jInv u.1 u.2) (Bj ×ˢ Nj) →
    (∀ p ∈ Bj, ∀ x ∈ Nj, j p (jInv p x) = x) →
    h1ChosenStraighteningAxisV1 r₀ 1 ∈ Wj → localForm r₀ j →
    μ₀ ∈ B → h912InverseEdgeV1 B P U V W Φ Ψ A A' →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => Φ u.1 u.2) (B ×ˢ U) →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => Ψ u.1 u.2) (B ×ˢ V) →
    (∀ p ∈ B, h1ChosenStraighteningLiouvilleV1 (Φ p) U) →
    i μ₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ W →
    (∀ q ∈ Xt, ∀ p ∈ Ω₀, lam p q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
      Φ p (i p (h1ChosenStraighteningAxisV1 q t)) =
        j p (h1ChosenStraighteningAxisV1 (χ q) (lam p q * t))) →
    ∃ (Ω : Set E) (ρt ρs zt ht zs hs : ℝ) (X Y M N : Set F1PhasePt),
      let Vt := ball q₀ ρt
      let Vs := ball r₀ ρs
      let T := h3Tube Vt zt ht
      let S := h3Tube Vs zs hs
      let J := fun (_ : E) => R
      Ω ⊆ Ω₀ ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧ Ω ⊆ B ∧
      0 < ρt ∧ Vt ⊆ Xt ∧ Vt ⊆ Vi ∧ 0 < ρs ∧ Vs ⊆ Xs ∧ Vs ⊆ Vj ∧
      zt ≤ ai ∧ ht ≤ bi ∧ zs ≤ aj ∧ hs ≤ bj ∧
      T ⊆ Wi ∧ S ⊆ Wj ∧
      h912OldTubesV1 Ω T₀ S₀ T S X Y M N Li Lj W V i iInv j jInv Φ Ψ ∧
      (∀ p ∈ Ω, MapsTo (H p) S T₀) ∧
      IsOpen Ω ∧ μ₀ ∈ Ω ∧
      IsOpen Vs ∧ IsPreconnected Vs ∧
      IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧
      0 < zs ∧ 0 < hs ∧ 0 < zt ∧ 0 < ht ∧
      AnalyticOnNhd ℂ (fun p : E × F1PhasePt => G p.1 p.2)
        (Ω ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun p : E × F1PhasePt => H p.1 p.2)
        (Ω ×ˢ S) ∧
      AnalyticOnNhd ℂ (fun p : E × H3ModQ => χ p.2) (Ω ×ˢ Vt) ∧
      AnalyticOnNhd ℂ (fun p : E × H3ModQ => η p.2) (Ω ×ˢ Vs) ∧
      AnalyticOnNhd ℂ (fun p : E × H3ModQ => lam p.1 p.2) (Ω ×ˢ Vt) ∧
      AnalyticOnNhd ℂ (fun p : E × H3ModQ => J p.1 p.2) (Ω ×ˢ Vt) ∧
      (∀ μ ∈ Ω, ∀ q ∈ Vt,
        χ q ∈ Vs ∧ η (χ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
        (J μ q) ^ 2 =
          (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0])) ∧
      (∀ μ ∈ Ω,
        Set.MapsTo (G μ) T S ∧
        (∀ pt ∈ T, H μ (G μ pt) = pt) ∧
        (∀ pt ∈ T, ∀ c : ℂ, c ≠ 0 →
          G μ (pt.1, c • pt.2) = ((G μ pt).1, c • (G μ pt).2)) ∧
        (∀ pt ∈ T, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (G μ pt).2 a * (fderiv ℂ (G μ) pt v).1 a =
            ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 →
          G μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam μ q * t, 0, 0]))) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap S T (K μ) (G μ)) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap T S (K' μ) (H μ)) ∧
      (∀ μ ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        Set.MapsTo (G μ) V2 V1 → Set.MapsTo (H μ) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' μ (K μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K μ (K' μ Q)) Q)) ∧
      (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        (∀ μ ∈ Δ, Set.MapsTo (G μ) V2 V1) →
        h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => K μ (P μ))) ∧
      (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E → F1ZSym),
        IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        (∀ μ ∈ Δ, Set.MapsTo (H μ) V1 V2) →
        h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => K' μ (Q μ)))

end ProjectiveTwistorEinsteinGerms.Cards
end
