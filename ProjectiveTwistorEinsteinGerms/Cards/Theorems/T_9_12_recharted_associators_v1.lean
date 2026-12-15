module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- On a given original family, transport the three arrows and the
original associator into the transverse charts through specified
incidences. The first clause supplies the triangle and J.6 with units
one. The second transports the original quadruple equation using the
same formula on all four triples. Only i,j occur as changing vertices
in the latter products. Neither clause compares a separately chosen
quantization of the target. -/
def T_9_12_recharted_associators_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B Bi Bj : Set E} {Λ : E → ℂ} (Q : E → IndependentOperatorTuple ι)
    (i j l : ι)
    {Sij Uij Si Ui Vi Wi Sj Uj Vj Wj W : Set F1PhasePt}
    {Gi Ψi Gj Ψj : E → F1PhasePt → F1PhasePt}
    {Ai ki Aj kj : E → F1ZSym → F1ZSym},
    let Φ := h912OldPhaseV1 Q
    let φ := h912OldOpV1 Q
    let a := h912RechartOpV1 ki (φ i j) Aj
    let χ := h912RechartPhaseV1 Ψi (Φ i j) Gj
    (∀ p ∈ B, IsIndependentOperatorObjectV2 (Λ p) (Q p)) →
    h912ForwardEdgeV1 B Sij Uij (Φ i j) (φ i j) →
    h912InverseEdgeV1 Bi Si Ui Vi Wi Gi Ψi Ai ki →
    h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj →
    h912OriginalAssociatorV1 B W Q i j l →
    ∀ p₀ ∈ B, p₀ ∈ Bi → p₀ ∈ Bj →
    ∀ q₀ ∈ W, q₀ ∈ Uij → q₀ ∈ Wi → Φ i j p₀ q₀ ∈ Wj →
    (∀ {Bl : Set E} {Sjl Ujl Sil Uil Sl Ul Vl Wl : Set F1PhasePt}
      {Gl Ψl : E → F1PhasePt → F1PhasePt} {Al kl : E → F1ZSym → F1ZSym},
      h912ForwardEdgeV1 B Sjl Ujl (Φ j l) (φ j l) →
      h912ForwardEdgeV1 B Sil Uil (Φ i l) (φ i l) →
      h912InverseEdgeV1 Bl Sl Ul Vl Wl Gl Ψl Al kl →
      p₀ ∈ Bl → Φ i j p₀ q₀ ∈ Ujl → q₀ ∈ Uil → Φ i l p₀ q₀ ∈ Wl →
      let b := h912RechartOpV1 kj (φ j l) Al
      let c := h912RechartOpV1 ki (φ i l) Al
      let η := h912RechartPhaseV1 Ψj (Φ j l) Gl
      let ξ := h912RechartPhaseV1 Ψi (Φ i l) Gl
      ∃ (Ω : Set E) (D M J P K Z N T : Set F1PhasePt),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧ Ω ⊆ Bl ∧
        IsOpen D ∧ f1IsConic D ∧ q₀ ∈ D ∧ D ⊆ M ∧ M ⊆ W ∧
        M ⊆ Wi ∧ J ⊆ Wj ∧ K ⊆ Wl ∧ Z ⊆ Vi ∧ N ⊆ Vj ∧ T ⊆ Vl ∧
        (∀ p ∈ Ω, ∀ q ∈ D, Gi p q ∈ Z ∧ Φ i j p q ∈ J ∧ Gj p (Φ i j p q) ∈ N ∧
          Φ i l p q ∈ K ∧ Gl p (Φ i l p q) ∈ T ∧
          χ p (Gi p q) = Gj p (Φ i j p q) ∧ ξ p (Gi p q) = Gl p (Φ i l p q)) ∧
        h912RechartedEdgeV1 Ω P J M Z N Ψi (Φ i j) Gj Ψj ki (φ i j) Aj kj ∧
        h912ForwardEdgeV1 Ω K P (Φ j l) (φ j l) ∧
        h912ForwardEdgeV1 Ω K M (Φ i l) (φ i l) ∧
        h912ForwardEdgeV1 Ω T K Gl Al ∧
        h912ForwardEdgeV1 Ω T N η b ∧ h912ForwardEdgeV1 Ω T Z ξ c ∧
        AnalyticOnNhd ℂ (fun u : E × F1PhasePt => η u.1 u.2) (Ω ×ˢ N) ∧
        AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ξ u.1 u.2) (Ω ×ˢ Z) ∧
        (∀ p ∈ Ω, ∀ q ∈ M, Φ j l p (Φ i j p q) = Φ i l p q) ∧
        (∀ p ∈ Ω, ∀ z ∈ Z, η p (χ p z) = ξ p z) ∧
        h912RechartedTriangleLawsV1 Ω T Z ξ a b c ki (fun p => (Q p).COp i j l)) ∧
    ∀ (n : ι) {R : Set F1PhasePt},
      (∀ p ∈ B, W ⊆ (Q p).O4Op i j l n) →
      h912OriginalAssociatorV1 B W Q i l n →
      h912OriginalAssociatorV1 B W Q i j n →
      h912OriginalAssociatorV1 B R Q j l n →
      Φ i j p₀ q₀ ∈ R →
      ∃ (Ω : Set E) (D M J P Z N : Set F1PhasePt),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧
        IsOpen D ∧ f1IsConic D ∧ q₀ ∈ D ∧ D ⊆ M ∧ M ⊆ W ∧ P ⊆ R ∧
        M ⊆ Wi ∧ J ⊆ Wj ∧ Z ⊆ Vi ∧ N ⊆ Vj ∧
        (∀ p ∈ Ω, ∀ q ∈ D, Gi p q ∈ Z ∧ Φ i j p q ∈ J ∧ Gj p (Φ i j p q) ∈ N ∧
          χ p (Gi p q) = Gj p (Φ i j p q)) ∧
        h912RechartedEdgeV1 Ω P J M Z N Ψi (Φ i j) Gj Ψj ki (φ i j) Aj kj ∧
        h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i j l) ∧
        h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i l n) ∧
        h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i j n) ∧
        h912RechartedAssociatorV1 Ω N kj (fun p => (Q p).COp j l n) ∧
        h912SymbolEquationV1 0 Ω Z
          (fun p => ki p ((Q p).phiOp i j ((Q p).COp j l n)))
          (fun p => a p (kj p ((Q p).COp j l n))) ∧
        h912SymbolEquationV1 0 Ω Z
          (fun p => f1ZProd 0 0 (ki p ((Q p).COp i j l)) (ki p ((Q p).COp i l n)))
          (fun p => f1ZProd 0 0 (a p (kj p ((Q p).COp j l n))) (ki p ((Q p).COp i j n)))

end ProjectiveTwistorEinsteinGerms.Cards
end
