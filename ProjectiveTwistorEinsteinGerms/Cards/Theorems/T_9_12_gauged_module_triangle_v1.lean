module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- H.4 and J.6 on a matched open triple. The three double gauges T
and triangle gauges U may have different source windows. The actual
double transitions satisfy descent with the given target associator.
The middle symbol window I may be smaller than the double source,
so semilinearity on I is part of the conclusion. In any given standard
frames, regularity of the two consecutive doubles gives regularity
and all mixed jets of the target equation. -/
def T_9_12_gauged_module_triangle_v1 : Prop :=
  ∀ {E P ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (Q : P → IndependentOperatorTuple ι) (μ : E → P) (x : E → MPt) (i j l : ι)
    (Gi Ψi Gj Ψj Gl Ψl f h m : P → F1PhasePt → F1PhasePt)
    (Ai ki Aj kj Al kl A B C : P → F1ZSym → F1ZSym)
    (T₁ T₂ T₃ U₁ U₂ U₃ Ct : P → F1ZSym)
    (Δ : Set E) (Yi Yj Yl : Set H3ModQ)
    (D I : Set F1PhasePt),
    let O := fun z => Q (μ z)
    let Zi := h1SymbolCone Yi
    let Zj := h1SymbolCone Yj
    let Zl := h1SymbolCone Yl
    let Φ := h912OldPhaseV1 Q
    let φ := h912OldOpV1 Q
    let act := fun z => h912RechartActV1 (O z) (x z) i (Ai (μ z))
    let actJ := fun z => h912RechartActV1 (O z) (x z) j (Aj (μ z))
    let tr := fun z => (O z).tauMod (x z)
    let a := fun z v => act z (f1ZAdjoint 0 (T₁ (μ z))) (tr z i j v)
    let b := fun z v => actJ z (f1ZAdjoint 0 (T₂ (μ z))) (tr z j l v)
    let c := fun z v => act z (f1ZAdjoint 0 (T₃ (μ z))) (tr z i l v)
    let Cs := fun p => ki p ((Q p).COp i j l)
    let R := fun p => f1ZProd 0 0 (U₁ p) (A p (U₂ p))
    let X' := fun p => f1ZProd 0 0 (R p) (Ct p)
    let Y' := fun p => f1ZProd 0 0 (Cs p) (U₃ p)
    let gauges := fun (p : P) (u v : ι) (Ψ G' Ψ' t : P → F1PhasePt → F1PhasePt)
        (k A' k' H : P → F1ZSym → F1ZSym) (W : Set F1PhasePt) (T U : P → F1ZSym) =>
      ∃ Ω X J S Z N Ω' X₀ J₀ S₀ Z₀ N₀,
        h912GaugedEdgeV1 Ω X J S Z N Ψ (Φ u v) G' Ψ' t k (φ u v) A' k' H U ∧
        p ∈ Ω ∧ W ⊆ Z ∧
        h912GaugedEdgeV1 Ω' X₀ J₀ S₀ Z₀ N₀ Ψ (Φ u v) G' Ψ' t k (φ u v) A' k' H T ∧
        p ∈ Ω' ∧ W ⊆ Z₀ ∧ IsOpen S₀ ∧ f1IsConic S₀ ∧ MapsTo (t p) W S₀
    ∀ {Bi Si Vi Ni Wi Ω X J M Z N Bt St Dt},
      h912InverseEdgeV1 Bi Si Vi Ni Wi Gi Ψi Ai ki →
      h912RechartedEdgeV1 Ω X J M Z N Ψi (Φ i j) Gj Ψj ki (φ i j) Aj kj →
      h912ForwardEdgeV1 Bt St Dt f A →
      IsOpen Δ → IsOpen Yi → IsOpen Yj → IsOpen Yl →
      IsOpen D → f1IsConic D → IsOpen I → f1IsConic I →
      D ⊆ Z → D ⊆ Ni → D ⊆ Dt → I ⊆ N → I ⊆ St → M ⊆ Vi →
      (∀ z ∈ Δ,
        let p := μ z
        p ∈ Bi ∧ p ∈ Ω ∧ p ∈ Bt ∧
        EqOn (h912RechartPhaseV1 Ψi (Φ i j) Gj p) (f p) D ∧ MapsTo (f p) D I ∧
        M ⊆ (O z).OOp i j ∧
        OpIsLocallyStandardModuleAtV2 (O z) (x z) ∧
        OpModOvPair (O z) (x z) i j Zj Zi ∧ OpModOvPair (O z) (x z) j i Zi Zj ∧
        OpModOvPair (O z) (x z) j l Zl Zj ∧ OpModOvPair (O z) (x z) i l Zl Zi ∧
        (∃ L, OpModDomLiftsInto (O z) (x z) i L Zi ∧ L ⊆ Wi ∧ MapsTo (Gi p) L D) ∧
        OpModDomLiftsInto (O z) (x z) j J Zj ∧
        (∀ y ∈ Zj, Gj p (h1SymbolSkyLift (O z) (x z) j y) ∈ I) ∧
        gauges p i j Ψi Gj Ψj f ki Aj kj A D T₁ U₁ ∧
        gauges p j l Ψj Gl Ψl h kj Al kl B I T₂ U₂ ∧
        gauges p i l Ψi Gl Ψl m ki Al kl C D T₃ U₃ ∧
        f1ZIsAnalytic 0 D (Cs p) ∧ g5IsNormalizedUnitary D (Ct p) ∧ f1ZEqOn D (X' p) (Y' p) ∧
        ∀ d v, opModIsAnalytic d Zl v →
          opModEqOn Zi (tr z i j (tr z j l v)) (act z (Cs p) (tr z i l v))) →
      (∀ z ∈ Δ,
        let p := μ z
        f1ZEqOn D (T₁ p) (U₁ p) ∧ f1ZEqOn I (T₂ p) (U₂ p) ∧ f1ZEqOn D (T₃ p) (U₃ p) ∧
        g5IsNormalizedUnitary D (R p) ∧
        h4IsOpModSemiOn I Zj Zi (actJ z) (act z) (A p) (a z) ∧
        ∀ d v, opModIsAnalytic d Zl v →
          let n := tr z i j (tr z j l v)
          let u := a z (b z v)
          let w := act z (Ct p) (c z v)
          opModIsAnalytic d Zj (b z v) ∧ opModIsAnalytic d Zi (c z v) ∧
          opModIsAnalytic d Zi u ∧ opModIsAnalytic d Zi w ∧
          opModEqOn Zi n (act z (R p) u) ∧ opModEqOn Zi n (act z (Y' p) (c z v)) ∧
          opModEqOn Zi n (act z (X' p) (c z v)) ∧ opModEqOn Zi u w) ∧
      ∀ (F G H : E → OpModSec → OpModSec),
        (∀ z ∈ Δ, ∃ q V r t ψ K F',
          Yi ⊆ V ∧ H1ChosenStraighteningV1 (O z) (x z) i q V r t ψ K (F z) F') →
        (∀ d (v : E → OpModSec), (∀ z ∈ Δ, opModIsAnalytic d Zj (v z)) →
          h4JointModuleFamilyV1 Δ Yj d (fun z => G z (v z)) →
          h4JointModuleFamilyV1 Δ Yi d (fun z => F z (a z (v z)))) →
        (∀ d (v : E → OpModSec), (∀ z ∈ Δ, opModIsAnalytic d Zl (v z)) →
          h4JointModuleFamilyV1 Δ Yl d (fun z => H z (v z)) →
          h4JointModuleFamilyV1 Δ Yj d (fun z => G z (b z (v z)))) →
        ∀ d (v : E → OpModSec), (∀ z ∈ Δ, opModIsAnalytic d Zl (v z)) →
          h4JointModuleFamilyV1 Δ Yl d (fun z => H z (v z)) →
          let lhs := fun z => F z (a z (b z (v z)))
          let rhs := fun z => F z (act z (Ct (μ z)) (c z (v z)))
          (∀ z ∈ Δ, opModEqOn Zi (lhs z) (rhs z)) ∧
          h4JointModuleFamilyV1 Δ Yi d lhs ∧ h4JointModuleFamilyV1 Δ Yi d rhs ∧
          ∀ (δ : ℤ) (n : ℕ) (y : E × H3ModPt), y ∈ Δ ×ˢ h3ConeDom Yi →
            h5JetEq n y (fun u => lhs u.1 δ (u.2.1 0,u.2.1 1) u.2.2)
              (fun u => rhs u.1 δ (u.2.1 0,u.2.1 1) u.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
