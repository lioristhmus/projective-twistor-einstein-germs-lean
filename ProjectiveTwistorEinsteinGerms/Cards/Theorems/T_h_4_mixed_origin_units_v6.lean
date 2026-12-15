module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_gauge_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology

/-- H.4, first overlap identity for two presentations. The vertical
quantizers and the two original horizontal arrows are fixed before
shrinking. The Z arrow needs only forward transport. The classical
square is required to commute as a joint germ.
The four intermediate restrictions and both complete operator words
act on every compatible subwindow. The same normalized unit compares
the words there in every order and for analytic families with all jets.
Uniqueness is local and the jet equations persist for representatives
agreeing on any smaller product. -/
def T_h_4_mixed_origin_units_v6 : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {Δi Δj Δo Δz : Set D} {Ai Bi Aj Bj Ao Bo Az Bz : Set F1PhasePt}
    {gi si gj sj fo ro fz : D → F1PhasePt → F1PhasePt}
    {ki li kj lj φo ψo φz : D → F1ZSym → F1ZSym},
    H3ConicPairV5 Δi Ai Bi gi si ki li →
    H3ConicPairV5 Δj Aj Bj gj sj kj lj →
    H3ConicPairV5 Δo Ao Bo fo ro φo ψo →
    h912ForwardEdgeV1 Δz Bz Az fz φz →
    ∀ b ∈ Δi, b ∈ Δj → b ∈ Δo → b ∈ Δz →
    ∀ z ∈ Ai, z ∈ Ao → gi b z ∈ Bi → gi b z ∈ Az →
    fo b z ∈ Aj → fo b z ∈ Bo → gj b (fo b z) ∈ Bj →
    (∀ᶠ x : D × F1PhasePt in 𝓝 (b,z), fz x.1 (gi x.1 x.2) = gj x.1 (fo x.1 x.2)) →
    ∃ (Δ : Set D) (A M N S : Set F1PhasePt) (T : D → F1ZSym),
      b ∈ Δ ∧ Δ ⊆ Δi ∧ Δ ⊆ Δj ∧ Δ ⊆ Δo ∧ Δ ⊆ Δz ∧
      z ∈ A ∧ A ⊆ Ai ∩ Ao ∧ M ⊆ Bi ∩ Az ∧ N ⊆ Aj ∩ Bo ∧ S ⊆ Bj ∩ Bz ∧
      h912ForwardEdgeV1 Δ M A gi ki ∧ h912ForwardEdgeV1 Δ S M fz φz ∧
      h912ForwardEdgeV1 Δ N A fo φo ∧ h912ForwardEdgeV1 Δ S N gj kj ∧
      (∀ p ∈ Δ, ∀ q ∈ A, fz p (gi p q) = gj p (fo p q)) ∧
      H4OriginGaugeV6 Δ S A (fun p q => fz p (gi p q))
        (fun p P => ki p (φz p P)) (fun p P => φo p (kj p P)) T ∧
      h912SymbolEquationV1 0 Δ A (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (T p)) (T p))
        (fun _ => f1ZOne) ∧
      h912SymbolEquationV1 0 Δ A (fun p => f1ZProd 0 0 (T p) (f1ZAdjoint 0 (T p)))
        (fun _ => f1ZOne) ∧
      ∀ L G, IsOpen L → L ⊆ Δ → IsOpen G → f1IsConic G → G ⊆ A →
        ∀ Q : D → F1ZSym, (∀ p ∈ L, f1ZEqOn G (Q p) (T p)) →
          h912SymbolEquationV1 0 L G T Q ∧ h912SymbolEquationV1 0 L G
            (fun p => f1ZAdjoint 0 (T p)) (fun p => f1ZAdjoint 0 (Q p))

end ProjectiveTwistorEinsteinGerms.Cards
end
