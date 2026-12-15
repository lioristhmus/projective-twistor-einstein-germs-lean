module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A local inner comparison on each open conic subpair, also for families
on smaller parameter domains. The phase points from the output G to the
symbol source S. Both sides use the given totalizations. -/
structure h912GaugeLawV1 (Ω : Set E) (S G : Set F1PhasePt)
    (t : E → F1PhasePt → F1PhasePt) (L B : E → F1ZSym → F1ZSym)
    (U : E → F1ZSym) : Prop where
  sections : ∀ p ∈ Ω, ∀ V W, IsOpen V → f1IsConic V → V ⊆ S →
    IsOpen W → f1IsConic W → W ⊆ G → MapsTo (t p) W V →
    ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (L p P) (g5Ad (U p) m (B p P))
  families : ∀ Δ V W, IsOpen Δ → Δ ⊆ Ω → IsOpen V → f1IsConic V → V ⊆ S →
    IsOpen W → f1IsConic W → W ⊆ G → (∀ p ∈ Δ, MapsTo (t p) W V) →
    ∀ m P, f4FamilyIsAnalytic m Δ V P →
      h912SymbolEquationV1 m Δ W (fun p => L p (P p)) (fun p => g5Ad (U p) m (B p (P p)))

/-- A normalized comparison with an independent quantization on G.
X and S are the old and new symbol sources. Uniqueness only tests
order-zero sections, on any smaller target W and its local sources.
The comparison with the old equation uses the original inverse at j. -/
structure h912GaugedEdgeV1 (Ω : Set E) (X J S G N : Set F1PhasePt)
    (Ψi Φ Gj Ψj t : E → F1PhasePt → F1PhasePt)
    (ki φ Aj kj φt : E → F1ZSym → F1ZSym) (U : E → F1ZSym) : Prop where
  symbol : f4FamilyIsAnalytic 0 Ω G U
  adjoint : f4FamilyIsAnalytic 0 Ω G (fun p => f1ZAdjoint 0 (U p))
  normalized : ∀ p ∈ Ω, g5IsNormalizedUnitary G (U p)
  left : h912SymbolEquationV1 0 Ω G
    (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (U p)) (U p)) (fun _ => f1ZOne)
  right : h912SymbolEquationV1 0 Ω G
    (fun p => f1ZProd 0 0 (U p) (f1ZAdjoint 0 (U p))) (fun _ => f1ZOne)
  inner : h912GaugeLawV1 Ω S G t (h912RechartOpV1 ki φ Aj) φt U
  comparison : h912GaugeLawV1 Ω X G (fun p q => Φ p (Ψi p q))
    (fun p P => ki p (φ p P)) (fun p P => φt p (kj p P)) U
  unique : ∀ p ∈ Ω, ∀ W, IsOpen W → f1IsConic W → W ⊆ G →
    ∀ Q, g5IsNormalizedUnitary W Q →
    (∀ V, IsOpen V → f1IsConic V → V ⊆ S → MapsTo (t p) W V →
      ∀ P, f1ZIsAnalytic 0 V P →
        f1ZEqOn W (h912RechartOpV1 ki φ Aj p P) (g5Ad Q 0 (φt p P))) →
    f1ZEqOn W Q (U p)
  oldUnique : ∀ p ∈ Ω, ∀ {Bj Sj Uj Vj Wj},
    h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj → p ∈ Bj → J ⊆ Uj → N ⊆ Vj →
    ∀ W, IsOpen W → f1IsConic W → W ⊆ G →
    ∀ Q, g5IsNormalizedUnitary W Q →
    (∀ V, IsOpen V → f1IsConic V → V ⊆ J → MapsTo (fun q => Φ p (Ψi p q)) W V →
      ∀ P, f1ZIsAnalytic 0 V P →
        f1ZEqOn W (ki p (φ p P)) (g5Ad Q 0 (φt p (kj p P)))) →
    f1ZEqOn W Q (U p)

end ProjectiveTwistorEinsteinGerms.Cards
end
