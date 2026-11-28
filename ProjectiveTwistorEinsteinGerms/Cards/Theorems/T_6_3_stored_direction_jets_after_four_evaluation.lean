module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter
open scoped Topology

/-- Substitute the two actual four-evaluation inverses after comparing
the old directions at fixed physical launch points. The spatial germ is
at the specified retained angle, which may lie on the bidisc boundary. -/
def T_6_3_stored_direction_jets_after_four_evaluation : Prop :=
  ∀ (N : ℕ), ∀ (i : K5Chart), ∀ (q : K5Dir), ∀ (Yf : ℂ → StoredRayTuple ℂ), ∀ (Yc : ℂ → StoredRayTuple ℂ), ∀ (Uf : ℂ × (Point × K5Dir) → K5Dir), ∀ (Uc : ℂ × (Point × K5Dir) → K5Dir), (let If := fun z : ℂ × Point => storedEval (Yf z.1) true z.2
    let Ic := fun z : ℂ × Point => storedEval (Yc z.1) true z.2
    let b : Point × K5Dir := (0,q)
    If (0,0) = 0 → AnalyticAt ℂ If (0,0) → AnalyticAt ℂ Ic (0,0) →
    AnalyticAt ℂ Uf (0,b) → AnalyticAt ℂ Uc (0,b) →
    (∀ᶠ x : Point in 𝓝 0, jetTruncVec N (fun ε => If (ε,x)) = jetTruncVec N (fun ε => Ic (ε,x))) →
    (∀ᶠ p : Point × K5Dir in 𝓝 b, jetTruncVec N (fun ε => Uf (ε,p)) = jetTruncVec N (fun ε => Uc (ε,p))) →
    (∀ᶠ z : ℂ × (Point × K5Dir) in 𝓝 (0,b),
      Uf (z.1,If (z.1,z.2.1),z.2.2) = fun j => Yf z.1 (.graphDirectionInverse i j) z.2) →
    (∀ᶠ z : ℂ × (Point × K5Dir) in 𝓝 (0,b),
      Uc (z.1,Ic (z.1,z.2.1),z.2.2) = fun j => Yc z.1 (.graphDirectionInverse i j) z.2) →
    ∀ᶠ p : Point × K5Dir in 𝓝 b, ∀ j,
      jetTrunc N (fun ε => Yf ε (.graphDirectionInverse i j) p) =
        jetTrunc N (fun ε => Yc ε (.graphDirectionInverse i j) p))

end ProjectiveTwistorEinsteinGerms.Cards
