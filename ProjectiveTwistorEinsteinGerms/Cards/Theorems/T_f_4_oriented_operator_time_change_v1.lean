module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Time scaling of the normal transport and its coherent descent, with the same
initial symbol, reference maps, inverse transport and normalized triple unit. -/
def T_f_4_oriented_operator_time_change_v1 : Prop :=
  (∀ (e : ℂ) (H : F1PhasePt → ℂ),
    f1OfDrop 1 (f1SkewLift (fun q => e * H q)) = f1ZSmul e (f1OfDrop 1 (f1SkewLift H))) ∧
  ∀ (ι : Type) [DecidableEq ι] (isFwd : ι → ι → Bool)
    (ref : ι → ι → F1ZSym → F1ZSym),
    (∀ i j e P, ref i j (f1ZSmul e P) = f1ZSmul e (ref i j P)) →
    ∀ (B : ι → ι → ℂ → F1ZSym)
      (Φ Ψ : ι → ι → ℂ → F1PhasePt → F1PhasePt) (e : ℂ),
      let B_e := fun i j s => f1ZSmul e (B i j (s * e))
      let Φ_e := fun i j s => Φ i j (s * e)
      let Ψ_e := fun i j s => Ψ i j (s * e)
      let φ := f4OrientedOverlapMap isFwd ref B Φ Ψ
      let φ_e := f4OrientedOverlapMap isFwd ref B_e Φ_e Ψ_e
      let G := f4OrientedGen isFwd ref B Φ Ψ
      let G_e := f4OrientedGen isFwd ref B_e Φ_e Ψ_e
      let C := fun i j l => f4NegUnitZ (fun b => f4TripleGen
        (φ i j b 1) (φ j l b 1) (φ l i b 1) (G i j b) (G j l b) (G i l b))
      let C_e := fun i j l => f4NegUnitZ (fun b => f4TripleGen
        (φ_e i j b 1) (φ_e j l b 1) (φ_e l i b 1) (G_e i j b) (G_e j l b) (G_e i l b))
      (∀ i j s m P, φ_e i j s m P = φ i j (s * e) m P) ∧
      (∀ i j s, G_e i j s = f1ZSmul e (G i j (s * e))) ∧
      ∀ i j l s, C_e i j l s = C i j l (s * e)

end ProjectiveTwistorEinsteinGerms.Cards

end
