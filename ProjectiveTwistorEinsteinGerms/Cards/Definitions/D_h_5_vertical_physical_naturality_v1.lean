module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_vertical_density_evaluation_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Filter
open scoped Topology

/-- The actual coordinates of the compact incidence and its calibrated lift. -/
def h5IncidencePoint {ι : Type} (C : CalibratedAffineTuple ι) (a b : Bool) (i : ι)
    (p : MPt × (ℂ × ℂ)) : Fin 5 → ℂ :=
  atlasCoord C.phi (C.Q p.1 a b p.2) i

def h5IncidenceClock {ι : Type} (C : CalibratedAffineTuple ι) (a b : Bool) (i : ι)
    (p : MPt × (ℂ × ℂ)) : ℂ :=
  C.tau p.1 a b p.2 i

/-- The target data at the actual image of the source mark. Recentring is a
translation of the base of the given compact lift, and leaves its contact
atlas, angular coordinates and affine fibre coordinates in place. -/
def h5CalibratedTargetAt {ι : Type} (D : CalibratedAffineTuple ι) (g : MetricField) (x₀ : MPt) : Prop :=
  let E := calibratedAffineBasePullback (fun x => x + x₀) D
  IsSkyIncidence E.U E.O E.phi E.alpha E.c E.Q ∧
    IsCalibratedAffineSkyLift E.O E.phi E.c E.Q E.a E.tau ∧
    CalibratedAffineRecovers E (fun x => g (x + x₀))

/-- Naturality in actual charts. The base component of the lift is the given
physical map. Both the angular lift and the affine law are statements about
the two actual incidence maps on a neighborhood of the compared point. -/
def HasH5VerticalPhysicalNaturality {ι κ : Type}
    (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (gS gT : MetricField) (h : CalibratedAffineHom ι κ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (q : ℂ × ℂ) (i : ι),
    AtlasInChart C.O (C.Q x a b q) i →
    let P := h5IncidencePoint C a b i
    let τ := h5IncidenceClock C a b i
    let y := P (x,q)
    let f := fun z => atlasCoord D.phi (h.f (i,z))
    y ∈ h.Vsrc i →
    ∀ (A B : Bool) (Q : ℂ × ℂ) (j : κ),
      AtlasSame D.O D.phi (D.Q (h.base x) A B Q) (j,f y j) →
      AtlasInChart D.O (h.f (i,y)) j →
      let P' := h5IncidencePoint D A B j
      let τ' := h5IncidenceClock D A B j
      let u := h.unit i j y
      let V := h5VerticalDensityEval C gS x a b q i
      let V' := h5VerticalDensityEval D gT (h.base x) A B Q j
      u ≠ 0 ∧
      ∃ (η : MPt × (ℂ × ℂ) → ℂ × ℂ) (v v' : MPt × (ℂ × ℂ)),
        let Ψ := fun p => (h.base p.1, η p)
        η (x,q) = Q ∧ DifferentiableAt ℂ Ψ (x,q) ∧
        (∀ᶠ p in 𝓝 (x,q),
          AtlasSame D.O D.phi (D.Q (h.base p.1) A B (η p)) (j,f (P p) j) ∧
          τ' (Ψ p) = (h.unit i j (P p))⁻¹ * τ p + h.shift i j (P p)) ∧
        fderiv ℂ P (x,q) v = 0 ∧ fderiv ℂ τ (x,q) v = 1 ∧ v.1 = V ∧
        fderiv ℂ P' (h.base x,Q) v' = 0 ∧ fderiv ℂ τ' (h.base x,Q) v' = 1 ∧ v'.1 = V' ∧
        fderiv ℂ Ψ (x,q) v = u⁻¹ • v' ∧
        fderiv ℂ h.base x V = u⁻¹ • V' ∧
        (∀ w, D.alpha j (f y j) (fderiv ℂ (fun z => f z j) y w) =
          u * C.alpha i y w)

end ProjectiveTwistorEinsteinGerms.Cards
end
