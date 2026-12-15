module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_vertical_physical_naturality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- The actual analytic normalization supplies the ray, hit and Cauchy data
on a refined overlap. In the same source chart, the optical velocity
converted by the stored density is transported by the actual physical
counit. The angular conditions specify the valid charts of that counit. -/
def HasH5ActualPhysicalVerticalBridge {ι κ : Type} (P : GenerationPresentation)
    (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart) (C : CalibratedAffineTuple ι)
    (D : CalibratedAffineTuple κ) (ref : ι → K5Chart)
    (gD : MetricField) (h : CalibratedAffineHom ι κ) : Prop :=
  match S with
  | (_,O,φ,α,c,Q,_,_,_,_,_) =>
    ∃ V : Set MPt, IsOpen V ∧ (0 : MPt) ∈ V ∧
      ∀ I J, ∀ z ∈ C.O I J,
        let i := ref I
        let j := ref J
        let τ := Y (.hitTime i j) z
        let σ := Y (.density false)
        ∃ (a b : Bool) (X : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → P9Pt)
          (U : Set ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ) (F : ℂ → P57Matrix ℂ)
          (unit : ℂˣ) (si sj : P9Pt → P57State ℂ),
          τ ∈ U ∧ IsTangentSkyGraph O φ α Q i z a b X w e f U G ∧
          IsOpticalFundamentalOn U (opticalPotential G) F ∧
          storedEval Y true (X 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
          storedEval Y true (X τ) =
            hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)) ∧
          (unit : ℂ) = c i j z ∧
          (∀ l, Y (.hit i j l) z = atlasCoord φ (Q (X τ) a b (w τ)) j l) ∧
          storedOptical Y i j false z =
            opticalHitMatrix (fun _ : P9Pt => unit) (fun _ => τ) (fun s _ => F s) z ∧
          p57Column (si z) = opticalCauchyJet (σ ∘ X) 0 ∧
          p57Column (si z) = (fun l => Y (.cauchy i l) z) ∧
          p57Column (sj (φ i j z)) = (fun l => Y (.cauchy j l) (φ i j z)) ∧
          ∀ s ∈ U, X s ∈ V → AtlasInChart C.O (C.Q (X s) a b (w s)) I →
            h5IncidencePoint C a b I (X s,w s) = z ∧
            (z ∈ h.Vsrc I →
              (∃ A B q, AtlasSame D.O D.phi (D.Q (h.base (X s)) A B q) (h.f (I,z))) ∧
              ∀ (A B : Bool) (q : ℂ × ℂ) (k : κ),
                AtlasSame D.O D.phi (D.Q (h.base (X s)) A B q) (k,atlasCoord D.phi (h.f (I,z)) k) →
                AtlasInChart D.O (h.f (I,z)) k →
                let u := h.unit I k z
                u ≠ 0 ∧
                D.tau (h.base (X s)) A B q k = u⁻¹ * C.tau (X s) a b (w s) I + h.shift I k z ∧
                fderiv ℂ h.base (X s) ((σ (X s)) ^ 2 • deriv X s) =
                  u⁻¹ • h5VerticalDensityEval D gD (h.base (X s)) A B q k)

end ProjectiveTwistorEinsteinGerms.Cards
end
