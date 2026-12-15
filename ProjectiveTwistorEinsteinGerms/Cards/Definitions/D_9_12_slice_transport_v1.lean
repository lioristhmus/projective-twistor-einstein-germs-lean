module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- Transverse position and projected sky covector in the ordered slice frame. -/
def thm912SliceCodeV1 (e : Fin 4 ≃ Index) (x : MPt) (K : Index → ℂ) : P9Pt :=
  ![x (e 0), x (e 1), K (e 1) / K (e 0), K (e 2) / K (e 0), x (e 2)]

/-- J.6, H.4. Read a single old incidence in the two atlases of an actual
comparison. The intermediate label l allows the source neighborhood of h
to be a refinement. The same target sky point realizes the graph, its
inverse, the clock and all tangent directions. The target components use
the transported frame. The slice is labelled by its source coordinates x. -/
def Thm912SliceMatchV1 {ι κ : Type}
    (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) (a b : Bool) (i l : ι) (j : κ)
    (x : MPt) (z : ℂ × ℂ) : Prop :=
  let q := C.Q x a b z
  let y := atlasCoord C.phi q i
  let w := atlasCoord C.phi q l
  let μ := h.unit l j w * C.c i l y
  let k := fun v => skyKod C.phi C.alpha C.Q x v a b z i
  AtlasInChart C.O q i ∧ AtlasInChart C.O q l ∧
  AtlasSame C.O C.phi (i,y) (l,w) ∧ w ∈ h.Vsrc l ∧
  AtlasInChart D.O (h.f (l,w)) j ∧ μ ≠ 0 ∧
  ∃ (a' b' : Bool) (z' : ℂ × ℂ),
    let q' := D.Q (h.base x) a' b' z'
    let k' := fun v => skyKod D.phi D.alpha D.Q (h.base x)
      (fderiv ℂ h.base x v) a' b' z' j
    AtlasSame D.O D.phi (h.f (l,w)) q' ∧ AtlasInChart D.O q' j ∧
    AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f q q' ∧
    AtlasMapsTo D.O D.phi C.O C.phi h.Vtgt h.fInv q' q ∧
    D.tau (h.base x) a' b' z' j =
      (h.unit l j w)⁻¹ * ((C.c i l y)⁻¹ * C.tau x a b z i + C.a i l y) + h.shift l j w ∧
    (∀ v, k' v = μ * k v) ∧
    ∀ e : Fin 4 ≃ Index,
      thm912SliceCodeV1 e x (fun t => k' (Pi.single t 1)) =
        thm912SliceCodeV1 e x (fun t => k (Pi.single t 1)) ∧
      (k' (Pi.single (e 0) 1))⁻¹ * μ = (k (Pi.single (e 0) 1))⁻¹

/-- The refinement and target labels are fixed throughout a germ in both
base point and sky angle. This germ can be read along a transverse section. -/
def Thm912SliceTransportV1 {ι κ : Type}
    (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) : Prop :=
  ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 a b z₀) i →
    ∃ (l : ι) (j : κ), ∀ᶠ n : MPt × (ℂ × ℂ) in 𝓝 (0,z₀),
      Thm912SliceMatchV1 C D h a b i l j n.1 n.2

/-- Objectwise comparisons for the SAME prechosen root and canonical model.
All affine legs, including the quantizer of the canonical affine object,
are read in both directions. The validity clause records the actual
rooted operator factorization and literal identity base maps. -/
def Thm912SharedSliceTransportAtV1 (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ (Λ : ℂ) {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
    let B := β Λ O root hO
    let M := Can Λ B.gE B.hgE
    let C := opToCalibratedAffine O
    let F := opToCalibratedAffine B.data.Q_FO
    let Q := opToCalibratedAffine M.Q_can
    IsValidJ6eObjectBetaEntry Λ O root Can B ∧
    Thm912SliceTransportV1 C F B.data.h_FO_to ∧
    Thm912SliceTransportV1 F C B.data.h_FO_from ∧
    Thm912SliceTransportV1 C M.C_can B.data.h_theta ∧
    Thm912SliceTransportV1 M.C_can C B.data.h_thetaInv ∧
    Thm912SliceTransportV1 M.C_can Q M.h_can_to ∧
    Thm912SliceTransportV1 Q M.C_can M.h_can_from ∧
    Thm912SliceTransportV1 F Q B.data.h_Qtheta ∧
    Thm912SliceTransportV1 Q F B.data.h_QthetaInv ∧
    Thm912SliceTransportV1 C Q B.data.h_beta ∧
    Thm912SliceTransportV1 Q C B.data.h_betaInv

end ProjectiveTwistorEinsteinGerms.Cards
end
