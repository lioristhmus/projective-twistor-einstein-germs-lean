module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_projective_parent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- The actual degree-zero germ at the unit representative of an angular point.
Only the point in a given compatible conic parent is being chosen here. -/
def h1FixedAnchorGermV1 {ι : Type} {Q : IndependentOperatorTuple ι} {i : ι}
    {U : Set F1PhasePt} {V : Set H3ModQ} (L : OpModDomLiftsInto Q 0 i U (h1SymbolCone V))
    (q : ℂ × ℂ) (hq : (![q.1,q.2] : H3ModQ) ∈ V)
    (v : H1SymbolSection (h1SymbolCone V)) : H1RootGermV1 Q 0 i (q,1) :=
  Quot.mk _ ⟨U,h1SymbolCone V,L,⟨hq,one_ne_zero⟩,v⟩

/-- Fixed-sky data of H.1 on the given independent operator itself. The given
holomorphic line identification is expressed in the local frames of the relative
root, on actual degree-zero angular germs. Linearity is stated on representatives
because this quotient API does not equip the germs with module typeclasses.
Neither the cone read nor a choice of standardization is data of the calibration. -/
structure H1FixedAngularSymbolCalibrationV1 {ι : Type} (Λ : ℂ)
    (Q : IndependentOperatorTuple ι) where
  original : IsIndependentOperatorObjectV2 Λ Q
  read : ∀ i (q : ℂ × ℂ), H1RootGermV1 Q 0 i (q,1) → ℂ
  read_bijective : ∀ i q, (q,(1 : ℂ)) ∈ Q.modDom 0 i → Function.Bijective (read i q)
  read_add : ∀ i q (a b : H1RootGermRepV1 Q 0 i (q,1)),
    ∀ (hab : opModIsAnalytic 0 a.W (opModAdd a.rep.val b.rep.val)),
      b.W = a.W → b.U = a.U →
      read i q (Quot.mk _ ⟨a.U,a.W,a.lift,a.at_point,⟨opModAdd a.rep.val b.rep.val,hab⟩⟩) =
        read i q (Quot.mk _ a) + read i q (Quot.mk _ b)
  read_smul : ∀ i q (a : H1RootGermRepV1 Q 0 i (q,1)) (m : ℂ)
    (hm : opModIsAnalytic 0 a.W (opModSmul m a.rep.val)),
      read i q (Quot.mk _ ⟨a.U,a.W,a.lift,a.at_point,⟨opModSmul m a.rep.val,hm⟩⟩) =
        m * read i q (Quot.mk _ a)
  read_holomorphic : ∀ i U V (L : OpModDomLiftsInto Q 0 i U (h1SymbolCone V))
    (v : H1SymbolSection (h1SymbolCone V)),
      ∃ f : H3ModQ → ℂ, AnalyticOnNhd ℂ f V ∧
        ∀ w (hη : (![w 0,w 1] : H3ModQ) ∈ V),
          f w = read i (w 0,w 1) (h1FixedAnchorGermV1 L (w 0,w 1) hη v)
  angular_transition : ∀ i j Uᵢ Uⱼ Wᵢ Wⱼ
    (Lᵢ : OpModDomLiftsInto Q 0 i Uᵢ Wᵢ) (Lⱼ : OpModDomLiftsInto Q 0 j Uⱼ Wⱼ),
    OpModOvPair Q 0 i j Wⱼ Wᵢ →
    ∀ (q : ℂ × ℂ), let q' := p1p1Coord (Q.modPatch i) (Q.modPatch j) q
    ∀ (hᵢ : (q,(1 : ℂ)) ∈ Wᵢ) (hⱼ : (q',(1 : ℂ)) ∈ Wⱼ)
      (v : H1SymbolSection Wⱼ) (hv : opModIsAnalytic 0 Wᵢ (Q.tauMod 0 i j v.val)),
      read i q (Quot.mk _ ⟨Uᵢ,Wᵢ,Lᵢ,hᵢ,⟨Q.tauMod 0 i j v.val,hv⟩⟩) =
        Q.rootTrans i j 0 (Q.modPatch i).1 (Q.modPatch i).2 q *
          read j q' (Quot.mk _ ⟨Uⱼ,Wⱼ,Lⱼ,hⱼ,v⟩)
  squareCoord : ι → H3ModQ → ℂ
  square_local : ∀ i p, p ∈ Q.modDom 0 i →
    (squareCoord i (h1ProjectiveAngleV1 p) ≠ 0 ∧
      AnalyticAt ℂ (squareCoord i) (h1ProjectiveAngleV1 p))
  square_transition : ∀ i j p, p ∈ opModDomOv Q 0 i j →
    let σ := Q.modPatch i
    let τ := Q.modPatch j
    let q := p1p1Coord σ τ p.1
    Q.rootSquareId i j 0 σ.1 σ.2 p.1 * squareCoord i (h1ProjectiveAngleV1 p) =
      h1RootRelJacV1 σ τ p.1 * squareCoord j ![q.1,q.2]
  baseFrame : ι → ℂ
  baseFrame_ne : ∀ i, baseFrame i ≠ 0
  baseFrame_transition : ∀ i j, Q.baseCanonFactor i j 0 * baseFrame i = baseFrame j

/-- The square of an actual calibrated angular symbol, in the relative
canonical frame. The passive canonical factor is kept separately. -/
def h1FixedSymbolRelativeSquareV1 {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    (A : H1FixedAngularSymbolCalibrationV1 Λ Q) (i : ι) (q : ℂ × ℂ)
    (v : H1RootGermV1 Q 0 i (q,1)) : ℂ :=
  A.squareCoord i ![q.1,q.2] * A.read i q v ^ 2

end ProjectiveTwistorEinsteinGerms.Cards

end
