module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- At a retained physical endpoint, pull a given finite slit calibration
back to the full incidence of the selected operator labels. The extra
labels are the finite pairs of a selected chart and an original root chart.
The root readings, square and canonical base factors use the object's
original transitions; the flat framing is the original one. -/
def T_h_4c2c_moving_retained_incidence_root_atlas_v1 : Prop :=
  ∀ {ι α ν : Type} [Fintype α] [Fintype ν]
    {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (ref : ν → ι) (x₀ : MPt → MPt) {retain : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x₀ retain),
    x₀ 0 = x →
    IsIndependentOperatorObjectV2 Lam O → h4HasLocalSkyModuleDataV1 O x →
    (∀ a, 0 ∈ C.X a → ∀ V, IsOpen V → V ⊆ C.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone V) v →
        opModIsAnalytic 0 (h1SymbolCone V) (C.standard a 0 v)) ∧
      (∀ c v, opModIsAnalytic 0 (h1SymbolCone V) v →
        opModEqOn (h1SymbolCone V) (C.standard a 0 (opModSmul c v))
          (opModSmul c (C.standard a 0 v))) ∧
      ∀ v w, opModIsAnalytic 0 (h1SymbolCone V) v → opModIsAnalytic 0 (h1SymbolCone V) w →
        opModEqOn (h1SymbolCone V) v w →
        opModEqOn (h1SymbolCone V) (C.standard a 0 v) (C.standard a 0 w)) →
    let χ := fun i j (q : H3ModQ) =>
      h1ProjectiveAngleV1 (p1p1Coord (O.modPatch i) (O.modPatch j) (q 0,q 1),1)
    let r := fun i j (q : H3ModQ) => O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)
    let r₂ := fun i j (q : H3ModQ) => O.rootSquareId i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)
    let b := fun i j => O.baseCanonFactor i j x
    let J := fun i j (q : H3ModQ) => h1RootRelJacV1 (O.modPatch i) (O.modPatch j) (q 0,q 1)
    let Ov := fun i j => {q : H3ModQ | ((q 0,q 1), (1 : ℂ)) ∈ opModDomOv O x i j}
    (∀ i j, AnalyticOnNhd ℂ (r i j) (Ov i j)) →
    (∀ i j q, q ∈ Ov i j → r i j q ^ 2 = r₂ i j q ∧ b i j ≠ 0 ∧
      O.totalCanonCocycle i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1) = r₂ i j q * b i j) →
    (∀ (i j k : ι) (q : H3ModQ), ((q 0,q 1), (1 : ℂ)) ∈ opModDom3 O x i j k →
      b i j * b j k = b i k) →
    (∀ n (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x (ref n) →
      ∃ (a : α) (z : H3ModQ), 0 ∈ C.X a ∧ z ∈ C.V a ∧
        P1P1Same (O.modPatch (ref n)).1 (O.modPatch (ref n)).2 (q 0,q 1)
          (O.modPatch (C.index a)).1 (O.modPatch (C.index a)).2 (z 0,z 1)) →
    let retain' : MPt → ι → H3ModQ → Prop := fun _ i q =>
      (∃ n, ref n = i) ∧ ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x i
    ∃ N : H1SlitProjectiveCalibrationAtlasV1 (α := ν × α) (fun _ => O) (fun _ => x) retain',
      (∀ n a, N.index (n,a) = ref n) ∧
      (∀ n a, N.V (n,a) = {q ∈ Ov (ref n) (C.index a) | χ (ref n) (C.index a) q ∈ C.V a}) ∧
      (∀ n a s, s ∈ N.X (n,a) ↔ 0 ∈ C.X a ∧ (N.V (n,a)).Nonempty) ∧
      (∀ s, N.flat s = C.flat 0) ∧
      (∀ n a s, ∀ _hs : s ∈ N.X (n,a), ∀ q ∈ N.V (n,a),
        let i := ref n
        let j := C.index a
        (N.line (n,a)).frame.line (s,q) 1 = r i j q * (C.line a).frame.line (0,χ i j q) 1 ∧
        r₂ i j q * (N.line (n,a)).frame.relativeSquare (s,q) = J i j q * (C.line a).frame.relativeSquare (0,χ i j q) ∧
        b i j * (N.line (n,a)).frame.baseFrame s = (C.line a).frame.baseFrame 0) ∧
      (∀ n a s v d q t, N.standard (n,a) s v d q t =
        C.standard a 0 (O.tauMod x (C.index a) (ref n) v) d
          (p1p1Coord (O.modPatch (ref n)) (O.modPatch (C.index a)) q) t) ∧
      (∀ n a s (hs : s ∈ N.X (n,a)) (p q : (ℂ × ℂ) × ℂ)
        (hp : p ∈ h1SymbolCone (N.V (n,a))) (hq : q ∈ h1SymbolCone (C.V a))
        (hX : (0 : MPt) ∈ C.X a),
        p1p1Coord (O.modPatch (ref n)) (O.modPatch (C.index a)) p.1 = q.1 →
        ∀ (v : H1RootGermRepV1 O (x₀ 0) (C.index a) q)
          (w : H1RootGermRepV1 O x (N.index (n,a)) p),
        w.rep.val = O.tauMod x (ref n) (C.index a) v.rep.val →
        h1GermAngularReadV1 (N.line (n,a)) s hs p hp (Quot.mk _ w) =
          r (ref n) (C.index a) (h1ProjectiveAngleV1 p) *
            h1GermAngularReadV1 (C.line a) 0 hX q hq (Quot.mk _ v)) ∧
      (∀ n a s, ∀ _hs : s ∈ N.X (n,a), ∀ V, IsOpen V → V ⊆ N.V (n,a) →
        (∀ v, opModIsAnalytic 0 (h1SymbolCone V) v →
          opModIsAnalytic 0 (h1SymbolCone V) (N.standard (n,a) s v)) ∧
        ∀ c v, opModIsAnalytic 0 (h1SymbolCone V) v →
          opModEqOn (h1SymbolCone V) (N.standard (n,a) s (opModSmul c v))
            (opModSmul c (N.standard (n,a) s v)))

end ProjectiveTwistorEinsteinGerms.Cards

end
