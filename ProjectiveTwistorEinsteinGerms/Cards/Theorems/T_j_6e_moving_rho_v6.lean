module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical
set_option maxRecDepth 6000

/-- H.4 and J.6 at nearby marks. The affine maps themselves are unchanged.
The six rooted legs have a normalized comparison with every alternative
over the same base germ, with chart changes on the actual common domain.
The central triangle uses exactly the assigned legs. One neighborhood
works for any list of marks and any original slit roots on them. -/
def T_j_6e_moving_rho_v6 : Prop :=
  let face := fun {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
      (A : J6eFixedMarkLegData Lam O1 O2) =>
    IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT A ∧
    ∀ (h' : CalibratedAffineHom ι κ) (g' : CalibratedAffineHom κ ι)
      (B : J6eFixedMarkLegData Lam O1 O2),
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h' →
      h.base =ᶠ[𝓝 (0 : MPt)] h'.base →
      IsValidJ6eFixedMarkLegData Lam O1 O2 h' g' oldS oldT B →
      let mA := A.m
      let nA := A.n
      let mB := B.m
      let nB := B.n
      let O1_A := A.srcObj
      let O2_A := A.tgtObj
      let O1_B := B.srcObj
      let O2_B := B.tgtObj
      let r1A := A.srcRef
      let r2A := A.tgtRef
      let r1B := B.srcRef
      let r2B := B.tgtRef
      let c1 := A.cTo
      let c2 := B.cTo
      ∃ (mC nC : ℕ)
        (O1_C : IndependentOperatorTuple (Fin mC)) (O2_C : IndependentOperatorTuple (Fin nC))
        (p1A : Fin mC → Fin mA) (p2A : Fin nC → Fin nA) (p1B : Fin mC → Fin mB) (p2B : Fin nC → Fin nB)
        (c1_C c2_C : OpPhysicalComparison (Fin mC) (Fin nC))
        (kSC kTC : ℕ)
        (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ : MPt => O1_C)
          (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
        (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ : MPt => O2_C)
          (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom 0 b))
        (h1C0 : c1_C.affHom.base 0 = 0) (h2C0 : c2_C.affHom.base 0 = 0),
        IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
        IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
        IsOpFiniteRefinementV2 O1 O1_C (r1A ∘ p1A) ∧ IsOpFiniteRefinementV2 O2 O2_C (r2A ∘ p2A) ∧
        c1_C.spin = 1 ∧ c2_C.spin = 1 ∧
        c1_C.affHom.base = c1.affHom.base ∧ c2_C.affHom.base = c2.affHom.base ∧
        (∀ a b, opCompDtgt O1_C O2_C c1_C.affHom a b ⊆
          opCompDtgt O1_A O2_A c1.affHom (p1A a) (p2A b)) ∧
        (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
        (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
        (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
        j6eChartChangeDomainGuard O1 O2 O1_B O2_B c2.affHom O1_C O2_C c2_C.affHom
          (r1A ∘ p1A) (r1B ∘ p1B) (r2A ∘ p2A) (r2B ∘ p2B) p1B p2B ∧
        (∀ a b, c2_C.kOp a b =
          O2.phiOp (r2A (p2A b)) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
            O1.phiOp (r1B (p1B a)) (r1A (p1A a))) ∧
        (∀ a1 a2 b1 b2, c2_C.TOp a1 a2 b1 b2 =
          j6eChartChangeTOp O1 O2 c2
            (r1A (p1A a1)) (r1A (p1A a2)) (r1B (p1B a1)) (r1B (p1B a2))
            (r2A (p2A b1)) (r2A (p2A b2)) (r2B (p2B b1)) (r2B (p2B b2))
            (p1B a1) (p1B a2) (p2B b1) (p2B b2)) ∧
        (∀ a b, c2_C.FMod a b =
          O2.tauMod 0 (r2A (p2A b)) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
            O1.tauMod 0 (r1B (p1B a)) (r1A (p1A a))) ∧
        j6eRefRootSliceAnchoredTo (r1A ∘ p1A) oldS Cs_C ∧
        j6eRefRootSliceAnchoredTo (r2A ∘ p2A) oldT Ct_C ∧
        IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
        IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c2_C Cs_C (h2C0.symm ▸ Ct_C) ∧
        j6eUniqueCompIsoWithShadow O1_C O2_C c1_C c2_C
  let triangle := fun {Λ : ℂ} {ι κ ν α γ δ : Type} [Fintype α] [Fintype γ] [Fintype δ]
      {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
      {P : IndependentOperatorTuple ν}
      (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
      (q : CalibratedAffineHom κ ν) (r : CalibratedAffineHom ν κ)
      (b : CalibratedAffineHom ι ν) (c : CalibratedAffineHom ν ι)
      (s : H4OriginalRootAtEndpointV1 (α := α) O 0)
      (t : H4OriginalRootAtEndpointV1 (α := γ) Q 0)
      (u : H4OriginalRootAtEndpointV1 (α := δ) P 0)
      (L : J6eFixedMarkLegData Λ O Q) (K : J6eFixedMarkLegData Λ Q P)
      (G : J6eFixedMarkLegData Λ O P) =>
    face h g s t L ∧ face g h t s L.symm ∧
    face q r t u K ∧ face r q u t K.symm ∧
    face b c s u G ∧ face c b u s G.symm ∧
    J6eFixedMarkLegComp Λ O Q P s u L K G ∧
    J6eFixedMarkLegComp Λ P Q O u s K.symm L.symm G.symm
  ∀ {Λ : ℂ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
      {root : H4OriginalRootAtEndpointV1 (α := α) O 0} {Can : J6eCanonicalModelAssignment}
      (B : J6eObjectBetaEntry Λ O root Can),
    IsValidJ6eObjectBetaEntry Λ O root Can B →
    IsValidJ6eCanonicalModelData Λ B.gE (Can Λ B.gE B.hgE) →
    let D := B.data
    let M := Can Λ B.gE B.hgE
    let Q := D.Q_FO
    let P := M.Q_can
    (∃ h0 : (0 : MPt) ∈ M.W_can,
      triangle D.h_FO_to D.h_FO_from D.h_Qtheta D.h_QthetaInv D.h_beta D.h_betaInv
        root D.old_FO (M.oldQ_can 0 h0) D.rhoLeg D.QthetaLeg D.betaLeg) ∧
    ∃ (W : Set MPt) (F : MPt → MPt → MPt),
      IsOpen W ∧ (0 : MPt) ∈ W ∧ W ⊆ D.W_beta ∧ F 0 = id ∧
      (∀ x ∈ W,
        let S := h4ReindexPointV1 O (F x)
        let T := h4ReindexPointV1 Q (F x)
        let U := h4ReindexPointV1 P (F x)
        let X := opToCalibratedAffine S
        let Y := opToCalibratedAffine T
        let Z := opToCalibratedAffine U
        let g := ActualNonlinearMetricPullback.pullback (F x) B.gE
        F x 0 = x ∧ AnalyticAt ℂ (F x) 0 ∧
        HasFDerivAt (F x)
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian M.φ_can (M.ψ_can x) *
            M.E_can (M.ψ_can x)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 ∧
        IsIndependentOperatorObjectV2 Λ S ∧ IsIndependentOperatorObjectV2 Λ T ∧
        IsIndependentOperatorObjectV2 Λ U ∧
        CalibratedAffineRecovers X g ∧ CalibratedAffineRecovers Y g ∧ CalibratedAffineRecovers Z g ∧
        IsCalibratedAffineComparison X Y D.h_FO_to ∧
        IsCalibratedAffineComparison Y X D.h_FO_from ∧
        IsCalibratedAffineComparison Y Z D.h_Qtheta ∧
        IsCalibratedAffineComparison Z Y D.h_QthetaInv ∧
        IsCalibratedAffineComparison X Z D.h_beta ∧
        IsCalibratedAffineComparison Z X D.h_betaInv ∧
        D.h_beta = h4CompAffHom Y D.h_FO_to D.h_Qtheta ∧
        Nonempty (H4OriginalRootAtEndpointV1 (α := Fin D.rhoLeg.n) Q x) ∧
        (h4HasOrder0SymbolLawAt O x →
          Nonempty (H4OriginalRootAtEndpointV1 (α := Fin D.rhoLeg.m) O x))) ∧
      ∀ {I : Type} (x : I → MPt), (∀ i, x i ∈ W) →
        ∀ {γ δ : I → Type} [∀ i, Fintype (γ i)] [∀ i, Fintype (δ i)]
          (s : ∀ i, H4OriginalRootAtEndpointV1 (α := γ i) O (F (x i) 0))
          (t : ∀ i, H4OriginalRootAtEndpointV1 (α := δ i) Q (F (x i) 0)),
        ∃ (z : ∀ i, F (x i) 0 ∈ M.W_can)
          (s' : ∀ i, H4OriginalRootAtEndpointV1 (α := γ i) (h4ReindexPointV1 O (F (x i))) 0)
          (t' : ∀ i, H4OriginalRootAtEndpointV1 (α := δ i) (h4ReindexPointV1 Q (F (x i))) 0)
          (u' : ∀ i, H4OriginalRootAtEndpointV1 (α := Fin M.n_can) (h4ReindexPointV1 P (F (x i))) 0)
          (L : ∀ i, J6eFixedMarkLegData Λ (h4ReindexPointV1 O (F (x i))) (h4ReindexPointV1 Q (F (x i))))
          (K : ∀ i, J6eFixedMarkLegData Λ (h4ReindexPointV1 Q (F (x i))) (h4ReindexPointV1 P (F (x i))))
          (G : ∀ i, J6eFixedMarkLegData Λ (h4ReindexPointV1 O (F (x i))) (h4ReindexPointV1 P (F (x i)))),
          ∀ i,
            Thm912ReindexedRootV1 (F (x i)) (s i) (s' i) ∧
            Thm912ReindexedRootV1 (F (x i)) (t i) (t' i) ∧
            Thm912ReindexedRootV1 (F (x i)) (M.oldQ_can _ (z i)) (u' i) ∧
            (x i = 0 → HEq (s i) (s' i) ∧ HEq (t i) (t' i) ∧ HEq (M.oldQ_can _ (z i)) (u' i)) ∧
            triangle D.h_FO_to D.h_FO_from D.h_Qtheta D.h_QthetaInv D.h_beta D.h_betaInv
              (s' i) (t' i) (u' i) (L i) (K i) (G i)

end ProjectiveTwistorEinsteinGerms.Cards
end
