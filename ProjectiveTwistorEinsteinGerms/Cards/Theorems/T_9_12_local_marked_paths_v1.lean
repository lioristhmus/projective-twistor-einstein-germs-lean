module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_step_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Recenter each actual arrow in the prescribed frames, without an
original radial chart. For any fixed choice of the reindexed roots and
the simultaneous comparison, lift every prefix of every finite path.
The labels are the full signed products. For arbitrary parameterized
choices of these products, all mixed jets agree with the corresponding
explicit products wherever the edge labels are analytic. -/
def T_9_12_local_marked_paths_v1 : Prop :=
  (∀ {ι κ : Type} (O : IndependentOperatorTuple ι) (Q : IndependentOperatorTuple κ)
      (x y : MPt) (e f : MPt ≃L[ℂ] MPt) (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    Thm912LocalStepV1 O Q x y e f h A →
    let P := thm912MarkInV1 x e
    let R := thm912MarkInV1 y f
    let l := thm912MarkedHomV1 x y e f h
    let C := opToCalibratedAffine (h4ReindexPointV1 O P)
    let D := opToCalibratedAffine (h4ReindexPointV1 Q R)
    l.base 0 = 0 ∧ (∀ z, R (l.base z) = h.base (P z)) ∧
    HasFDerivAt l.base (Matrix.toLin' (FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
    ∀ (Λ : ℂ) (g hN : MetricField) (r : ℝ) (E : Point → Matrix Index Index ℂ)
      (φ ψ : Point → Point), IsCanonicalNormalChartOf Λ g hN r E φ ψ →
      IsCalibratedAffinePhysicalArrow C D r E φ ψ l A) ∧
  (∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
    ∀ {V : Type} {ι α : V → Type} [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)]
      (Λ : ℂ) (O : ∀ v, IndependentOperatorTuple (ι v)) (x : V → MPt) (e : V → MPt ≃L[ℂ] MPt),
      let P := fun v => thm912MarkInV1 (x v) (e v)
      let Q := fun v => h4ReindexPointV1 (O v) (P v)
      ∀ (hQ : ∀ v, IsIndependentOperatorObjectV2 Λ (Q v))
        (root : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (Q v) 0),
        let B := fun v => β Λ (Q v) (root v) (hQ v)
        let N := fun v => Can Λ (B v).gE (B v).hgE
        let r := fun v => (B v).data.ρ_O
        let C := fun v => opToCalibratedAffine (Q v)
        (∀ v, IsValidJ6eObjectBetaEntry Λ (Q v) (root v) Can (B v)) ∧
        ∀ (n : ℕ) (v : Fin (n+1) → V)
          (h : ∀ i : Fin n, CalibratedAffineHom (ι (v i.castSucc)) (ι (v i.succ)))
          (A : Fin n → FullSpinGroup.Spin),
          (∀ i : Fin n, Thm912LocalStepV1 (O (v i.castSucc)) (O (v i.succ))
            (x (v i.castSucc)) (x (v i.succ)) (e (v i.castSucc)) (e (v i.succ)) (h i) (A i)) →
          let l := fun i : Fin n => thm912MarkedHomV1 (x (v i.castSucc)) (x (v i.succ))
            (e (v i.castSucc)) (e (v i.succ)) (h i)
          let X := j6ePathBase (fun i => (h i).base)
          ∃ (H : ∀ i : Fin (n+1), CalibratedAffineHom (ι (v 0)) (ι (v i)))
            (S : Fin (n+1) → FullSpinGroup.Spin),
            J6ePathComposite (fun i => C (v i)) (fun i => N (v i)) (fun i => r (v i)) l A H S ∧
            (∀ i : Fin n, S i.succ = A i * S i.castSucc) ∧
            S = thm912SpinPrefixV1 A ∧
            (∀ i, ((S i).1.val).det = 1 ∧ ((S i).2.val).det = 1 ∧
              FullSpinGroup.central * S i ≠ S i ∧
              FullSpinGroup.vectorMatrix (FullSpinGroup.central * S i) =
                FullSpinGroup.vectorMatrix (S i)) ∧
            ∀ i, (H i).base 0 = 0 ∧ X i (x (v 0)) = x (v i) ∧
              (∀ z, P (v i) ((H i).base z) = X i (P (v 0) z)) ∧
              J6ePathSquare (B (v 0)) (B (v i)) (H i) (S i)) ∧
  ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] {n : ℕ}
    (u : U) (A : U → Fin n → FullSpinGroup.Spin) (S : U → Fin (n+1) → FullSpinGroup.Spin),
    (∀ᶠ p in 𝓝 u, S p = thm912SpinPrefixV1 (A p)) →
    (∀ i a b, AnalyticAt ℂ (fun p => (A p i).1 a b) u ∧
      AnalyticAt ℂ (fun p => (A p i).2 a b) u) →
    ∀ i a b N,
      h5JetEq N u (fun p => (S p i).1 a b) (fun p => (thm912SpinPrefixV1 (A p) i).1 a b) ∧
      h5JetEq N u (fun p => (S p i).2 a b) (fun p => (thm912SpinPrefixV1 (A p) i).2 a b)

end ProjectiveTwistorEinsteinGerms.Cards
end
