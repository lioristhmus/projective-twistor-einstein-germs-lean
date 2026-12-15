module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_step_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- On any finite physical path in the original short charts, the
initialized double shifts and every signed prefix product have joint
analytic representatives. The curve is the actual image of each
radial segment. The hypotheses concern the original physical steps,
the two signed factors of the given arrows, the curve, metric and frame.
At each nearby parameter every marked path composite with the prescribed
shift and recursion has these very labels. Arbitrary pointwise choices
obeying those laws have the same mixed jets in both factors. -/
def T_9_12_physical_spin_jets_v1 : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {n : ℕ} {ι : Fin (n+1) → Type} {Λ : P → ℂ}
    {O : P → ∀ i, IndependentOperatorTuple (ι i)}
    (p : P) (M : ∀ q i, Thm912ShortChartV1 (Λ q) (O q i))
    (x : P → Fin (n+1) → MPt)
    (h : P → ∀ i : Fin n, CalibratedAffineHom (ι i.castSucc) (ι i.succ))
    (A : P → Fin n → FullSpinGroup.Spin),
    (∀ᶠ q in 𝓝 p,
      (∀ i, x q i ∈ (M q i).phi '' Metric.ball (0 : MPt) (M q i).r) ∧
      ∀ i : Fin n, Thm912PhysicalStepV1 (x q i.castSucc) (x q i.succ)
        (M q i.castSucc) (M q i.succ) (h q i) (A q i)) →
    (∀ i a b, AnalyticAt ℂ (fun q => (A q i).1 a b) p ∧
      AnalyticAt ℂ (fun q => (A q i).2 a b) p) →
    let d := fun q (i : Fin n) => (M q i.castSucc).psi (x q i.castSucc)
    let a := fun q (i : Fin n) => (M q i.succ).psi ((h q i).base 0)
    let z := fun q (i : Fin n) => (M q i.succ).psi (x q i.succ)
    let c := fun (i : Fin n) (y : P × ℂ) =>
      (M y.1 i.succ).psi ((h y.1 i).base ((M y.1 i.castSucc).phi (y.2 • d y.1 i)))
    (∀ (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      let u := c i (p,(t : ℂ))
      AnalyticAt ℂ (c i) (p,(t : ℂ)) ∧
      ∀ j k, AnalyticAt ℂ (fun y : P × Point => (M y.1 i.succ).hN y.2 j k) (p,u) ∧
        AnalyticAt ℂ (fun y : P × Point => (M y.1 i.succ).E y.2 j k) (p,u)) →
    let shift := fun q (i : Fin n) K =>
      let L := M q i.succ
      IsDoubleShift L.hN L.r L.E (a q i) (FullSpinGroup.vectorAction (A q i) (d q i)) (z q i) K
    let comp := fun q (i : Fin n) B D =>
      let L := M q i.succ
      IsArrowComposite L.hN L.r L.E (a q i) (A q i) (d q i) B (z q i) D
    ∃ R : P → Fin n → FullSpinGroup.Spin,
      let T := fun q => thm912SpinPrefixV1 (fun i => R q i * A q i)
      (∀ᶠ q in 𝓝 p,
        (∀ i : Fin n, shift q i (R q i) ∧
          T q i.succ = R q i * A q i * T q i.castSucc ∧
          comp q i (T q i.castSucc) (T q i.succ)) ∧
        ∀ (e : Fin (n+1) → MPt ≃L[ℂ] MPt) (C : ∀ i, CalibratedAffineTuple (ι i))
          (N : Fin (n+1) → J6eCanonicalModelData (Λ q)) (r : Fin (n+1) → ℝ),
          let l := fun i : Fin n => thm912MarkedHomV1 (x q i.castSucc) (x q i.succ)
            (e i.castSucc) (e i.succ) (h q i)
          ∀ (K : Fin n → FullSpinGroup.Spin)
            (H : ∀ i : Fin (n+1), CalibratedAffineHom (ι 0) (ι i))
            (S : Fin (n+1) → FullSpinGroup.Spin),
            J6ePathComposite C N r l (fun i => K i * A q i) H S →
            (∀ i : Fin n, shift q i (K i) ∧ S i.succ = K i * A q i * S i.castSucc ∧
              comp q i (S i.castSucc) (S i.succ)) →
            K = R q ∧ S = T q ∧
              J6ePathComposite C N r l (fun i => R q i * A q i) H (T q)) ∧
      (∀ i j k, AnalyticAt ℂ (fun q => (R q i).1 j k) p ∧
        AnalyticAt ℂ (fun q => (R q i).2 j k) p) ∧
      (∀ i j k, AnalyticAt ℂ (fun q => (T q i).1 j k) p ∧
        AnalyticAt ℂ (fun q => (T q i).2 j k) p) ∧
      ∀ (K : P → Fin n → FullSpinGroup.Spin) (S : P → Fin (n+1) → FullSpinGroup.Spin),
        (∀ᶠ q in 𝓝 p, S q 0 = 1 ∧
          ∀ i : Fin n, shift q i (K q i) ∧ S q i.succ = K q i * A q i * S q i.castSucc) →
        K =ᶠ[𝓝 p] R ∧ S =ᶠ[𝓝 p] T ∧
        (∀ i j k m,
          h5JetEq m p (fun q => (K q i).1 j k) (fun q => (R q i).1 j k) ∧
          h5JetEq m p (fun q => (K q i).2 j k) (fun q => (R q i).2 j k)) ∧
        ∀ i j k m,
          h5JetEq m p (fun q => (S q i).1 j k) (fun q => (T q i).1 j k) ∧
          h5JetEq m p (fun q => (S q i).2 j k) (fun q => (T q i).2 j k)

end ProjectiveTwistorEinsteinGerms.Cards
end
