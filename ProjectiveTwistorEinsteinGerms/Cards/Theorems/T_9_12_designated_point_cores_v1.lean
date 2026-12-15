module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_graph_path_comparison_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Definition 2.1 and Appendix H.4. Keep all prefixes of all the designated
paths on arbitrary compact sets of parameter, amplitude and starting point.
Each finite vertex union is compact. In any assigned open parents containing
these original images, a single radius works for joint perturbations at
source and independent perturbations at every image. The actual maps also
give the same joint analytic germs and mixed jets there. -/
def T_9_12_designated_point_cores_v1 : Prop :=
  ∀ {k : ℕ} {Z E U J : Type} [Fintype Z] [Fintype E] [Fintype U] [Fintype J]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k Z E U J},
    IsConditionedFiniteDiagram a Tin D → IsOpen a.base →
    let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    ∀ {V I : Type} [Fintype I] (n : I → ℕ) (v : ∀ j, Fin (n j + 1) → V)
      (t : ∀ j, Thm912DiagramTraceV1 D (n j)) (K : I → Set (H1PassivePointV1 k))
      (f : ∀ j, Fin (n j) → H1PassivePointV1 k → MPt),
      (∀ j, IsCompact (K j)) →
      (∀ j, ∀ y ∈ K j, y.1 ∈ Ω ∧
        PathAdmissibleOn D y.1.1 y.1.2 ((t j).tail 0) (((t j).read 0).symm y.2)) →
      (∀ j (i : Fin (n j)), ∀ p ∈ Ω, ∀ x ∈ D.parent ((t j).u i.castSucc),
        f j i (p,(t j).read i.castSucc x) =
          (t j).read i.succ (stepEval D p.1 p.2 ((t j).step i) x)) →
      let X := fun j i (y : H1PassivePointV1 k) => j6ePathBase (fun l x => f j l (y.1,x)) i y.2
      let Y := fun j i (y : H1PassivePointV1 k) => (y.1, X j i y)
      let L := fun w => ⋃ j, ⋃ i, ⋃ (_ : v j i = w), Y j i '' K j
      (∀ w, IsCompact (L w)) ∧
      (∀ j, ∀ y ∈ K j, ∀ i, Y j i y ∈ L (v j i) ∧
        X j i y = thm912GraphReadV1 (t j) i y) ∧
      ∀ G : ∀ j, Fin (n j + 1) → Set (H1PassivePointV1 k),
        (∀ j i, IsOpen (G j i)) →
        (∀ j, ∀ y ∈ K j, ∀ i, Y j i y ∈ G j i) →
        ∃ b : ℝ, 0 < b ∧ ∀ j, ∀ y ∈ K j, ∀ u ∈ Metric.ball y b, ∀ i,
          u.1 ∈ Ω ∧ Thm912GraphChartV1 (t j) i u ∧
          X j i u = thm912GraphReadV1 (t j) i u ∧
          (∀ N : ℕ, h5JetEq N u (X j i) (thm912GraphReadV1 (t j) i)) ∧
          ∀ x ∈ Metric.ball (X j i u) b,
            x ∈ (t j).read i '' D.parent ((t j).u i) ∧ (u.1,x) ∈ G j i

end ProjectiveTwistorEinsteinGerms.Cards
end
