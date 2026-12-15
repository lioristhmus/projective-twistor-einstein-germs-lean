module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_conditioned_prefix_buffer_v1
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

-- The centre and the radius vary jointly. Only the centre at t needs
-- to belong to the open parent.
private theorem parentNear {A X : Type} [TopologicalSpace A] [MetricSpace X]
    {t : A} {z : A → X} {b : A → ℝ} {S : Set X}
    (hz : ContinuousAt z t) (hb : ContinuousAt b t) (hb0 : b t = 0)
    (hS : IsOpen S) (hzt : z t ∈ S) :
    ∀ᶠ y in 𝓝 t, Metric.ball (z y) (b y) ⊆ S := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hS _ hzt
  have h : ContinuousAt (fun y => b y + dist (z y) (z t)) t :=
    hb.add (hz.dist continuousAt_const)
  have hlt : b t + dist (z t) (z t) < r := by simp [hb0, hr]
  exact (h.eventually (gt_mem_nhds hlt)).mono fun _ hy =>
    (Metric.ball_subset_ball' (le_of_lt hy)).trans hsub

-- Take a neighbourhood of the compact zero-radius slice in the full
-- product. Its thickness controls both input displacements and the buffer.
private theorem compactNear {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {K : Set X} {Z : Set Y} (hK : IsCompact K) (hZ : IsCompact Z)
    (P : X → Y → ℝ → Prop)
    (h : ∀ p ∈ K, ∀ z ∈ Z, ∀ᶠ y : (X × Y) × ℝ in 𝓝 ((p, z), 0),
      P y.1.1 y.1.2 y.2) :
    ∀ᶠ b in 𝓝 (0 : ℝ), ∀ p ∈ K, ∀ z ∈ Z,
      ∀ q ∈ Metric.ball p b, ∀ x ∈ Metric.ball z b, P q x b := by
  let S : Set ((X × Y) × ℝ) := {y | P y.1.1 y.1.2 y.2}
  have hsub : (K ×ˢ Z) ×ˢ {(0 : ℝ)} ⊆ interior S := by
    rintro ⟨⟨p, z⟩, b⟩ ⟨⟨hp, hz⟩, hb⟩
    change b = 0 at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (h p hp z hz)
  obtain ⟨r, hr, hinc⟩ :=
    ((hK.prod hZ).prod isCompact_singleton).exists_thickening_subset_open isOpen_interior hsub
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r, hr, ?_⟩
  intro b hb p hp z hz q hq x hx
  have hbr : b < r := by
    rw [Real.dist_eq, sub_zero] at hb
    exact (le_abs_self b).trans_lt hb
  change ((q, x), b) ∈ S
  apply interior_subset
  apply hinc
  exact Metric.mem_thickening_iff.mpr
    ⟨((p, z), 0), ⟨⟨hp, hz⟩, rfl⟩,
      max_lt (max_lt ((Metric.mem_ball.mp hq).trans hbr)
        ((Metric.mem_ball.mp hx).trans hbr)) hb⟩

private theorem choosePosNear {P : ℝ → Prop} (h : ∀ᶠ b in 𝓝 (0 : ℝ), P b) :
    ∃ b : ℝ, 0 < b ∧ P b := by
  have hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  exact (hpos.and (h.filter_mono nhdsWithin_le_nhds)).exists

variable {k : ℕ} {V E U C : Type} {D : ConditionedDiagramData k V E U C}

private def bufferedPath {u w : V} (path : DiagramPath D.src D.tgt u w)
    (p : GenerationParam k × ℂ) (z : Fin (D.dim u) → ℂ) (b : ℝ) : Prop :=
  PathAdmissibleOn { D with parent := fun v => {y | Metric.ball y b ⊆ D.parent v} }
    p.1 p.2 path z ∧ Metric.ball (pathEval D p.1 p.2 path z) b ⊆ D.parent w

-- Changing only the parents leaves each oriented step literally the same.
private theorem unchangedStep {u v : V} (s : DiagramStep D.src D.tgt u v)
    (p : GenerationParam k) (e : ℂ) (z : Fin (D.dim u) → ℂ) (b : ℝ) :
    stepEval { D with parent := fun v => {y | Metric.ball y b ⊆ D.parent v} } p e s z =
      stepEval D p e s z := by
  cases s <;> rfl

variable [Fintype V] [Fintype E] [Fintype U] [Fintype C]
  {a : GenerationInput k} {Tin : ℝ}

private theorem stepContinuous (hD : IsConditionedFiniteDiagram a Tin D)
    {u v : V} (s : DiagramStep D.src D.tgt u v)
    {p : GenerationParam k × ℂ} {z : Fin (D.dim u) → ℂ}
    (hp : p ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin) (hz : z ∈ D.parent u) :
    ContinuousAt (fun y : (GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ) =>
      stepEval D y.1.1 y.1.2 s y.2) (p, z) := by
  cases s with
  | fwd e => exact ((hD.2.2.1 e).2.1 (p, z) ⟨hp, hz⟩).continuousAt
  | bwd e => exact ((hD.2.2.1 e).2.2.1 (p, z) ⟨hp, hz⟩).continuousAt

private theorem pathNear (hD : IsConditionedFiniteDiagram a Tin D)
    {A : Type} [TopologicalSpace A] {t : A} {p : A → GenerationParam k × ℂ} {b : A → ℝ}
    (hp : ContinuousAt p t) (hb : ContinuousAt b t) (hb0 : b t = 0)
    (hpt : p t ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin)
    {u w : V} (path : DiagramPath D.src D.tgt u w)
    (z : A → Fin (D.dim u) → ℂ) (hz : ContinuousAt z t)
    (had : PathAdmissibleOn D (p t).1 (p t).2 path (z t)) :
    ∀ᶠ y in 𝓝 t, bufferedPath (D := D) path (p y) (z y) (b y) := by
  induction path with
  | nil v =>
    have hn := parentNear hz hb hb0 (hD.2.1 v).1 had
    exact hn.mono fun _ hy => ⟨hy, hy⟩
  | @cons u v w s rest ih =>
    have hn := parentNear hz hb hb0 (hD.2.1 u).1 had.1
    let f := fun y => stepEval D (p y).1 (p y).2 s (z y)
    have hf : ContinuousAt f t :=
      (stepContinuous hD s hpt had.1).comp (f := fun y => (p y, z y)) (x := t) (hp.prodMk hz)
    refine (hn.and (ih f hf had.2)).mono ?_
    intro y hy
    refine ⟨?_, hy.2.2⟩
    rw [PathAdmissibleOn, unchangedStep (D := D)]
    exact ⟨hy.1, hy.2.1⟩

private theorem uniformPath (hD : IsConditionedFiniteDiagram a Tin D)
    {K : Set (GenerationParam k × ℂ)} (hK : IsCompact K)
    (hsub : K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin)
    {u w : V} (path : DiagramPath D.src D.tgt u w)
    {Z : Set (Fin (D.dim u) → ℂ)} (hZ : IsCompact Z)
    (had : ∀ p ∈ K, ∀ z ∈ Z, PathAdmissibleOn D p.1 p.2 path z) :
    ∀ᶠ b in 𝓝 (0 : ℝ), ∀ p ∈ K, ∀ z ∈ Z,
      ∀ q ∈ Metric.ball p b, ∀ x ∈ Metric.ball z b, bufferedPath (D := D) path q x b := by
  apply compactNear hK hZ (bufferedPath (D := D) path)
  intro p hp z hz
  exact pathNear hD (A := ((GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ)) × ℝ)
    (t := ((p, z), 0)) (p := fun y => y.1.1) (b := Prod.snd)
    continuousAt_fst.fst continuousAt_snd rfl (hsub hp) path
    (fun y => y.1.2) continuousAt_fst.snd (had p hp z hz)

/-- Apply compactness separately to the given paths and intersect the
finitely many neighbourhoods of zero before choosing a positive radius. -/
theorem S_9_12_conditioned_prefix_buffer_v1_v1 : T_9_12_conditioned_prefix_buffer_v1 := by
  intro k V E U C _ _ _ _ a Tin D hD K hK hsub
  constructor
  · intro u w path Z hZ had
    exact choosePosNear (uniformPath hD hK hsub path hZ had)
  · intro Z hZ
    apply choosePosNear
    apply Filter.eventually_all.mpr
    intro c
    apply uniformPath hD hK hsub (D.compPath c) (hZ c).1
    intro p hp z hz
    exact ((hD.2.2.2.2 c).2.2 p.1 (hsub hp).1 p.2 (hsub hp).2 z ((hZ c).2 hz)).1

end ProjectiveTwistorEinsteinGerms.Cards
end
