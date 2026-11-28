module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_collar_support_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_flat_reference_cover_v1
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set FixedTangent
open scoped Topology

private theorem moserCollar_dirDomain_open (R : ℝ) : IsOpen (finiteScalarDirectionDomain R) :=
  (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const)

private theorem moserCollar_uniformDirectionOverlapCollar
    (Ω : P1P1Chart → P1P1Chart → Set (MPt × (ℂ × ℂ)))
    (near : ∀ σ τ u, boundedDirectionOverlap 1 σ τ u →
      ∀ᶠ y in 𝓝 ((0 : MPt), u), y ∈ Ω σ τ) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      ∀ σ τ, ball (0 : MPt) δ ×ˢ p1p1Overlap R σ τ ⊆ Ω σ τ := by
  let K := closedBall (0 : ℂ × ℂ) 2
  let space := fun (z : (MPt × ℝ) × (ℂ × ℂ)) => (z.1.1, z.2)
  have tube (σ τ : P1P1Chart) : ∃ U : Set (MPt × ℝ), IsOpen U ∧ ((0 : MPt), 1) ∈ U ∧
      ∀ y ∈ U, ∀ u ∈ K, boundedDirectionOverlap y.2 σ τ u → (y.1, u) ∈ Ω σ τ := by
    let guard := {z : (MPt × ℝ) × (ℂ × ℂ) | boundedDirectionOverlap z.1.2 σ τ z.2}
    have closed : IsClosed guard := by
      have a : Continuous (fun z : (MPt × ℝ) × (ℂ × ℂ) => ‖z.2.1‖) := by fun_prop
      have b : Continuous (fun z : (MPt × ℝ) × (ℂ × ℂ) => ‖z.2.2‖) := by fun_prop
      have s : Continuous (fun z : (MPt × ℝ) × (ℂ × ℂ) => z.1.2) := by fun_prop
      by_cases u : σ.1 = τ.1 <;> by_cases v : σ.2 = τ.2 <;>
        simp only [guard, boundedDirectionOverlap, u, v, ne_eq, not_true_eq_false, not_false_eq_true,
          false_implies, true_implies, and_true, true_and, Set.ofPred_and] <;>
        first | exact (isClosed_le a s).inter (isClosed_le b s)
              | exact (isClosed_le a s).inter ((isClosed_le b s).inter (isClosed_le continuous_const (s.mul a)))
              | exact (isClosed_le a s).inter ((isClosed_le b s).inter (isClosed_le continuous_const (s.mul b)))
              | exact (isClosed_le a s).inter ((isClosed_le b s).inter
                  ((isClosed_le continuous_const (s.mul a)).inter (isClosed_le continuous_const (s.mul b))))
    let T := guardᶜ ∪ space ⁻¹' interior (Ω σ τ)
    have openT : IsOpen T := closed.isOpen_compl.union (isOpen_interior.preimage (by dsimp [space]; fun_prop))
    have inc : ({((0 : MPt), 1)} : Set (MPt × ℝ)) ×ˢ K ⊆ T := by
      rintro ⟨b, u⟩ ⟨hb, _⟩
      obtain rfl : b = ((0 : MPt), 1) := mem_singleton_iff.mp hb
      by_cases h : boundedDirectionOverlap 1 σ τ u
      · exact Or.inr (mem_interior_iff_mem_nhds.mpr (near σ τ u h))
      · exact Or.inl h
    obtain ⟨U, Z, ou, _, u0, incK, sub⟩ := generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) openT inc
    refine ⟨U, ou, u0 (mem_singleton _), ?_⟩
    intro b hb u hu retain
    exact interior_subset ((sub (show (b, u) ∈ U ×ˢ Z from ⟨hb, incK hu⟩)).resolve_left (fun h => h retain))
  choose U ou u0 sub using tube
  have nb : ∀ᶠ b in 𝓝 ((0 : MPt), (1 : ℝ)), ∀ σ τ, b ∈ U σ τ :=
    eventually_all.mpr fun σ => eventually_all.mpr fun τ => (ou σ τ).mem_nhds (u0 σ τ)
  obtain ⟨δ, pos, all⟩ := Metric.mem_nhds_iff.mp nb
  let h := min (δ / 2) (1 / 2 : ℝ)
  have hpos : 0 < h := lt_min (half_pos pos) (by norm_num)
  have hd : h < δ := (min_le_left _ _).trans_lt (half_lt_self pos)
  have h1 : h ≤ (1 / 2 : ℝ) := min_le_right _ _
  let R := 1 + h
  have Rpos : 0 < R := by dsimp [R]; linarith
  refine ⟨δ, R, pos, by dsimp [R]; linarith, ?_⟩
  intro σ τ y hy
  obtain ⟨x, u⟩ := y
  obtain ⟨hx, hu⟩ := hy
  have b : (x, R) ∈ ball ((0 : MPt), 1) δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.mp hx, by simpa [R, Real.dist_eq, abs_of_pos hpos] using hd⟩
  apply sub σ τ (x, R) (all b σ τ) u
  · change dist u (0 : ℂ × ℂ) ≤ 2
    rw [Prod.dist_eq, max_le_iff]
    change dist u.1 0 ≤ 2 ∧ dist u.2 0 ≤ 2
    rw [dist_zero_right, dist_zero_right]
    have r2 : R ≤ 2 := by dsimp [R]; linarith
    exact ⟨hu.1.1.le.trans r2, hu.2.1.le.trans r2⟩
  · refine ⟨hu.1.1.le, hu.2.1.le, ?_, ?_⟩
    · intro flip
      have m := mul_lt_mul_of_pos_left (hu.1.2 flip) Rpos
      simpa only [mul_inv_cancel₀ Rpos.ne'] using m.le
    · intro flip
      have m := mul_lt_mul_of_pos_left (hu.2.2 flip) Rpos
      simpa only [mul_inv_cancel₀ Rpos.ne'] using m.le

private theorem moserCollar_referencePointDomainCollar
    (contact : T_5_flat_charts_contact) (flat : T_5_flat_charts_cocycle)
    (flatRef : T_5_moser_flat_reference_cover_v1)
    {N : ℕ} (C : GenerationStage N) (stage : IsFiniteContactStage C) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ σ τ, ∀ x ∈ ball (0 : MPt) δ, ∀ u ∈ p1p1Overlap R σ τ,
      let z := flatScalarReferencePoint σ x u
      z ∈ C.overlap σ.swap τ.swap ∧ k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap := by
  let Ω := fun (σ τ : P1P1Chart) => {a : MPt × (ℂ × ℂ) |
    let z := flatScalarReferencePoint σ a.1 a.2
    z ∈ C.overlap σ.swap τ.swap ∧ k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap}
  have near (σ τ : P1P1Chart) (u : ℂ × ℂ) (hu : boundedDirectionOverlap 1 σ τ u) :
      ∀ᶠ a in 𝓝 ((0 : MPt), u), a ∈ Ω σ τ := by
    obtain ⟨s, R, hs, hR, tube⟩ := stage.1
    let Z := fun w : MPt × (ℂ × ℂ) => flatScalarReferencePoint σ w.1 w.2
    let z := Z (0, u)
    let y := k5Transition σ.swap τ.swap z
    have body (η : P1P1Chart) (q : ℂ × ℂ) :
        flatScalarReferencePoint η 0 q = ![0, 0, q.1, 0, q.2] := by
      have hz : sourceFlatScalar η.swap (0 : MPt) = Function.const K5Dir (0 : ℂ) := by
        funext w
        simp [sourceFlatScalar]
      unfold flatScalarReferencePoint k5Jet1
      rw [hz, fderiv_const]
      funext d
      fin_cases d <;> simp
    have bound (s t : Bool) (v : ℂ) (h : ‖v‖ ≤ 1) (cut : s ≠ t → 1 ≤ 1 * ‖v‖) :
        ‖p1FactorCoord s t v‖ ≤ 1 := by
      by_cases eq : s = t
      · simpa [p1FactorCoord, eq] using h
      · have unit : ‖v‖ = 1 := le_antisymm h (by simpa using cut eq)
        simp [p1FactorCoord, eq, unit]
    have reg : z ∈ k5Overlap σ.swap τ.swap := by
      have ne (w : ℂ) (h : 1 ≤ 1 * ‖w‖) : w ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (by simpa using h))
      exact ⟨fun h => ne _ (hu.2.2.2 h), fun h => ne _ (hu.2.2.1 h)⟩
    have centered (η : P1P1Chart) (q : ℂ × ℂ) (a : ‖q.1‖ ≤ 1) (b : ‖q.2‖ ≤ 1) :
        flatScalarReferencePoint η 0 q ∈ C.chart η.swap ∧ flatScalarReferencePoint η 0 q ∈ k5Sky := by
      rw [body]
      refine ⟨tube _ ?_, by simp [k5Sky]⟩
      exact ⟨by simpa using hs, by simpa using hs, by simpa using hs, a.trans_lt hR, b.trans_lt hR⟩
    have src := centered σ u hu.1 hu.2.1
    have yref : y = flatScalarReferencePoint τ 0 (p1p1Coord σ τ u) := flatRef.2.2.1 σ τ 0 u reg
    have dst := centered τ (p1p1Coord σ τ u) (bound _ _ _ hu.1 hu.2.2.1) (bound _ _ _ hu.2.1 hu.2.2.2)
    rw [← yref] at dst
    have here := stage.2.2.2.1 σ.swap τ.swap z src.1 src.2 reg dst.1
    have reverse := flat.2.1 σ.swap τ.swap z reg
    have returned : k5Transition τ.swap σ.swap y ∈ C.chart σ.swap := by
      rw [show k5Transition τ.swap σ.swap y = z from reverse.2]
      exact src.1
    have there := stage.2.2.2.1 τ.swap σ.swap y dst.1 dst.2 reverse.1 returned
    have cont : ContinuousAt Z (0, u) := (flatRef.1 σ).continuous.continuousAt
    have term := (contact.1 σ.swap τ.swap z reg).1.continuousAt.comp cont
    filter_upwards [cont.tendsto.eventually ((stage.2.1 σ.swap τ.swap).1.mem_nhds here),
      term.tendsto.eventually ((stage.2.1 τ.swap σ.swap).1.mem_nhds there)] with a ha hb
    exact ⟨ha, hb⟩
  obtain ⟨δ, R, d, r, all⟩ := moserCollar_uniformDirectionOverlapCollar Ω near
  exact ⟨δ, R, d, r, fun σ τ x hx u hu => all σ τ (show (x, u) ∈ _ ×ˢ _ from ⟨hx, hu⟩)⟩

private theorem moserCollar_trialGraphDomainCollar
    (contact : T_5_flat_charts_contact) (flat : T_5_flat_charts_cocycle)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (scalarFam : T_5_moser_scalar_family_v1)
    (flatRef : T_5_moser_flat_reference_cover_v1)
    {n : ℕ} (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ r : ℝ, 1 < r → r ≤ R →
      ∀ x ∈ ball (0 : MPt) δ, ∀ f : FiniteScalarFamily n,
      (∀ i q, q ∈ finiteScalarDirectionDomain r → residue n (f i q) = sourceFlatScalar i x q) →
      ∀ σ τ p, p ∈ p1p1Overlap r σ τ →
        let z := finiteTrialScalarGraph (finiteTrialScalarOfLower f) σ.swap (0, trialDirection p)
        z = flatScalarReferencePoint σ x p ∧ z ∈ C.overlap σ.swap τ.swap ∧
          k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap := by
  obtain ⟨δ, R, pos, big, domain⟩ := moserCollar_referencePointDomainCollar contact flat flatRef C stage
  refine ⟨δ, R, pos, big, ?_⟩
  intro r small shrink x hx f prescribed σ τ p hp z
  have ir := inv_anti₀ (zero_lt_one.trans small) shrink
  have wide : p ∈ p1p1Overlap R σ τ :=
    ⟨⟨hp.1.1.trans_le shrink, fun h => ir.trans_lt (hp.1.2 h)⟩,
     ⟨hp.2.1.trans_le shrink, fun h => ir.trans_lt (hp.2.2 h)⟩⟩
  let q := trialDirection p
  have hq : q ∈ finiteScalarDirectionDomain r := scalarFam.2.2.1 hp
  have eqg : (fun b => jetLift n (f σ.swap b) 0) =ᶠ[𝓝 q] sourceFlatScalar σ.swap x := by
    filter_upwards [(moserCollar_dirDomain_open r).mem_nhds hq] with b hb
    exact (movingPt.1 n _).trans (prescribed σ.swap b hb)
  have same : z = flatScalarReferencePoint σ x p := by
    change k5Jet1 (fun b => jetLift n (f σ.swap b) 0) q = k5Jet1 (sourceFlatScalar σ.swap x) q
    simp only [k5Jet1, eqg.self_of_nhds, eqg.fderiv_eq (𝕜 := ℂ)]
  exact ⟨same, same.symm ▸ domain σ τ x hx p wide⟩

private theorem moserCollar_sec5TrialCollar
    (contact : T_5_flat_charts_contact) (flat : T_5_flat_charts_cocycle)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1)
    (flatRef : T_5_moser_flat_reference_cover_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (b : GenerationParam k) (hb : b ∈ a.base) (n : ℕ) :
    let B := E.stage n b
    let C := E.stage (n + 1) b
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 < R₀ ∧ ∀ R : ℝ, 1 < R → R ≤ R₀ →
      ∀ x ∈ ball (0 : MPt) δ, ∀ f : FiniteScalarFamily n,
      IsNormalizedFiniteScalarFamilyOn B f x R →
      ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
        let z := finiteTrialScalarGraph (finiteTrialScalarOfLower f) σ.swap (0, trialDirection p)
        z = flatScalarReferencePoint σ x p ∧ z ∈ C.overlap σ.swap τ.swap ∧
          k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap := by
  intro B C
  have data := run.1.2.2.2 b hb
  have flatB (i j : K5Chart) (z : P9Pt) (hz : z ∈ B.overlap i j) :
      stagePointJetBody n (B.point i j z) = k5Transition i j z :=
    funext fun d => adjRest.2.2.2.2.2.2.1 run n b hb i j z hz d
  obtain ⟨δ, R₀, pos, big, kept⟩ := moserCollar_trialGraphDomainCollar contact flat movingPt scalarFam
    flatRef C (data.1 (n + 1))
  refine ⟨δ, R₀, pos, big, ?_⟩
  intro R hR within x hx f S
  have central := flatRef.2.2.2.2.1 B f x R hR flatB S
  exact kept R hR within x hx f central

theorem S_5_moser_scalar_collar_support_v1_v1
    (contact : T_5_flat_charts_contact)
    (flat : T_5_flat_charts_cocycle)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1)
    (flatRef : T_5_moser_flat_reference_cover_v1) :
    T_5_moser_scalar_collar_support_v1 :=
  ⟨moserCollar_uniformDirectionOverlapCollar,
   moserCollar_referencePointDomainCollar contact flat flatRef,
   moserCollar_trialGraphDomainCollar contact flat movingPt scalarFam flatRef,
   moserCollar_sec5TrialCollar contact flat movingPt adjRest scalarFam flatRef⟩

end ProjectiveTwistorEinsteinGerms.Cards
