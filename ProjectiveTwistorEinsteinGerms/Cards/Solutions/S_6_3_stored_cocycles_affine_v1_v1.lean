module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_cocycles_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_cocycle
public import Mathlib.Topology.Compactness.Compact

/-!
# Proof of `T_6_3_stored_cocycles_affine_v1`

Derives chart identities, two-sided inverses, triple-overlap cocycles (for contact transitions,
contact multipliers, optical matrices, and nested affine transitions), and a uniform non-vacuous
central nested fiber radius `rAff > 0` from `IsLaunchAnalyticNormalization P a W B` via
`T_5_7_affine_transition_inverse`, `T_5_7_affine_transition_cocycle`, and the generalized tube
lemma.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

section CocyclesAndAffine

private theorem p57State_eq_of_column_eq {s1 s2 : P57State ℂ}
    (h : p57Column s1 = p57Column s2) : s1 = s2 := by
  ext
  · exact congrFun h 0
  · exact congrFun h 1

private theorem p57Frame_det_one (s : P57State ℂ) : (p57Frame s).det = 1 := by
  simp [p57Frame, Matrix.det_fin_two]

private theorem p57Frame_inv_mul (s : P57State ℂ) : (p57Frame s)⁻¹ * p57Frame s = 1 := by
  apply Matrix.nonsing_inv_mul
  rw [p57Frame_det_one]
  exact isUnit_one

private theorem isCompact_compactModelSky : IsCompact {z : P9Pt | CompactModelSky z} := by
  have hClosed : IsClosed {z : P9Pt | CompactModelSky z} := by
    have h0 : IsClosed {z : P9Pt | z 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {z : P9Pt | z 1 = 0} := isClosed_eq (continuous_apply 1) continuous_const
    have h3 : IsClosed {z : P9Pt | z 3 = 0} := isClosed_eq (continuous_apply 3) continuous_const
    have h2 : IsClosed {z : P9Pt | ‖z 2‖ ≤ 1} :=
      isClosed_le (continuous_apply 2).norm continuous_const
    have h4 : IsClosed {z : P9Pt | ‖z 4‖ ≤ 1} :=
      isClosed_le (continuous_apply 4).norm continuous_const
    have heq : {z : P9Pt | CompactModelSky z} =
        ({z : P9Pt | z 0 = 0} ∩ {z : P9Pt | z 1 = 0} ∩ {z : P9Pt | z 3 = 0}) ∩
          ({z : P9Pt | ‖z 2‖ ≤ 1} ∩ {z : P9Pt | ‖z 4‖ ≤ 1}) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, CompactModelSky, k5Sky, and_assoc]
    rw [heq]
    exact ((h0.inter h1).inter h3).inter (h2.inter h4)
  refine (isCompact_closedBall (0 : P9Pt) 1).of_isClosed_subset hClosed ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro q
  fin_cases q
  · simp [hz.1.1]
  · simp [hz.1.2.1]
  · exact hz.2.1
  · simp [hz.1.2.2]
  · exact hz.2.2

private theorem compactModelSkyOverlap_eq_set (i j : K5Chart) :
    {z : P9Pt | CompactModelSkyOverlap i j z} =
      {z : P9Pt | CompactModelSky z} ∩
        {z : P9Pt | (i.1 ≠ j.1 → ‖z 4‖ = 1) ∧ (i.2 ≠ j.2 → ‖z 2‖ = 1)} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, CompactModelSkyOverlap, CompactModelSky,
    k5Overlap, k5Sky, k5Transition, k5FlipKappa, k5FlipPi]
  constructor
  · rintro ⟨⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩, ⟨hpi, hka⟩, ⟨_, ht2, ht4⟩⟩
    refine ⟨⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩, ?_, ?_⟩
    · intro hne
      have hne4 : z 4 ≠ 0 := hpi hne
      have hinv4 : ‖(z 4)⁻¹‖ ≤ 1 := by
        by_cases hk : i.2 = j.2
        · simpa [hk, hne] using ht4
        · simpa [hk, hne] using ht4
      rw [norm_inv] at hinv4
      have hpos : 0 < ‖z 4‖ := norm_pos_iff.mpr hne4
      have hge1 : (1 : ℝ) ≤ ‖z 4‖ := (inv_le_one_iff₀.mp hinv4).resolve_left (not_le.mpr hpos)
      exact le_antisymm hz4 hge1
    · intro hne
      have hne2 : z 2 ≠ 0 := hka hne
      have hinv2 : ‖(z 2)⁻¹‖ ≤ 1 := by
        by_cases hp : i.1 = j.1
        · simpa [hp, hne] using ht2
        · simpa [hp, hne] using ht2
      rw [norm_inv] at hinv2
      have hpos : 0 < ‖z 2‖ := norm_pos_iff.mpr hne2
      have hge1 : (1 : ℝ) ≤ ‖z 2‖ := (inv_le_one_iff₀.mp hinv2).resolve_left (not_le.mpr hpos)
      exact le_antisymm hz2 hge1
  · rintro ⟨⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩, h4eq, h2eq⟩
    have hne4 : i.1 ≠ j.1 → z 4 ≠ 0 := fun hne => by
      intro h0
      have := h4eq hne
      simp [h0] at this
    have hne2 : i.2 ≠ j.2 → z 2 ≠ 0 := fun hne => by
      intro h0
      have := h2eq hne
      simp [h0] at this
    refine ⟨⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩, ⟨hne4, hne2⟩, ?_⟩
    by_cases hk : i.2 = j.2 <;> by_cases hp : i.1 = j.1
    · simp [hk, hp, hz0, hz1, hz3, hz2, hz4]
    · simp [hk, hp, hz0, hz1, hz3, hz2, h4eq hp]
    · simp [hk, hp, hz0, hz1, hz3, hz4, h2eq hk]
    · simp [hk, hp, hz0, hz1, hz3, h2eq hk, h4eq hp]

private theorem isCompact_compactModelSkyOverlap (i j : K5Chart) :
    IsCompact {z : P9Pt | CompactModelSkyOverlap i j z} := by
  rw [compactModelSkyOverlap_eq_set]
  have hClosed : IsClosed {z : P9Pt | (i.1 ≠ j.1 → ‖z 4‖ = 1) ∧ (i.2 ≠ j.2 → ‖z 2‖ = 1)} := by
    have h1 : IsClosed {z : P9Pt | i.1 ≠ j.1 → ‖z 4‖ = 1} := by
      by_cases h : i.1 ≠ j.1
      · simpa [h] using isClosed_eq (continuous_apply 4).norm continuous_const
      · simp [h]
    have h2 : IsClosed {z : P9Pt | i.2 ≠ j.2 → ‖z 2‖ = 1} := by
      by_cases h : i.2 ≠ j.2
      · simpa [h] using isClosed_eq (continuous_apply 2).norm continuous_const
      · simp [h]
    exact h1.inter h2
  exact isCompact_compactModelSky.inter_right hClosed

private theorem reassociate_analyticAt {k : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : GenerationParam k × ℂ × E → ℂ}
    {p : GenerationParam k} {ε : ℂ} {x : E}
    (hf : AnalyticAt ℂ f (p, ε, x)) :
    AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × E => f (u.1.1, u.1.2, u.2)) ((p, ε), x) := by
  have hg : AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × E => (u.1.1, u.1.2, u.2))
      ((p, ε), x) :=
    (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  exact AnalyticAt.comp_of_eq hf hg rfl

end CocyclesAndAffine

theorem S_6_3_stored_cocycles_affine_v1_v1
    (hAffInv : T_5_7_affine_transition_inverse)
    (hAffCoc : T_5_7_affine_transition_cocycle) :
    T_6_3_stored_cocycles_affine_v1 := by
  intro k P a W B ha hB
  obtain ⟨_, hRetCompact, _, _, _, _⟩ := ha
  obtain ⟨hNear, hBuf, hTc1, _, hSkyCore, hAna, _, _, hAmp⟩ := hB
  obtain ⟨_, hDir1, hAffPos, _, _, _, _, _, ⟨_, _, hRanges⟩⟩ := hBuf
  have hKParam : IsCompact (a.retained ×ˢ Metric.closedBall (0 : ℂ) B.Tc) :=
    hRetCompact.prod (isCompact_closedBall 0 B.Tc)
  -- Part (1): chart identities, overlap inverses, and triple-overlap cocycles
  have hAlg : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      let O := (B.ray p ε).2.1
      (∀ i, ∀ z ∈ B.D.chart i,
        storedPoint (B.Y p ε) i i z = z ∧
        B.Y p ε (.multiplier i i false) z = 1 ∧
        storedOptical (B.Y p ε) i i false z = 1 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          storedAffine (B.Y p ε) i i (z, t) = (z, t)) ∧
      (∀ i j, ∀ z ∈ O i j,
        let w := storedPoint (B.Y p ε) i j z
        w ∈ O j i ∧
        storedPoint (B.Y p ε) j i w = z ∧
        B.Y p ε (.multiplier i j false) z * B.Y p ε (.multiplier i j true) z = 1 ∧
        B.Y p ε (.multiplier j i false) w * B.Y p ε (.multiplier i j false) z = 1 ∧
        storedOptical (B.Y p ε) i j false z * storedOptical (B.Y p ε) i j true z = 1 ∧
        storedOptical (B.Y p ε) i j true z * storedOptical (B.Y p ε) i j false z = 1 ∧
        storedOptical (B.Y p ε) j i false w * storedOptical (B.Y p ε) i j false z = 1 ∧
        storedOptical (B.Y p ε) i j false z * storedOptical (B.Y p ε) j i false w = 1 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius →
          storedAffine (B.Y p ε) j i (storedAffine (B.Y p ε) i j (z, t)) = (z, t)) ∧
      ∀ i j l, ∀ z ∈ O i j, storedPoint (B.Y p ε) i j z ∈ O j l →
        let w := storedPoint (B.Y p ε) i j z
        z ∈ O i l ∧
        storedPoint (B.Y p ε) j l w = storedPoint (B.Y p ε) i l z ∧
        B.Y p ε (.multiplier j l false) w * B.Y p ε (.multiplier i j false) z =
          B.Y p ε (.multiplier i l false) z ∧
        storedOptical (B.Y p ε) j l false w * storedOptical (B.Y p ε) i j false z =
          storedOptical (B.Y p ε) i l false z ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius →
          storedAffine (B.Y p ε) j l (storedAffine (B.Y p ε) i j (z, t)) =
            storedAffine (B.Y p ε) i l (z, t) := by
    intro p hp ε hε
    obtain ⟨_, _, _, _, hGeom, hSec, _, hOptics, _⟩ := hAmp p hp ε hε
    rcases hRayEq : B.ray p ε with ⟨U, O, φ, α, c, Q, _, _, _, _, _⟩
    rw [hRayEq] at hGeom hSec hOptics
    dsimp only at hGeom hSec hOptics ⊢
    obtain ⟨hUeq, _, _, _, _, _, _, hAtlas, hBundle, hRel⟩ := hGeom
    obtain ⟨_, hOsub, hId, _, hMaps, hInv, hCoc, _⟩ := hAtlas
    obtain ⟨_, hBid, hBcoc⟩ := hBundle
    have hSecEq : ∀ i j, ∀ z ∈ O i j,
        (fun q => B.Y p ε (.cauchy j q) (φ i j z)) =
          (storedOptical (B.Y p ε) i j false z).mulVec (fun q => B.Y p ε (.cauchy i q) z) := by
      intro i j z hz
      exact hSec.2 i j z hz ((hOsub i j).2 hz) ((hOsub j i).2 (hMaps i j hz))
    -- Chart identities
    have hChartId : ∀ i, ∀ z ∈ B.D.chart i,
        storedPoint (B.Y p ε) i i z = z ∧
        B.Y p ε (.multiplier i i false) z = 1 ∧
        storedOptical (B.Y p ε) i i false z = 1 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          storedAffine (B.Y p ε) i i (z, t) = (z, t) := by
      intro i z hz
      have hzU : z ∈ U i := by rw [hUeq]; exact hz
      have hzO : z ∈ O i i := by rw [(hId i).1]; exact hzU
      have hφz : φ i i z = z := (hId i).2 z hzU
      obtain ⟨hPhiEq, hCeq, _, _, _, hDet⟩ := hRel i i z hzO
      have hB1 : storedOptical (B.Y p ε) i i false z = 1 := hBid i z hzU
      have hC1 : c i i z = 1 := by rw [← hDet, hB1, Matrix.det_one]
      have hMul1 : B.Y p ε (.multiplier i i false) z = 1 := hCeq.symm.trans hC1
      refine ⟨hPhiEq.symm.trans hφz, hMul1, hB1, ?_⟩
      intro t ht
      obtain ⟨_, _, _, _, _, _, _, _, _, unit, si, sj,
        _, _, _, _, _, _, _, hUnit, _, _, _, hSi, hSj, _, hAff, _⟩ := hOptics i i z hzO
      have hUnit1 : unit = 1 := Units.ext (hUnit.trans hC1)
      have hSjEq : sj z = si z := p57State_eq_of_column_eq (by
        rw [hφz] at hSj
        exact hSj.trans hSi.symm)
      have hM : p57Adapt (φ i i) sj si (storedOptical (B.Y p ε) i i false) z = 1 := by
        simp only [p57Adapt, hφz, hSjEq, hB1, mul_one, p57Frame_inv_mul]
      obtain ⟨hA1, hA2⟩ := hAff t ht
      apply Prod.ext
      · funext q
        simpa [storedAffine, p57AffineMap, hφz] using hA1 q
      · simpa [storedAffine, p57AffineMap, hM, hUnit1, p57Translation] using hA2
    -- Overlap inverses
    have hOverlapInv : ∀ i j, ∀ z ∈ O i j,
        let w := storedPoint (B.Y p ε) i j z
        w ∈ O j i ∧
        storedPoint (B.Y p ε) j i w = z ∧
        B.Y p ε (.multiplier i j false) z * B.Y p ε (.multiplier i j true) z = 1 ∧
        B.Y p ε (.multiplier j i false) w * B.Y p ε (.multiplier i j false) z = 1 ∧
        storedOptical (B.Y p ε) i j false z * storedOptical (B.Y p ε) i j true z = 1 ∧
        storedOptical (B.Y p ε) i j true z * storedOptical (B.Y p ε) i j false z = 1 ∧
        storedOptical (B.Y p ε) j i false w * storedOptical (B.Y p ε) i j false z = 1 ∧
        storedOptical (B.Y p ε) i j false z * storedOptical (B.Y p ε) j i false w = 1 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius →
          storedAffine (B.Y p ε) j i (storedAffine (B.Y p ε) i j (z, t)) = (z, t) := by
      intro i j z hz
      obtain ⟨hPhiIJ, hCIJ, hMulInvIJ, hOptInvIJ, hOptRevIJ, hDetIJ⟩ := hRel i j z hz
      have hwEq : storedPoint (B.Y p ε) i j z = φ i j z := hPhiIJ.symm
      have hwO : φ i j z ∈ O j i := hMaps i j hz
      obtain ⟨hPhiJI, hCJI, _, _, _, hDetJI⟩ := hRel j i (φ i j z) hwO
      have hBack : φ j i (φ i j z) = z := hInv i j z hz
      have hBprod : storedOptical (B.Y p ε) j i false (φ i j z) *
          storedOptical (B.Y p ε) i j false z = 1 := by
        rw [hBcoc i j i z hz hwO, hBid i z ((hOsub i j).2 hz)]
      have hBunit : IsUnit (storedOptical (B.Y p ε) i j false z).det := by
        rw [hDetIJ, hCIJ]
        exact isUnit_iff_exists_inv.mpr ⟨B.Y p ε (.multiplier i j true) z, hMulInvIJ⟩
      have hMulR : storedOptical (B.Y p ε) i j false z *
          storedOptical (B.Y p ε) i j true z = 1 := by
        rw [hOptInvIJ]
        exact Matrix.mul_nonsing_inv _ hBunit
      have hMulL : storedOptical (B.Y p ε) i j true z *
          storedOptical (B.Y p ε) i j false z = 1 := by
        rw [hOptInvIJ]
        exact Matrix.nonsing_inv_mul _ hBunit
      have hBprodR : storedOptical (B.Y p ε) i j false z *
          storedOptical (B.Y p ε) j i false (φ i j z) = 1 := by
        rw [← hOptRevIJ]
        exact hMulR
      have hCprod : B.Y p ε (.multiplier j i false) (φ i j z) *
          B.Y p ε (.multiplier i j false) z = 1 := by
        rw [← hCJI, ← hCIJ, ← hDetJI, ← hDetIJ, ← Matrix.det_mul, hBprod, Matrix.det_one]
      refine ⟨by rw [hwEq]; exact hwO, by rw [hwEq]; exact hPhiJI.symm.trans hBack,
        hMulInvIJ, by rw [hwEq]; exact hCprod, hMulR, hMulL,
        by rw [hwEq]; exact hBprod, by rw [hwEq]; exact hBprodR, ?_⟩
      intro t ht ht2
      obtain ⟨_, _, _, _, _, _, _, _, _, uIJ, siIJ, sjIJ,
        _, _, _, _, _, _, _, huIJ, _, _, _, hSiIJ, hSjIJ, _, hAffIJ, _⟩ := hOptics i j z hz
      obtain ⟨_, _, _, _, _, _, _, _, _, uJI, sjJI, siJI,
        _, _, _, _, _, _, _, huJI, _, _, _, hSjJI, hSiJI, _, hAffJI, _⟩ :=
          hOptics j i (φ i j z) hwO
      have hSecIJ : (storedOptical (B.Y p ε) i j false z).mulVec (p57Column (siIJ z)) =
          p57Column (sjIJ (φ i j z)) := by
        rw [hSiIJ, hSjIJ]
        exact (hSecEq i j z hz).symm
      have hInvThm := hAffInv ℂ PUnit PUnit (Equiv.refl PUnit)
        (fun _ => sjIJ (φ i j z)) (fun _ => siIJ z)
        (fun _ => storedOptical (B.Y p ε) i j false z) (fun _ => uIJ)
        (fun _ => hSecIJ) (fun _ => hDetIJ.trans huIJ.symm)
      have hSjEq : sjJI (φ i j z) = sjIJ (φ i j z) :=
        p57State_eq_of_column_eq (hSjJI.trans hSjIJ.symm)
      have hSiEq : siJI z = siIJ z := p57State_eq_of_column_eq (by
        rw [hBack] at hSiJI
        exact hSiJI.trans hSiIJ.symm)
      have huJIeq : uJI = uIJ⁻¹ := by
        apply Units.ext
        have h1 : (uJI : ℂ) * (uIJ : ℂ) = 1 := by
          rw [huJI, huIJ, hCJI, hCIJ]
          exact hCprod
        exact mul_right_cancel₀ (Units.ne_zero uIJ) (by rw [h1, Units.inv_mul])
      have hBjiEq : storedOptical (B.Y p ε) j i false (φ i j z) =
          (storedOptical (B.Y p ε) i j false z)⁻¹ := hOptRevIJ.symm.trans hOptInvIJ
      let M_ij := p57Adapt (φ i j) sjIJ siIJ (storedOptical (B.Y p ε) i j false) z
      let M_ji := p57Adapt (φ j i) siJI sjJI (storedOptical (B.Y p ε) j i false) (φ i j z)
      have hMjiEq : M_ji = p57Adapt (Equiv.refl PUnit).symm (fun _ => siIJ z)
          (fun _ => sjIJ (φ i j z)) (fun _ => (storedOptical (B.Y p ε) i j false z)⁻¹) () := by
        simp only [M_ji, p57Adapt, hBack, hSiEq, hSjEq, hBjiEq]
      have hMijEq : M_ij = p57Adapt (Equiv.refl PUnit) (fun _ => sjIJ (φ i j z))
          (fun _ => siIJ z) (fun _ => storedOptical (B.Y p ε) i j false z) () := by
        simp only [M_ij, p57Adapt]
      have hAff1Eq : storedAffine (B.Y p ε) i j (z, t) =
          (φ i j z, (p57AffineMap (Equiv.refl PUnit) (fun _ => uIJ)
            (fun _ => p57Translation (M_ij 0 1) uIJ) ((), t)).2) := by
        obtain ⟨h1, h2⟩ := hAffIJ t ht
        apply Prod.ext
        · funext q
          simpa [storedAffine, p57AffineMap] using h1 q
        · simpa [storedAffine, p57AffineMap, M_ij] using h2
      have hAff2Eq : storedAffine (B.Y p ε) j i (φ i j z, (storedAffine (B.Y p ε) i j (z, t)).2) =
          (z, (p57AffineMap (Equiv.refl PUnit).symm (fun _ => uJI)
            (fun _ => p57Translation (M_ji 0 1) uJI) ((), (storedAffine (B.Y p ε) i j (z, t)).2)).2) := by
        obtain ⟨h1, h2⟩ := hAffJI (storedAffine (B.Y p ε) i j (z, t)).2 ht2
        apply Prod.ext
        · funext q
          simpa [storedAffine, p57AffineMap, hBack] using h1 q
        · simpa [storedAffine, p57AffineMap, M_ji] using h2
      have hTransEq : p57Translation (M_ji 0 1) uJI =
          -((uIJ : ℂ) * p57Translation (M_ij 0 1) uIJ) := by
        rw [hMjiEq, huJIeq, hMijEq]
        exact (hInvThm.1 ()).2.2.1
      have hSecond : (storedAffine (B.Y p ε) j i (storedAffine (B.Y p ε) i j (z, t))).2 = t := by
        have hFst : (storedAffine (B.Y p ε) i j (z, t)).1 = φ i j z := congrArg Prod.fst hAff1Eq
        have hPair : storedAffine (B.Y p ε) i j (z, t) =
            (φ i j z, (storedAffine (B.Y p ε) i j (z, t)).2) :=
          Prod.ext hFst rfl
        rw [hPair, hAff2Eq]
        have hS1 : (storedAffine (B.Y p ε) i j (z, t)).2 =
            (p57AffineMap (Equiv.refl PUnit) (fun _ => uIJ)
              (fun _ => p57Translation (M_ij 0 1) uIJ) ((), t)).2 := congrArg Prod.snd hAff1Eq
        rw [hS1, hTransEq, huJIeq, hMijEq]
        exact congrArg Prod.snd (hInvThm.2.1 ((), t))
      have hFirst : (storedAffine (B.Y p ε) j i (storedAffine (B.Y p ε) i j (z, t))).1 = z := by
        have hFst : (storedAffine (B.Y p ε) i j (z, t)).1 = φ i j z := congrArg Prod.fst hAff1Eq
        have hPair : storedAffine (B.Y p ε) i j (z, t) =
            (φ i j z, (storedAffine (B.Y p ε) i j (z, t)).2) :=
          Prod.ext hFst rfl
        rw [hPair, hAff2Eq]
      exact Prod.ext hFirst hSecond
    -- Triple-overlap cocycles
    have hTripleCoc : ∀ i j l, ∀ z ∈ O i j, storedPoint (B.Y p ε) i j z ∈ O j l →
        let w := storedPoint (B.Y p ε) i j z
        z ∈ O i l ∧
        storedPoint (B.Y p ε) j l w = storedPoint (B.Y p ε) i l z ∧
        B.Y p ε (.multiplier j l false) w * B.Y p ε (.multiplier i j false) z =
          B.Y p ε (.multiplier i l false) z ∧
        storedOptical (B.Y p ε) j l false w * storedOptical (B.Y p ε) i j false z =
          storedOptical (B.Y p ε) i l false z ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius →
          storedAffine (B.Y p ε) j l (storedAffine (B.Y p ε) i j (z, t)) =
            storedAffine (B.Y p ε) i l (z, t) := by
      intro i j l z hz hw
      obtain ⟨hPhiIJ, hCIJ, _, _, _, hDetIJ⟩ := hRel i j z hz
      have hwEq : storedPoint (B.Y p ε) i j z = φ i j z := hPhiIJ.symm
      have hwO : φ i j z ∈ O j l := by rwa [← hwEq]
      obtain ⟨hzIL, hPhiCoc⟩ := hCoc i j l z hz hwO
      obtain ⟨hPhiJL, hCJL, _, _, _, hDetJL⟩ := hRel j l (φ i j z) hwO
      obtain ⟨hPhiIL, hCIL, _, _, _, hDetIL⟩ := hRel i l z hzIL
      have hBCoc : storedOptical (B.Y p ε) j l false (φ i j z) *
          storedOptical (B.Y p ε) i j false z = storedOptical (B.Y p ε) i l false z :=
        hBcoc i j l z hz hwO
      have hCCoc : B.Y p ε (.multiplier j l false) (φ i j z) *
          B.Y p ε (.multiplier i j false) z = B.Y p ε (.multiplier i l false) z := by
        rw [← hCJL, ← hCIJ, ← hCIL, ← hDetJL, ← hDetIJ, ← hDetIL, ← Matrix.det_mul, hBCoc]
      refine ⟨hzIL, by rw [hwEq]; exact hPhiJL.symm.trans (hPhiCoc.trans hPhiIL),
        by rw [hwEq]; exact hCCoc, by rw [hwEq]; exact hBCoc, ?_⟩
      intro t ht ht2
      obtain ⟨_, _, _, _, _, _, _, _, _, uIJ, siIJ, sjIJ,
        _, _, _, _, _, _, _, huIJ, _, _, _, hSiIJ, hSjIJ, _, hAffIJ, _⟩ := hOptics i j z hz
      obtain ⟨_, _, _, _, _, _, _, _, _, uJL, sjJL, slJL,
        _, _, _, _, _, _, _, huJL, _, _, _, hSjJL, hSlJL, _, hAffJL, _⟩ :=
          hOptics j l (φ i j z) hwO
      obtain ⟨_, _, _, _, _, _, _, _, _, uIL, siIL, slIL,
        _, _, _, _, _, _, _, huIL, _, _, _, hSiIL, hSlIL, _, hAffIL, _⟩ := hOptics i l z hzIL
      have hSjEq : sjJL (φ i j z) = sjIJ (φ i j z) :=
        p57State_eq_of_column_eq (hSjJL.trans hSjIJ.symm)
      have hSiEq : siIL z = siIJ z :=
        p57State_eq_of_column_eq (hSiIL.trans hSiIJ.symm)
      have hSlEq : slIL (φ i l z) = slJL (φ j l (φ i j z)) := p57State_eq_of_column_eq (by
        calc
          p57Column (slIL (φ i l z)) = (fun q => B.Y p ε (.cauchy l q) (φ i l z)) := hSlIL
          _ = (fun q => B.Y p ε (.cauchy l q) (φ j l (φ i j z))) := by rw [hPhiCoc]
          _ = p57Column (slJL (φ j l (φ i j z))) := hSlJL.symm)
      have huILeq : uIL = uJL * uIJ := by
        apply Units.ext
        rw [Units.val_mul, huIL, huJL, huIJ, hCIL, hCJL, hCIJ]
        exact hCCoc.symm
      have hSecJL : (storedOptical (B.Y p ε) j l false (φ i j z)).mulVec (p57Column (sjIJ (φ i j z))) =
          p57Column (slJL (φ j l (φ i j z))) := by
        rw [hSjIJ, hSlJL]
        exact (hSecEq j l (φ i j z) hwO).symm
      have hSecIJ : (storedOptical (B.Y p ε) i j false z).mulVec (p57Column (siIJ z)) =
          p57Column (sjIJ (φ i j z)) := by
        rw [hSiIJ, hSjIJ]
        exact (hSecEq i j z hz).symm
      have hCocThm := hAffCoc ℂ PUnit PUnit PUnit id id
        (fun _ => slJL (φ j l (φ i j z))) (fun _ => sjIJ (φ i j z)) (fun _ => siIJ z)
        (fun _ => storedOptical (B.Y p ε) j l false (φ i j z))
        (fun _ => storedOptical (B.Y p ε) i j false z)
        (fun _ => storedOptical (B.Y p ε) i l false z)
        (fun _ => uJL) (fun _ => uIJ) ()
        hBCoc.symm hSecJL hSecIJ (hDetJL.trans huJL.symm) (hDetIJ.trans huIJ.symm)
      let M_ij := p57Adapt (φ i j) sjIJ siIJ (storedOptical (B.Y p ε) i j false) z
      let M_jl := p57Adapt (φ j l) slJL sjJL (storedOptical (B.Y p ε) j l false) (φ i j z)
      let M_il := p57Adapt (φ i l) slIL siIL (storedOptical (B.Y p ε) i l false) z
      have hTransCoc : p57Translation (M_il 0 1) uIL =
          p57Translation (M_jl 0 1) uJL + (↑uJL⁻¹ : ℂ) * p57Translation (M_ij 0 1) uIJ := by
        have hMjl : M_jl = p57Adapt id (fun _ => slJL (φ j l (φ i j z)))
            (fun _ => sjIJ (φ i j z)) (fun _ => storedOptical (B.Y p ε) j l false (φ i j z)) () := by
          simp only [M_jl, p57Adapt, hSjEq]
        have hMij : M_ij = p57Adapt id (fun _ => sjIJ (φ i j z)) (fun _ => siIJ z)
            (fun _ => storedOptical (B.Y p ε) i j false z) () := by
          simp only [M_ij, p57Adapt]
        have hMil : M_il = p57Adapt (id ∘ id) (fun _ => slJL (φ j l (φ i j z)))
            (fun _ => siIJ z) (fun _ => storedOptical (B.Y p ε) i l false z) () := by
          simp only [M_il, p57Adapt, hSlEq, hSiEq]
        rw [hMil, hMjl, hMij, huILeq]
        exact hCocThm.2.2.2
      obtain ⟨h1IJ, h2IJ⟩ := hAffIJ t ht
      have hFstIJ : (storedAffine (B.Y p ε) i j (z, t)).1 = φ i j z := by
        funext q; simpa [storedAffine, p57AffineMap] using h1IJ q
      have hSndIJ : (storedAffine (B.Y p ε) i j (z, t)).2 =
          (↑uIJ⁻¹ : ℂ) * t + p57Translation (M_ij 0 1) uIJ := by
        simpa [storedAffine, p57AffineMap, M_ij] using h2IJ
      have hPairIJ : storedAffine (B.Y p ε) i j (z, t) =
          (φ i j z, (storedAffine (B.Y p ε) i j (z, t)).2) := Prod.ext hFstIJ rfl
      obtain ⟨h1JL, h2JL⟩ := hAffJL (storedAffine (B.Y p ε) i j (z, t)).2 ht2
      obtain ⟨h1IL, h2IL⟩ := hAffIL t ht
      rw [hPairIJ]
      apply Prod.ext
      · funext q
        have hL : (storedAffine (B.Y p ε) j l (φ i j z, (storedAffine (B.Y p ε) i j (z, t)).2)).1 q =
            φ j l (φ i j z) q := by
          simpa [storedAffine, p57AffineMap] using h1JL q
        have hR : (storedAffine (B.Y p ε) i l (z, t)).1 q = φ i l z q := by
          simpa [storedAffine, p57AffineMap] using h1IL q
        rw [hL, hR, hPhiCoc]
      · have hL : (storedAffine (B.Y p ε) j l (φ i j z, (storedAffine (B.Y p ε) i j (z, t)).2)).2 =
            (↑uJL⁻¹ : ℂ) * (storedAffine (B.Y p ε) i j (z, t)).2 +
              p57Translation (M_jl 0 1) uJL := by
          simpa [storedAffine, p57AffineMap, M_jl] using h2JL
        have hR : (storedAffine (B.Y p ε) i l (z, t)).2 =
            (↑uIL⁻¹ : ℂ) * t + p57Translation (M_il 0 1) uIL := by
          simpa [storedAffine, p57AffineMap, M_il] using h2IL
        rw [hL, hR, hSndIJ, hTransCoc, huILeq, mul_inv_rev, Units.val_mul]
        ring
    exact ⟨hChartId, hOverlapInv, hTripleCoc⟩
  -- Part (2): uniform non-vacuous central nested fiber radius `rAff > 0`
  have hUniformAff : ∃ rAff : ℝ, 0 < rAff ∧ rAff ≤ B.D.affineRadius ∧
      ∃ Wset : K5Chart → K5Chart → Set P9Pt,
        (∀ i j, IsOpen (Wset i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ Wset i j) ∧
        ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i j,
          ∀ z ∈ Wset i j ∩ (B.ray p ε).2.1 i j, ∀ t ∈ Metric.ball (0 : ℂ) rAff,
            (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius := by
    have hPerPair : ∀ (i j : K5Chart),
        ∃ (rij : ℝ) (Wij : Set P9Pt),
          0 < rij ∧ IsOpen Wij ∧ {z | CompactModelSkyOverlap i j z} ⊆ Wij ∧
          ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
            ∀ z ∈ Wij ∩ (B.ray p ε).2.1 i j, ∀ t ∈ Metric.ball (0 : ℂ) rij,
              (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius := by
      intro i j
      let Kparam := a.retained ×ˢ Metric.closedBall (0 : ℂ) B.Tc
      let Kz : Set P9Pt := {z | CompactModelSkyOverlap i j z}
      let f : (GenerationParam k × ℂ) × (P9Pt × ℂ) → ℂ :=
        fun u => B.Y u.1.1 u.1.2 (.affine i j (Fin.last 5)) u.2
      let Sgood : Set ((GenerationParam k × ℂ) × (P9Pt × ℂ)) :=
        f ⁻¹' Metric.ball (0 : ℂ) B.D.affineRadius
      have hSubGood : Kparam ×ˢ (Kz ×ˢ {(0 : ℂ)}) ⊆ interior Sgood := by
        rintro ⟨⟨p, ε⟩, ⟨z, t⟩⟩ ⟨⟨hp, hε⟩, ⟨hz, ht⟩⟩
        have ht0 : t = 0 := ht
        subst ht0
        have hModel : ModelSkyOverlap B.D i j z :=
          ⟨⟨hz.1.1, lt_of_le_of_lt hz.1.2.1 hDir1, lt_of_le_of_lt hz.1.2.2 hDir1⟩,
            hz.2.1,
            ⟨hz.2.2.1, lt_of_le_of_lt hz.2.2.2.1 hDir1, lt_of_le_of_lt hz.2.2.2.2 hDir1⟩⟩
        obtain ⟨_, _, _, _, _, _, hCent, hOptics, _, _, _, _, hHit0, _, _⟩ :=
          hAmp p (hNear.2.1 hp) ε hε
        have hTau0 : B.Y p ε (.hitTime i j) z = 0 := hHit0 i j z hModel
        have hf0 : f ((p, ε), (z, 0)) = 0 := by
          rcases hRayEq : B.ray p ε with ⟨U, O, φ, α, c, Q, _, _, _, _, _⟩
          rw [hRayEq] at hCent hOptics
          have hzO : z ∈ O i j := (hCent.2.2.2.2.2.2 i j z hModel).1
          obtain ⟨_, _, _, _, _, _, _, _, F, unit, si, sj,
            _, _, _, hFund, _, _, _, _, _, _, _, _, _, hDisp, hAff, _⟩ := hOptics i j z hzO
          have hF0 : F 0 = 1 := hFund.2.2.1
          have hM01 : (p57Adapt (φ i j) sj si (storedOptical (B.Y p ε) i j false) z) 0 1 = 0 := by
            rw [hDisp, hTau0, hF0]
            simp [generationAffineDisplacement]
          have hVal := (hAff 0 (Metric.mem_ball_self hAffPos)).2
          simpa [f, p57AffineMap, p57Translation, hM01] using hVal
        have hAnaPt : AnalyticAt ℂ f ((p, ε), (z, 0)) := by
          have hcomp : componentAnalyticOn (E := P9Pt × ℂ) B.nearby B.Tc
              (B.D.parent (.affine i j (Fin.last 5)))
              (fun p' ε' => B.Y p' ε' (.affine i j (Fin.last 5))) :=
            hAna (.affine i j (Fin.last 5))
          have hInCore : (z, (0 : ℂ)) ∈ B.D.core (.affine i j (Fin.last 5)) :=
            hSkyCore (.affine i j (Fin.last 5)) ⟨hz, rfl⟩
          have hInParent : (z, (0 : ℂ)) ∈ B.D.parent (.affine i j (Fin.last 5)) :=
            (hRanges (.affine i j (Fin.last 5))).2.2.1 hInCore
          exact reassociate_analyticAt (E := P9Pt × ℂ)
            (hcomp (p, ε, (z, 0)) ⟨hNear.2.1 hp, hε, hInParent⟩)
        rw [mem_interior_iff_mem_nhds]
        exact hAnaPt.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by rw [hf0]; exact Metric.mem_ball_self hAffPos))
      obtain ⟨Uparam, Uzt, _, hUztOpen, hKparamSub, hKztSub, hProd1⟩ :=
        generalized_tube_lemma hKParam
          ((isCompact_compactModelSkyOverlap i j).prod isCompact_singleton)
          isOpen_interior hSubGood
      obtain ⟨Wij, Wt, hWijOpen, hWtOpen, hKzSub, h0Wt, hProd2⟩ :=
        generalized_tube_lemma (isCompact_compactModelSkyOverlap i j) isCompact_singleton
          hUztOpen hKztSub
      obtain ⟨rij, hrijPos, hrijSub⟩ := Metric.isOpen_iff.mp hWtOpen 0 (h0Wt rfl)
      refine ⟨rij, Wij, hrijPos, hWijOpen, hKzSub, ?_⟩
      intro p hp ε hε z hz t ht
      have hzt : (z, t) ∈ Uzt := hProd2 ⟨hz.1, hrijSub ht⟩
      have hIn : ((p, ε), (z, t)) ∈ Sgood := interior_subset (hProd1 ⟨hKparamSub ⟨hp, hε⟩, hzt⟩)
      exact hIn
    choose rPair Wset hrPos hWopen hWsub hWbound using hPerPair
    let pairs : Finset (K5Chart × K5Chart) := Finset.univ
    have hpairs : pairs.Nonempty := ⟨((false, false), (false, false)), Finset.mem_univ _⟩
    let rMin : ℝ := pairs.inf' hpairs (fun ij => rPair ij.1 ij.2)
    have hrMinPos : 0 < rMin := (Finset.lt_inf'_iff hpairs).mpr fun ij _ => hrPos ij.1 ij.2
    refine ⟨min B.D.affineRadius rMin, lt_min hAffPos hrMinPos, min_le_left _ _, Wset,
      fun i j => ⟨hWopen i j, hWsub i j⟩, ?_⟩
    intro p hp ε hε i j z hz t ht
    have htPair : t ∈ Metric.ball (0 : ℂ) (rPair i j) := by
      apply Metric.ball_subset_ball _ ht
      exact (min_le_right _ _).trans (Finset.inf'_le (fun p : K5Chart × K5Chart => rPair p.1 p.2)
        (Finset.mem_univ (i, j)))
    exact hWbound i j p hp ε hε z hz t htPair
  exact ⟨hAlg, hUniformAff⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
