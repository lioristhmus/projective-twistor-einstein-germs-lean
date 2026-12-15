module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_inverse_affine_translation_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

theorem S_9_7_stored_inverse_affine_translation_v1_v1 : T_9_7_stored_inverse_affine_translation_v1 := by
  intro k P a W B ℓ ℓMax K Cc hB p hp ε hε Y S i j z hz c read b w
  have hR : 0 < B.D.affineRadius := hB.1.2.1.2.2.1
  have h0 : (0 : ℂ) ∈ Metric.ball 0 B.D.affineRadius := mem_ball_self hR
  have hStorage := hB.1.2.2.2.2.2.2.2.2 p hp ε hε
  have hGeom := hStorage.2.2.2.2.1
  have hRead := hGeom.2.2.2.2.2.2.2.2.2 i j z hz
  have hPoint : S.2.2.1 i j z = w := hRead.1
  have hMult : S.2.2.2.2.1 i j z = c := hRead.2.1
  have hOpt := (hB.2.2.2.2.2.1 p hp ε hε).2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, unit, si, sj, _, _, _, _, _, _, _, hUnit,
    _, _, _, hSi, hSj, _, hAffine, _⟩ := hOpt i j z hz
  have hUnitEq : (unit : ℂ) = c := hUnit.trans hMult
  have hc : c ≠ 0 := hUnitEq ▸ unit.ne_zero
  let M := p57Adapt (S.2.2.1 i j) sj si (storedOptical Y i j false) z
  have hInv : (↑unit⁻¹ : ℂ) = c⁻¹ := by rw [Units.val_inv_eq_inv_val, hUnitEq]
  have hLine (t : ℂ) (ht : t ∈ Metric.ball 0 B.D.affineRadius) :
      storedAffine Y i j (z, t) = (w, c⁻¹ * t - c⁻¹ * M 0 1) := by
    have hd := hAffine t ht
    apply Prod.ext
    · funext r
      have hr : Y (.affine i j r.castSucc) (z, t) = S.2.2.1 i j z r := hd.1 r
      exact hr.trans (congrFun hPoint r)
    · have hr : (storedAffine Y i j (z, t)).2 = (↑unit⁻¹ : ℂ) * t + (-(↑unit⁻¹ : ℂ)) * M 0 1 := hd.2
      rw [hr, hInv]
      ring
  have hZero : (storedAffine Y i j (z, 0)).2 = -(c⁻¹ * M 0 1) :=
    by simpa only [mul_zero, zero_sub] using congrArg Prod.snd (hLine 0 h0)
  have hb : b = M 0 1 := by
    change -c * (storedAffine Y i j (z, 0)).2 = M 0 1
    rw [hZero]
    calc
      _ = (c * c⁻¹) * M 0 1 := by ring
      _ = M 0 1 := by rw [mul_inv_cancel₀ hc, one_mul]
  refine ⟨?_, hc, ?_, si, sj, hSi, hPoint ▸ hSj, hb⟩
  · have hAn := hB.1.2.2.2.2.2.1
    obtain ⟨_, _, hParent⟩ := hB.1.2.1.2.2.2.2.2.2.2.2
    have hcDom := (hParent (.multiplier i j false)).2.2.1 (hGeom.2.2.2.1 i j false hz)
    have hAffDom := (hParent (.affine i j (Fin.last 5))).2.2.1
      (hGeom.2.2.2.2.2.2.1 i j z hz 0 h0 (Fin.last 5))
    have hCA := hAn (.multiplier i j false) (p, ε, z) ⟨hp, hε, hcDom⟩
    have hFA := hAn (.affine i j (Fin.last 5)) (p, ε, z, 0) ⟨hp, hε, hAffDom⟩
    let J : GenerationParam k × ℂ × P9Pt → GenerationParam k × ℂ × P9Pt × ℂ :=
      fun x => (x.1, x.2.1, x.2.2, 0)
    have hJ : AnalyticAt ℂ J (p, ε, z) :=
      analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
        ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_const))
    exact hCA.neg.fun_mul (hFA.comp_of_eq hJ rfl)
  · intro t ht
    have h := hLine t ht
    refine ⟨by rw [hb]; exact h, ?_⟩
    rw [hb, congrArg Prod.snd h]
    calc
      _ = (c * c⁻¹) * t - (c * c⁻¹) * M 0 1 + M 0 1 := by ring
      _ = t := by rw [mul_inv_cancel₀ hc, one_mul, one_mul, sub_add_cancel]

end ProjectiveTwistorEinsteinGerms.Cards

end
