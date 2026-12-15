module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_polar_second_ruling
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_ruling_lines
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_polar_covector

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

private theorem pure_polar (lam π : Fin 2 → ℂ) (v : MPt) :
    metricPair metric (fun p : Index => lam p.1 * π p.2) v = rayKodModel lam π v := by
  rw [metricPair, Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul, rayKodModel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [metric_symmetric q p]
  ring

theorem S_4_3_marked_polar_second_ruling_v1 (hline : T_4_3_segre_ruling_lines)
    (hmetric : T_4_3_metric_polar_covector) : T_4_3_marked_polar_second_ruling := by
  intro Λ ι U O φ α c Q G H I Y T hobj a a' b z₁ z₁' z₂ i i' d d' w w' t t' ν ν' hi hi' ht ht' hp hp'
  obtain ⟨π,_,hk⟩ := hobj.2.2.1 b z₂
  obtain ⟨lam,hLam⟩ := hk a z₁ i hi
  obtain ⟨lam',hLam'⟩ := hk a' z₁' i' hi'
  have hdet := (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  obtain ⟨M,hM,_,hnd⟩ := hmetric metric metric_symmetric hdet
  have inj : Function.Injective M := by
    intro p q hpq
    by_contra hn
    have h0 : M (p-q) = 0 := by rw [map_sub,hpq,sub_self]
    exact hnd _ (sub_ne_zero.mpr hn) h0
  have row (c₁ : Bool × Bool) (z : ℂ × ℂ) (m n : ℂ) (l : Fin 2 → ℂ)
      (he : ∀ x, metricPair metric (m • nullDir c₁ z) x = n * rayKodModel l π x)
      (j : Fin 2) : m * p1Spinor c₁.2 z.2 j = (n * l (p1Hat c₁.1)) * π j := by
    have hvec : m • nullDir c₁ z = n • (fun p : Index => l p.1 * π p.2) := by
      apply inj
      ext x
      calc
        M (m • nullDir c₁ z) x = metricPair metric (m • nullDir c₁ z) x := hM _ _
        _ = n * rayKodModel l π x := he x
        _ = M (n • (fun p : Index => l p.1 * π p.2)) x := by
          rw [map_smul, smul_apply, smul_eq_mul, hM, pure_polar]
    have heq := congrFun hvec (p1Hat c₁.1,j)
    simpa only [nullDir,Pi.smul_apply,smul_eq_mul,
      show p1Spinor c₁.1 z.1 (p1Hat c₁.1) = 1 by simp [p1Spinor],one_mul,mul_assoc] using heq
  have r₁ := row d w t ν lam (fun x => (hp x).trans (congrArg (ν * ·) (hLam x)))
  have r₂ := row d' w' t' ν' lam' (fun x => (hp' x).trans (congrArg (ν' * ·) (hLam' x)))
  apply (hline.1 _ _ _ _).mp
  let p := p1Spinor d.2 w.2
  let q := p1Spinor d'.2 w'.2
  change p 0 * q 1 - p 1 * q 0 = 0
  have hzero : (t*t') * (p 0 * q 1 - p 1 * q 0) = 0 := by
    calc
      _ = (t*p 0)*(t'*q 1) - (t*p 1)*(t'*q 0) := by ring
      _ = 0 := by
        change (t*p1Spinor d.2 w.2 0)*(t'*p1Spinor d'.2 w'.2 1) -
          (t*p1Spinor d.2 w.2 1)*(t'*p1Spinor d'.2 w'.2 0) = 0
        rw [r₁ 0,r₂ 1,r₁ 1,r₂ 0]
        ring
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero ht ht')

end ProjectiveTwistorEinsteinGerms.Cards
