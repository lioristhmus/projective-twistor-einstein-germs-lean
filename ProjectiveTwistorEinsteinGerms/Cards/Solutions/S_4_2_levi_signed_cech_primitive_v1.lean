module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_levi_signed_cech_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_arbitrary_cover_h1
public import Mathlib.Analysis.Calculus.FDeriv.Mul
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_2_levi_signed_cech_primitive_v1 (vanish : T_4_2_sky_arbitrary_cover_h1) :
    T_4_2_levi_signed_cech_primitive := by
  intro κ r W cover
  dsimp only
  intro F hol cocycle fst snd
  let sign (a b : Bool) : ℂ := if (if r then a else b) then -1 else 1
  let A : ℤ := if r then -1 else 1
  let B : ℤ := if r then 1 else -1
  have hx (b : Bool) (t : ℂ) :
      sign false b * (if r then -t⁻¹ else t) = t ^ A * sign true b := by
    cases r <;> cases b <;> simp [sign,A]
  have hy (a : Bool) (t : ℂ) :
      sign a false * (if r then t else -t⁻¹) = t ^ B * sign a true := by
    cases r <;> cases a <;> simp [sign,B]
  have sq (a b : Bool) : sign a b * sign a b = 1 := by
    cases r <;> cases a <;> cases b <;> simp [sign]
  obtain ⟨e,de,diff,yinv,xinv⟩ := vanish κ A B (fun a b i => (W i).domain a b)
    (fun a b i j z => sign a b * F a b i j z) (by cases r <;> simp [A,B])
    (fun a b i => (W i).isOpen a b) (fun a b t z => cover a b (t,z))
    (fun a i t z hn => (W i).invariant (show P1P1Same a false (t,z) a true (t,z⁻¹) from
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hn,rfl⟩⟩))
    (fun b i t z hn => (W i).invariant (show P1P1Same false b (t,z) true b (t⁻¹,z) from
      ⟨Or.inr ⟨by decide,hn,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩))
    (fun a b i j => (differentiableOn_const (sign a b)).mul (hol a b i j))
    (by intro a b i j k z h; rw [← mul_add,cocycle _ _ _ _ _ _ h.1.1 h.1.2 h.2])
    (by intro a i j t z hn hi hj; rw [snd a i j (t,z) hn hi hj,← mul_assoc,hy,mul_assoc])
    (by intro b i j t z hn hi hj; rw [fst b i j (t,z) hn hi hj,← mul_assoc,hx,mul_assoc])
  refine ⟨fun a b i z => sign a b * e a b i z,fun a b i => (differentiableOn_const (sign a b)).mul (de a b i),?_,?_,?_⟩
  · intro a b i j z hi hj
    rw [← mul_sub,← diff a b i j z ⟨hi,hj⟩,← mul_assoc,sq,one_mul]
  · intro b i z hn hi
    change sign false b * e false b i (z.1,z.2) = _
    rw [xinv b i z.1 z.2 hn hi]
    cases r <;> cases b <;> simp [sign,A]
  · intro a i z hn hi
    change sign a false * e a false i (z.1,z.2) = _
    rw [yinv a i z.1 z.2 hn hi]
    cases r <;> cases a <;> simp [sign,B]
end ProjectiveTwistorEinsteinGerms.Cards
