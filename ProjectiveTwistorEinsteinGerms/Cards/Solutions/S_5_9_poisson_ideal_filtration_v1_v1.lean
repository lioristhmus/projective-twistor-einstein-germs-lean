module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_poisson_ideal_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import Mathlib.Analysis.Analytic.Linear

/-!
# Proof of Block I-D Card D1 (`T_5_9_poisson_ideal_filtration_v1`)

Expands `p9Bracket f g = p9ContactField f g - p9D 0 f * g` on an open set `U ⊆ ℂ^5` and applies
the ideal calculus `T_5_ideal_calculus` for `k5NormalIdx = {0, 1, 3}`:
- normal derivatives (`0, 1, 3`) drop ideal power by `1`,
- tangential derivatives (`2, 4`) preserve ideal power,
- coordinate `x 3` lies in `k5Ideal U 1` and `x 2` is holomorphic (`k5Ideal U 0`),
so every term lands in `k5Ideal U (a + b - 1)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proof of equation (37) (`{𝓘_Q^a, 𝓘_Q^b} ⊂ 𝓘_Q^{a + b - 1}`) from `T_5_ideal_calculus`. -/
theorem S_5_9_poisson_ideal_filtration_v1_v1
    (h_1 : T_5_ideal_calculus) :
    T_5_9_poisson_ideal_filtration_v1 := by
  intro U hU a b ha hb f g hf hg
  obtain ⟨c0, _, addSub, mul, gen, _, _, diffN, diffT, congr, _, _⟩ :=
    h_1 5 k5NormalIdx U hU
  have ha' : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hb' : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have h1a : 1 + (a - 1) = a := by omega
  have hab1 : a + (b - 1) = a + b - 1 := by omega
  have hab2 : a - 1 + b = a + b - 1 := by omega
  have dfN : ∀ j : Fin 5, p9D j f ∈ k5Ideal U (a - 1) := fun j =>
    diffN (a - 1) f j (ha'.symm ▸ hf)
  have dgN : ∀ j : Fin 5, p9D j g ∈ k5Ideal U (b - 1) := fun j =>
    diffN (b - 1) g j (hb'.symm ▸ hg)
  have df2 : p9D 2 f ∈ k5Ideal U a :=
    diffT a f 2 (by decide : (2 : Fin 5) ∉ k5NormalIdx) hf
  have df4 : p9D 4 f ∈ k5Ideal U a :=
    diffT a f 4 (by decide : (4 : Fin 5) ∉ k5NormalIdx) hf
  have dg2 : p9D 2 g ∈ k5Ideal U b :=
    diffT b g 2 (by decide : (2 : Fin 5) ∉ k5NormalIdx) hg
  have dg4 : p9D 4 g ∈ k5Ideal U b :=
    diffT b g 4 (by decide : (4 : Fin 5) ∉ k5NormalIdx) hg
  have hx2 : (fun x : P9Pt => x 2) ∈ k5Ideal U 0 :=
    (c0 _).2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticOnNhd U)
  have hx3 : (fun x : P9Pt => x 3) ∈ k5Ideal U 1 :=
    gen 3 (by decide : (3 : Fin 5) ∈ k5NormalIdx)
  have hterm1 : (fun x => (f x - x 2 * p9D 2 f x - x 3 * p9D 3 f x) * p9D 0 g x) ∈
      k5Ideal U (a + b - 1) := by
    have h2 : (fun x => x 2) * p9D 2 f ∈ k5Ideal U a :=
      zero_add a ▸ mul 0 a _ _ hx2 df2
    have h3 : (fun x => x 3) * p9D 3 f ∈ k5Ideal U a :=
      h1a ▸ mul 1 (a - 1) _ _ hx3 (dfN 3)
    have hcoeff : (f - (fun x => x 2) * p9D 2 f) - (fun x => x 3) * p9D 3 f ∈ k5Ideal U a :=
      (addSub a _ _ (addSub a _ _ hf h2).2 h3).2
    exact hab1 ▸ mul a (b - 1) _ _ hcoeff (dgN 0)
  have hterm2 : (fun x => p9D 2 f x * p9D 1 g x) ∈ k5Ideal U (a + b - 1) :=
    hab1 ▸ mul a (b - 1) _ _ df2 (dgN 1)
  have hterm3 : (fun x => p9D 3 f x * p9D 4 g x) ∈ k5Ideal U (a + b - 1) :=
    hab2 ▸ mul (a - 1) b _ _ (dfN 3) dg4
  have hterm4 : (fun x => (x 2 * p9D 0 f x - p9D 1 f x) * p9D 2 g x) ∈
      k5Ideal U (a + b - 1) := by
    have h20 : (fun x => x 2) * p9D 0 f ∈ k5Ideal U (a - 1) :=
      zero_add (a - 1) ▸ mul 0 (a - 1) _ _ hx2 (dfN 0)
    have hcoeff : (fun x => x 2) * p9D 0 f - p9D 1 f ∈ k5Ideal U (a - 1) :=
      (addSub (a - 1) _ _ h20 (dfN 1)).2
    exact hab2 ▸ mul (a - 1) b _ _ hcoeff dg2
  have hterm5 : (fun x => (x 3 * p9D 0 f x - p9D 4 f x) * p9D 3 g x) ∈
      k5Ideal U (a + b - 1) := by
    have h30 : (fun x => x 3) * p9D 0 f ∈ k5Ideal U a :=
      h1a ▸ mul 1 (a - 1) _ _ hx3 (dfN 0)
    have hcoeff : (fun x => x 3) * p9D 0 f - p9D 4 f ∈ k5Ideal U a :=
      (addSub a _ _ h30 df4).2
    exact hab1 ▸ mul a (b - 1) _ _ hcoeff (dgN 3)
  have hterm6 : (fun x => p9D 0 f x * g x) ∈ k5Ideal U (a + b - 1) :=
    hab2 ▸ mul (a - 1) b _ _ (dfN 0) hg
  have hs12 := (addSub (a + b - 1) _ _ hterm1 hterm2).1
  have hs123 := (addSub (a + b - 1) _ _ hs12 hterm3).1
  have hs1234 := (addSub (a + b - 1) _ _ hs123 hterm4).1
  have hs12345 := (addSub (a + b - 1) _ _ hs1234 hterm5).1
  have hall := (addSub (a + b - 1) _ _ hs12345 hterm6).2
  exact congr (a + b - 1) _ (p9Bracket f g) hall fun _ _ => rfl

end ProjectiveTwistorEinsteinGerms.Cards

end
