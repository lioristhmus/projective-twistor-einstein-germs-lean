module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kernel_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kernel_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_transitions
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_weights
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_negative
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

theorem S_4_2_sky_kernel_section_v1 (localFrame : T_4_2_sky_kernel_frame)
    (transitions : T_4_2_sky_normal_transitions) (weights : T_4_2_sky_normal_weights)
    (negative : T_p1p1_section_negative) : T_4_2_sky_kernel_section := by
  classical
  intro ι U O φ α c S x atlas contact sky hol s sect ker
  obtain ⟨μ,secμ,nzμ,first,second⟩ := weights _ _ _ _ _ _ S x atlas contact sky hol
  let q (a b : Bool) (A : ι) (y : ℂ × ℂ) := atlasCoord φ (S x a b y) A
  let C (a b : Bool) (z : ℂ × ℂ) (A : ι) (v : Fin 5 → ℂ) (t : ℂ × ℂ) :=
    formDeriv (α A) (q a b A z) v (fderiv ℂ (q a b A) z t) / μ a b z A
  let pair (a b : Bool) (z : ℂ × ℂ) (A : ι) (v : Fin 5 → ℂ) :=
    (C a b z A v (1,0),C a b z A v (0,1))
  let K := skyTangentRange φ (S x)
  choose V hV using fun a b z A => (K a b z A).mkQ_surjective (s a b z A)
  have self (a b : Bool) (z : ℂ × ℂ) : P1P1Same a b z a b z :=
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  let home (a b : Bool) (z : ℂ × ℂ) := (S x a b z).1
  have homeVis a b z : AtlasInChart O (S x a b z) (home a b z) :=
    (sky.1 _ _ _ _ _ _ (self a b z)).1
  let F (a b : Bool) (z : ℂ × ℂ) := pair a b z (home a b z) (V a b z (home a b z))
  have frameAt a b z A (ha : AtlasInChart O (S x a b z) A) :=
    localFrame _ _ _ _ _ _ S x atlas contact sky hol a b z A ha
      (fun y => μ a b y A) (nzμ a b z A ha)
      ((secμ.1 a b A z ha).differentiableAt (hol a b z A ha).1)
  have samePair a b z A (hA : AtlasInChart O (S x a b z) A) (v w : Fin 5 → ℂ)
      (hv : α A (q a b A z) v = 0) (hw : α A (q a b A z) w = 0) :
      (K a b z A).mkQ v = (K a b z A).mkQ w ↔ pair a b z A v = pair a b z A w := by
    obtain ⟨_,out,_,ho,E,hE⟩ := frameAt a b z A hA
    have fv := hE v ((ho v).trans hv)
    have fw := hE w ((ho w).trans hw)
    change E _ = pair a b z A v at fv
    change E _ = pair a b z A w at fw
    rw [← fv,← fw, E.injective.eq_iff]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have readAt a b z A (hA : AtlasInChart O (S x a b z) A)
      (v : Fin 5 → ℂ) (hv : (K a b z A).mkQ v = s a b z A) :
      F a b z = pair a b z A v := by
    let B := home a b z
    have hB := homeVis a b z
    let u := V a b z B
    let w := fderiv ℂ (φ B A) (q a b B z) u
    have hu := hV a b z B
    have hw := sect.2 a b z a b z B A (self a b z) hB hA u hu
    have ku := ker a b z B hB u hu
    have eq := (samePair a b z A hA w v (ker _ _ _ _ hA _ hw) (ker _ _ _ _ hA _ hv)).mp (hw.trans hv.symm)
    refine Eq.trans ?_ eq
    have tr := (transitions _ _ _ _ _ _ S x atlas contact sky hol a b a b z z B A (self a b z) hB hA).2.2.2.2 u ku
    have m := secμ.2.1 a b z B A hB hA
    have nz : c B A (q a b B z) ≠ 0 := by
      intro h
      apply nzμ _ _ _ _ hA
      change μ a b z A = c B A (q a b B z) * μ a b z B at m
      rw [m,h,zero_mul]
    have rel (t : ℂ × ℂ) : C a b z B u t = C a b z A w t := by
      have Dt := tr t
      change formDeriv (α A) (q a b A z) w
        (fderiv ℂ (q a b A) z (fderiv ℂ (fun y : ℂ × ℂ =>
          (if a = a then y.1 else y.1⁻¹, if b = b then y.2 else y.2⁻¹)) z t)) = _ at Dt
      simp at Dt
      unfold C
      rw [Dt,m,mul_div_mul_left _ _ nz]
    exact Prod.ext (rel (1,0)) (rel (0,1))
  have dF a b : Differentiable ℂ (F a b) := by
    intro z
    let A := home a b z
    have hA := homeVis a b z
    obtain ⟨V',near⟩ := sect.1 a b z A hA
    have here := near.self_of_nhds
    have eq : F a b =ᶠ[𝓝 z] fun y => pair a b y A (V' y) :=
      near.mono fun y hy => readAt _ _ _ _ hy.2.1 _ hy.2.2
    have d := (frameAt a b z A hA).1 V' here.1
    exact ((d (1,0)).prodMk (d (0,1))).congr_of_eventuallyEq eq
  have spin1 (b : Bool) (z : ℂ × ℂ) (hz : z.1 ≠ 0) :
      (F false b z).1 = z.1⁻¹ * (-(F true b (z.1⁻¹,z.2)).1) ∧ (F false b z).2 = z.1 * (F true b (z.1⁻¹,z.2)).2 := by
    let z' := (z.1⁻¹,z.2)
    let A := home false b z
    let B := home true b z'
    let v := V false b z A
    let w := fderiv ℂ (φ A B) (q false b A z) v
    have hA := homeVis false b z
    have hB := homeVis true b z'
    have hv := hV false b z A
    have hs : P1P1Same false b z true b z' := ⟨Or.inr ⟨by decide,hz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    have hw := sect.2 _ _ _ _ _ _ _ _ hs hA hB v hv
    have H := first b z A B hz hA hB v (ker _ _ _ _ hA _ hv)
    have read := readAt true b z' B hB w hw
    change (F false b z).1 = _ ∧ (F false b z).2 = _
    change (F false b z).1 = z.1⁻¹ * (-(F true b z').1) ∧ (F false b z).2 = z.1 * (F true b z').2
    rw [read]
    exact H
  have spin2 (a : Bool) (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
      (F a false z).1 = z.2 * (F a true (z.1,z.2⁻¹)).1 ∧ (F a false z).2 = z.2⁻¹ * (-(F a true (z.1,z.2⁻¹)).2) := by
    let z' := (z.1,z.2⁻¹)
    let A := home a false z
    let B := home a true z'
    let v := V a false z A
    let w := fderiv ℂ (φ A B) (q a false A z) v
    have hA := homeVis a false z
    have hB := homeVis a true z'
    have hv := hV a false z A
    have hs : P1P1Same a false z a true z' := ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hz,rfl⟩⟩
    have hw := sect.2 _ _ _ _ _ _ _ _ hs hA hB v hv
    have H := second a z A B hz hA hB v (ker _ _ _ _ hA _ hv)
    have read := readAt a true z' B hB w hw
    change (F a false z).1 = _ ∧ (F a false z).2 = _
    change (F a false z).1 = z.2 * (F a true z').1 ∧ (F a false z).2 = z.2⁻¹ * (-(F a true z').2)
    rw [read]
    exact H

  let s₁ := fun (a b : Bool) z => if a then -(F a b z).1 else (F a b z).1
  let s₂ := fun (a b : Bool) z => if b then -(F a b z).2 else (F a b z).2
  have h₁ := negative (-1) 1 s₁ (by decide)
    (fun a b => by
      cases a
      · simpa [s₁] using (dF false b).fst
      · simpa [s₁] using (dF true b).fst.neg)
    (fun b z hz => by simpa [s₁] using (spin1 b z hz).1)
    (fun a z hz => by cases a <;> simp [s₁,(spin2 _ z hz).1])
  have h₂ := negative 1 (-1) s₂ (by decide)
    (fun a b => by
      cases b
      · simpa [s₂] using (dF a false).snd
      · simpa [s₂] using (dF a true).snd.neg)
    (fun b z hz => by cases b <;> simp [s₂,(spin1 _ z hz).2])
    (fun a z hz => by simpa [s₂] using (spin2 a z hz).2)
  intro a b z A hA
  have v := hV a b z A
  have e₁ : (F a b z).1 = 0 := by
    cases a
    · simpa [s₁] using h₁ false b z
    · simpa [s₁] using h₁ true b z
  have e₂ : (F a b z).2 = 0 := by
    cases b
    · simpa [s₂] using h₂ a false z
    · simpa [s₂] using h₂ a true z
  have hzero : pair a b z A (V a b z A) = pair a b z A 0 := by
    rw [← readAt _ _ _ _ hA _ v,show F a b z = (0,0) from Prod.ext e₁ e₂]
    simp [pair,C,formDeriv]
  rw [← v]
  exact ((samePair a b z A hA _ 0 (ker _ _ _ _ hA _ v) (map_zero _)).mpr hzero).trans (map_zero _)
end ProjectiveTwistorEinsteinGerms.Cards
