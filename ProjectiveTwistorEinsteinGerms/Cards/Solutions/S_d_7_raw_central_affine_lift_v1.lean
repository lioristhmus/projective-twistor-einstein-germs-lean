module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_affine_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_arbitrary_cover_h1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_negative
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

private theorem rawAffineSameChart {ι : Type} (seed : RawCentralContactSeed ι)
    {p q : ι × (Fin 5 → ℂ)} (same : AtlasSame seed.O seed.phi p q) (i : ι) :
    (AtlasInChart seed.O p i ↔ AtlasInChart seed.O q i) ∧
      (AtlasInChart seed.O p i → atlasCoord seed.phi p i = atlasCoord seed.phi q i) := by
  have back : q.2 ∈ seed.O q.1 p.1 := by
    rw [← same.2]
    exact seed.atlas.2.2.2.2.1 p.1 q.1 same.1
  have backEq : seed.phi q.1 p.1 q.2 = p.2 := by
    rw [← same.2]
    exact seed.atlas.2.2.2.2.2.1 p.1 q.1 p.2 same.1
  have tr := seed.atlas.2.2.2.2.2.2.1
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hp
    exact (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
  · intro hq
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).1
  · intro hp
    have hq : q.2 ∈ seed.O q.1 i := (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).2.symm.trans
      (congrArg (seed.phi q.1 i) same.2)

private theorem rawAffinePoint_snd {ι : Type} {seed : RawCentralContactSeed ι}
    (A : RawAffineCocycle seed) (i j : ι) (p : {z // z ∈ seed.O i j} × ℂ) :
    (A.transition i j p).2 = (seed.c i j p.1.val)⁻¹ * p.2 + A.shift i j p.1.val := by
  simp only [RawAffineCocycle.transition, p57AffineMap, Units.val_inv_eq_inv_val]
  rfl

theorem S_d_7_raw_central_affine_lift_v1 (rechart : T_4_2_ray_atlas_chart)
    (coverH1 : T_4_2_sky_arbitrary_cover_h1) (negativeH0 : T_p1p1_section_negative) :
    T_d_7_raw_central_affine_lift := by
  intro ι seed A
  classical
  let W (a b : Bool) (i : ι) := {z : ℂ × ℂ | AtlasInChart seed.O (seed.sky a b z) i}
  let x (a b : Bool) (i : ι) (z : ℂ × ℂ) := atlasCoord seed.phi (seed.sky a b z) i
  have hhol a b z i (hi : z ∈ W a b i) : IsAtlasHolAt seed.O seed.phi (seed.sky a b) z i := by
    obtain ⟨j,hj⟩ := seed.holomorphic a b z (Set.mem_univ z)
    exact (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z i j seed.atlas hj hi).1
  have hw a b i : IsOpen (W a b i) := isOpen_iff_mem_nhds.mpr fun z hz => (hhol a b z i hz).1
  have xhol a b i : DifferentiableOn ℂ (x a b i) (W a b i) := by
    exact fun z hz => (hhol a b z i hz).2.differentiableWithinAt
  have own a b z : z ∈ W a b (seed.sky a b z).1 :=
    (seed.compatible a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  have hov a b z i j (hi : z ∈ W a b i) (hj : z ∈ W a b j) :
      x a b i z ∈ seed.O i j ∧ seed.phi i j (x a b i z) = x a b j z := by
    have h : AtlasSame seed.O seed.phi (seed.sky a b z) (i,x a b i z) := ⟨hi,rfl⟩
    obtain ⟨vis, same⟩ := rawAffineSameChart seed h j
    exact ⟨vis.mp hj, (same hj).symm⟩
  have fst b (z : ℂ × ℂ) i (hn : z.1 ≠ 0) :
      (z ∈ W false b i ↔ (z.1⁻¹,z.2) ∈ W true b i) ∧
        (z ∈ W false b i → x false b i z = x true b i (z.1⁻¹,z.2)) :=
    rawAffineSameChart seed (seed.compatible false b z true b (z.1⁻¹,z.2)
      ⟨Or.inr ⟨by decide,hn,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩) i
  have snd a (z : ℂ × ℂ) i (hn : z.2 ≠ 0) :
      (z ∈ W a false i ↔ (z.1,z.2⁻¹) ∈ W a true i) ∧
        (z ∈ W a false i → x a false i z = x a true i (z.1,z.2⁻¹)) :=
    rawAffineSameChart seed (seed.compatible a false z a true (z.1,z.2⁻¹)
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hn,rfl⟩⟩) i
  obtain ⟨μ,hμ,hμunit⟩ := seed.polarized
  let c (a b : Bool) (i j : ι) (z : ℂ × ℂ) :=
    μ a b z j * A.shift i j (x a b i z)
  have hc a b i j : DifferentiableOn ℂ (c a b i j) (W a b i ∩ W a b j) := by
    exact ((hμ.1 a b j).mono Set.inter_subset_right).mul
      ((A.holomorphic i j).comp ((xhol a b i).mono Set.inter_subset_left)
        (fun z hz => (hov a b z i j hz.1 hz.2).1))
  have csum a b i j k (z : ℂ × ℂ) (hz : z ∈ W a b i ∩ W a b j ∩ W a b k) :
      c a b i j z + c a b j k z = c a b i k z := by
    obtain ⟨hij,eij⟩ := hov a b z i j hz.1.1 hz.1.2
    have hjk := (hov a b z j k hz.1.2 hz.2).1
    have hco := A.cocycle i j k (x a b i z) hij (by rwa [eij])
    rw [eij] at hco
    have hnon := seed.contactMultiplier_ne_zero j k (x a b j z) hjk
    have eqμ := hμ.2.1 a b z j k hz.1.2 hz.2
    change μ a b z k = seed.c j k (x a b j z) * μ a b z j at eqμ
    dsimp [c]
    rw [hco,eqμ]
    field_simp [hnon]
  have cFst b i j (t z : ℂ) (ht : t ≠ 0) (hi : (t,z) ∈ W false b i)
      (hj : (t,z) ∈ W false b j) :
      c false b i j (t,z) = t ^ (-1 : ℤ) * c true b i j (t⁻¹,z) := by
    have mt := hμ.2.2.1 b (t,z) j ht hj ((fst b (t,z) j ht).1.mp hj)
    dsimp [c]
    rw [mt,(fst b (t,z) i ht).2 hi,mul_assoc]
  have cSnd a i j (t z : ℂ) (hz : z ≠ 0) (hi : (t,z) ∈ W a false i)
      (hj : (t,z) ∈ W a false j) :
      c a false i j (t,z) = z ^ (-1 : ℤ) * c a true i j (t,z⁻¹) := by
    have mt := hμ.2.2.2 a (t,z) j hz hj ((snd a (t,z) j hz).1.mp hj)
    dsimp [c]
    rw [mt,(snd a (t,z) i hz).2 hi,mul_assoc]
  obtain ⟨d,hd,delta,dSnd,dFst⟩ := coverH1 ι (-1) (-1) W c (Or.inl rfl) hw
    (fun a b t z => ⟨(seed.sky a b (t,z)).1,own a b (t,z)⟩)
    (fun a i t z h => (snd a (t,z) i h).1)
    (fun b i t z h => (fst b (t,z) i h).1) hc csum cSnd cFst
  let τ (a b : Bool) (z : ℂ × ℂ) (i : ι) := if z ∈ W a b i then d a b i z / μ a b z i else 0
  have read a b z i (hi : z ∈ W a b i) : τ a b z i = d a b i z / μ a b z i := ite_eq_left hi
  have hτ : A.IsCentralLift τ := by
    constructor
    · intro a b z i hi
      exact ite_eq_right hi
    · intro a b i z hi
      have near : ∀ᶠ y in 𝓝 z, y ∈ W a b i := (hw a b i).mem_nhds hi
      have dinv := (hasDerivAt_inv (hμunit a b z i hi)).differentiableAt.comp z
        ((hμ.1 a b i).differentiableAt near)
      exact ((((hd a b i).differentiableAt near).mul dinv).congr_of_eventuallyEq
        (near.mono fun y hy => (read a b y i hy).trans (div_eq_mul_inv _ _))).differentiableWithinAt
    · intro b z i hn hi
      obtain ⟨t,w⟩ := z
      have hi' := (fst b (t,w) i hn).1.mp hi
      rw [read false b (t,w) i hi,read true b (t⁻¹,w) i hi',dFst b i t w hn hi,
        hμ.2.2.1 b (t,w) i hn hi hi',mul_div_mul_left _ _ (zpow_ne_zero _ hn)]
    · intro a z i hn hi
      obtain ⟨t,w⟩ := z
      have hi' := (snd a (t,w) i hn).1.mp hi
      rw [read a false (t,w) i hi,read a true (t,w⁻¹) i hi',dSnd a i t w hn hi,
        hμ.2.2.2 a (t,w) i hn hi hi',mul_div_mul_left _ _ (zpow_ne_zero _ hn)]
    · intro a b z i j hi hj
      obtain ⟨hovij,xij⟩ := hov a b z i j hi hj
      refine ⟨hovij,Prod.ext xij ?_⟩
      rw [rawAffinePoint_snd,read a b z i hi,read a b z j hj]
      change (seed.c i j (x a b i z))⁻¹ * (d a b i z / μ a b z i) +
        A.shift i j (x a b i z) = d a b j z / μ a b z j
      have hdelta := delta a b i j z ⟨hi,hj⟩
      change μ a b z j * A.shift i j (x a b i z) = d a b j z - d a b i z at hdelta
      have hδ : d a b j z = d a b i z + μ a b z j * A.shift i j (x a b i z) := by
        linear_combination -hdelta
      have hmu := hμ.2.1 a b z i j hi hj
      change μ a b z j = seed.c i j (x a b i z) * μ a b z i at hmu
      rw [hδ,hmu]
      field_simp [seed.contactMultiplier_ne_zero i j _ hovij, hμunit a b z i hi]
  refine ⟨τ,hτ,?_⟩
  intro τ' hτ'
  let f (a b : Bool) (z : ℂ × ℂ) (i : ι) := μ a b z i * (τ' a b z i - τ a b z i)
  have agrees a b z i j (hi : z ∈ W a b i) (hj : z ∈ W a b j) : f a b z i = f a b z j := by
    obtain ⟨e,ht⟩ := hτ.overlap a b z i j hi hj
    obtain ⟨e',ht'⟩ := hτ'.overlap a b z i j hi hj
    have tEq := congrArg Prod.snd ht
    have tEq' := congrArg Prod.snd ht'
    rw [rawAffinePoint_snd] at tEq tEq'
    change (seed.c i j (x a b i z))⁻¹ * τ a b z i + A.shift i j (x a b i z) = τ a b z j at tEq
    change (seed.c i j (x a b i z))⁻¹ * τ' a b z i + A.shift i j (x a b i z) = τ' a b z j at tEq'
    have hmu := hμ.2.1 a b z i j hi hj
    change μ a b z j = seed.c i j (x a b i z) * μ a b z i at hmu
    dsimp [f]
    rw [← tEq,← tEq',hmu]
    have hnon : seed.c i j (x a b i z) ≠ 0 := seed.contactMultiplier_ne_zero i j _ e
    calc
      _ = (seed.c i j (x a b i z) * (seed.c i j (x a b i z))⁻¹) *
          (μ a b z i * (τ' a b z i - τ a b z i)) := by rw [mul_inv_cancel₀ hnon,one_mul]
      _ = _ := by ring
  let F (a b : Bool) (z : ℂ × ℂ) := f a b z (seed.sky a b z).1
  have Fread a b z i (hi : z ∈ W a b i) : F a b z = f a b z i := agrees a b z _ i (own a b z) hi
  have Fhol a b : Differentiable ℂ (F a b) := by
    intro z
    let i := (seed.sky a b z).1
    have near : ∀ᶠ y in 𝓝 z, y ∈ W a b i := (hw a b i).mem_nhds (own a b z)
    have hlocal : DifferentiableOn ℂ (fun y => f a b y i) (W a b i) :=
      (hμ.1 a b i).mul ((hτ'.holomorphic a b i).sub (hτ.holomorphic a b i))
    exact (hlocal.differentiableAt near).congr_of_eventuallyEq (near.mono fun y hy => Fread a b y i hy)
  have FFst b (z : ℂ × ℂ) (hn : z.1 ≠ 0) : F false b z = z.1 ^ (-1 : ℤ) * F true b (z.1⁻¹,z.2) := by
    let i := (seed.sky false b z).1
    have hi := own false b z
    have hi' := (fst b z i hn).1.mp hi
    rw [Fread false b z i hi,Fread true b (z.1⁻¹,z.2) i hi']
    dsimp [f]
    rw [hτ'.first b z i hn hi,hτ.first b z i hn hi,hμ.2.2.1 b z i hn hi hi',mul_assoc]
  have FSnd a (z : ℂ × ℂ) (hn : z.2 ≠ 0) : F a false z = z.2 ^ (-1 : ℤ) * F a true (z.1,z.2⁻¹) := by
    let i := (seed.sky a false z).1
    have hi := own a false z
    have hi' := (snd a z i hn).1.mp hi
    rw [Fread a false z i hi,Fread a true (z.1,z.2⁻¹) i hi']
    dsimp [f]
    rw [hτ'.second a z i hn hi,hτ.second a z i hn hi,hμ.2.2.2 a z i hn hi hi',mul_assoc]
  have Fzero := negativeH0 (-1) (-1) F (Or.inl (by decide)) Fhol FFst FSnd
  funext a b z i
  by_cases hi : z ∈ W a b i
  · have h := (Fread a b z i hi).symm.trans (Fzero a b z)
    change μ a b z i * (τ' a b z i - τ a b z i) = 0 at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hμunit a b z i hi))
  · exact (hτ'.off a b z i hi).trans (hτ.off a b z i hi).symm

end ProjectiveTwistorEinsteinGerms.Cards
