module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_clock_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Filter Set
open scoped Topology

section
variable {V : K5Chart → Set P9Pt} {O : K5Chart → K5Chart → Set P9Pt}
  {φ : K5Chart → K5Chart → P9Pt → P9Pt} {c a : K5Chart → K5Chart → P9Pt → ℂ}

private lemma clockCompose (hc : IsHoloLineBundle V O φ c)
    (ha : IsCalibratedAffineTorsor V O φ c a)
    {i j k : K5Chart} {y w : P9Pt} (h : AtlasSame O φ (i,y) (j,w))
    (hw : w ∈ O j k) (t : ℂ) :
    (c i k y)⁻¹ * t + a i k y =
      (c j k w)⁻¹ * ((c i j y)⁻¹ * t + a i j y) + a j k w := by
  have e : φ i j y = w := h.2
  have hj : φ i j y ∈ O j k := e.symm ▸ hw
  rw [← hc.2.2 i j k y h.1 hj, ha.2.2 i j k y h.1 hj, e, mul_inv_rev]
  ring

private lemma clockDifferentiable (hA : IsHoloAtlas 5 V O φ)
    (hc : IsHoloLineBundle V O φ c) (ha : IsCalibratedAffineTorsor V O φ c a)
    {i j : K5Chart} {y : ℂ → P9Pt} {τ : ℂ → ℂ} {v : ℂ}
    (hy : DifferentiableAt ℂ y v) (ht : DifferentiableAt ℂ τ v)
    (h : y v ∈ O i j) :
    DifferentiableAt ℂ (fun w => (c i j (y w))⁻¹ * τ w + a i j (y w)) v := by
  have e := hc.2.2 i j i (y v) h (hA.2.2.2.2.1 i j h)
  rw [hc.2.1 i _ ((hA.2.1 i j).2 h)] at e
  have hn : c i j (y v) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at e
    exact zero_ne_one e
  have hO := (hA.2.1 i j).1.mem_nhds h
  have dc := ((hc.1 i j).differentiableAt hO).comp v hy
  have da := ((ha.1 i j).differentiableAt hO).comp v hy
  exact ((dc.inv hn).mul ht).add da

end

/-- Read first from the label of the chosen representative. The cocycle
identifies this with any local reading, so a differentiable chart near each
point suffices. For the inversion use one common restricted label before
transporting to the two target labels. -/
theorem S_9_12_mixed_clock_transport_v1_v1
    (hsymm : T_holo_atlas_same_symm) (htrans : T_holo_atlas_same_trans) :
    T_9_12_mixed_clock_transport_v1 := by
  intro C S aS O φ c hC hLift hA hContact ha hsub hres
  obtain ⟨W,hW,hHol⟩ := hC.2.2.1
  filter_upwards [hW,hC.2.2.2,hLift] with x hx hSky htau
  intro a₀ u R I z U A q hz
  let τ := fun (b : Bool) (v : ℂ) => C.tau x (!a₀) (!b) (-u,-v)
  let t := fun b v =>
    (c (q b v).1 (I b) (q b v).2)⁻¹ * τ b v (q b v).1 + aS (q b v).1 (I b) (q b v).2
  have hself (b : Bool) (v : ℂ) : AtlasSame C.O C.phi (q b v) (q b v) :=
    hSky.1 _ _ _ _ _ _ ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have read (b : Bool) (v : ℂ) (hv : v ∈ U) (l : K5Chart)
      (hl : AtlasInChart C.O (q b v) l) :
      let y := atlasCoord C.phi (q b v) l
      y ∈ O l (I b) ∧ φ l (I b) y = z b v ∧
      t b v = (c l (I b) y)⁻¹ * τ b v l + aS l (I b) y := by
    intro y
    let i := (q b v).1
    let r := (q b v).2
    have he := hres i l r hl
    have hq : AtlasSame O φ (q b v) (l,y) := ⟨hsub i l hl,he.1.symm⟩
    have hI := htrans hA (hsymm hA hq) (hz b v hv)
    have et : τ b v l = (C.c i l r)⁻¹ * τ b v i + C.a i l r := by
      have e := htau.2.2.2.1 (!a₀) (!b) (-u,-v) i l (hself b v).1 hl
      have er : atlasCoord C.phi (q b v) i = r := (hself b v).2
      change τ b v l = (C.c i l (atlasCoord C.phi (q b v) i))⁻¹ * τ b v i +
        C.a i l (atlasCoord C.phi (q b v) i) at e
      rwa [er] at e
    refine ⟨hI.1,hI.2,?_⟩
    rw [et,he.2.1,he.2.2]
    exact clockCompose hContact.1 ha (i := i) (j := l) (k := I b)
      (y := r) (w := y) hq hI.1 (τ b v i)
  refine ⟨t,?_,read,?_⟩
  · intro b
    have ho : IsOpen U := isOpen_lt continuous_norm continuous_const
    refine DifferentiableOn.analyticOnNhd ?_ ho
    intro v hv
    let f := fun w : ℂ => (x,(-u,-w))
    have df : DifferentiableAt ℂ f v :=
      (differentiableAt_const x).prodMk ((differentiableAt_const (-u)).prodMk differentiableAt_id.neg)
    obtain ⟨l,hl,dy⟩ := hHol (!a₀) (!b) (f v) ⟨hx,mem_univ _⟩
    have near : ∀ᶠ w in 𝓝 v, AtlasInChart C.O (q b w) l :=
      df.continuousAt.tendsto.eventually hl
    let y := fun w => atlasCoord C.phi (q b w) l
    have dY : DifferentiableAt ℂ y v := dy.comp v df
    have dT : DifferentiableAt ℂ (fun w => τ b w l) v :=
      DifferentiableAt.comp v (f := f) (g := fun r : MPt × (ℂ × ℂ) => C.tau r.1 (!a₀) (!b) r.2 l)
        (htau.1 (!a₀) (!b) (-u,-v) l near.self_of_nhds) df
    have dt := clockDifferentiable hA hContact.1 ha (i := l) (j := I b)
      dY dT (read b v hv l near.self_of_nhds).1
    apply DifferentiableAt.differentiableWithinAt
    apply dt.congr_of_eventuallyEq
    filter_upwards [near,ho.mem_nhds hv] with w hw hwU
    exact (read b w hwU l hw).2.2
  · intro v hv
    obtain ⟨hne,hv₀,hv₁⟩ := hv
    have hq : AtlasSame C.O C.phi (q false v) (q true v⁻¹) := by
      apply hSky.1 (!a₀) true (-u,-v) (!a₀) false (-u,-(v⁻¹))
      exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,neg_ne_zero.mpr hne,inv_neg.symm⟩⟩
    let l := (q true v⁻¹).1
    have h₀ := read false v hv₀ l hq.1
    have h₁ := read true v⁻¹ hv₁ l (hself true v⁻¹).1
    let y := (q true v⁻¹).2
    have ey₀ : atlasCoord C.phi (q false v) l = y := hq.2
    have ey₁ : atlasCoord C.phi (q true v⁻¹) l = y := (hself true v⁻¹).2
    dsimp only at h₀ h₁
    rw [ey₀] at h₀
    rw [ey₁] at h₁
    have e : τ true v⁻¹ l = τ false v l := by
      have ei : (-v⁻¹)⁻¹ = -v := by rw [inv_neg,inv_inv]
      have hli : AtlasInChart C.O (C.Q x (!a₀) true (-u,(-v⁻¹)⁻¹)) l := by
        rw [ei]
        exact hq.1
      have e' := htau.2.2.1 (!a₀) (-u,-v⁻¹) l (neg_ne_zero.mpr (inv_ne_zero hne))
        (hself true v⁻¹).1 hli
      change τ true v⁻¹ l = C.tau x (!a₀) true (-u,(-v⁻¹)⁻¹) l at e'
      rwa [ei] at e'
    have hL : AtlasSame O φ (l,y) (I false,z false v) := ⟨h₀.1,h₀.2.1⟩
    have hR : AtlasSame O φ (l,y) (I true,z true v⁻¹) := ⟨h₁.1,h₁.2.1⟩
    have hLR := htrans hA (hsymm hA hL) hR
    refine ⟨hLR,?_⟩
    rw [h₁.2.2,h₀.2.2,e]
    exact clockCompose hContact.1 ha (k := I true) hL hLR.1 (τ false v l)

end ProjectiveTwistorEinsteinGerms.Cards
end
