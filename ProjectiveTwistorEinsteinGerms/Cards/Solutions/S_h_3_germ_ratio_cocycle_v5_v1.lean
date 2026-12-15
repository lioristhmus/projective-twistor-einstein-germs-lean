module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_germ_ratio_cocycle_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_ratio_triple_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology
private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem initial_cone_hom (V : Set H3ModQ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone V :=
  ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩

private theorem h4c2_opModIsAnalytic_mono {d : ℤ} {B : Set H3ModQ} {W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    (hsub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} ⊆ W2)
    (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} v := by
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0}
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩



private theorem mono {V W : Set H3ModQ} (h : V ⊆ W) : h1SymbolCone V ⊆ h1SymbolCone W :=
  fun _ hp => ⟨h hp.1,hp.2⟩

private theorem restrict_pair {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {T S T' S' : Set H3ModQ} (ov : OpModOvPair O x i j (h1SymbolCone S) (h1SymbolCone T))
    (t : IsOpen T') (ts : T' ⊆ T) (s : IsOpen S') (ss : S ⊆ S')
    (sub : h1SymbolCone S' ⊆ opModDomOv O x j i) :
    OpModOvPair O x i j (h1SymbolCone S') (h1SymbolCone T') :=
  ⟨h4c2_isOpen_opCone s,initial_cone_hom S',sub,h4c2_isOpen_opCone t,
    initial_cone_hom T',(mono ts).trans ov.2.2.2.2.2.1,fun _ h =>
    mono ss (ov.2.2.2.2.2.2 _ (mono ts h))⟩

theorem S_h_3_germ_ratio_cocycle_v5_v1
    (triple : T_h_3_ratio_triple_v5) (hB : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_3_germ_ratio_cocycle_v5 := by
  intro D ι _ _ O p i j k a b c A B C q Q R U J K M Y x u v hOp hStd hph
    hA hB' hC huv g₁ g₂ g₃ hmul
  let cij := h3FibreRatioV5 Y x i j A B J q
  let cjk := h3FibreRatioV5 Y x j k B C K u
  let cik := h3FibreRatioV5 Y x i k A C M q
  obtain ⟨_,_,_,_,w₁⟩ := g₁
  obtain ⟨_,_,_,_,w₂⟩ := g₂
  obtain ⟨_,_,hv,hz,w₃⟩ := g₃
  -- Obtain the reverse-overlap domains first. They remain fixed while
  -- the three targets for the action are made smaller from k back to i.
  obtain ⟨_,S₁,_,_,_,s₁,u₁,_,o₁,_⟩ :=
    w₁ univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
  obtain ⟨_,S₂,_,_,_,s₂,v₂,c₂,o₂,_⟩ :=
    w₂ univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
  obtain ⟨_,S₃,_,_,_,s₃,v₃,_,o₃,_⟩ :=
    w₃ univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
  let Vk := S₂ ∩ S₃
  have vk : v ∈ Vk := ⟨huv ▸ v₂,v₃⟩
  have openK := s₂.inter s₃
  obtain ⟨Vj,Z₂,oj,uj,t₂,r₂,_,z₂,ov₂,_,ana,h₂,_⟩ :=
    w₂ S₁ Vk s₁ u₁ openK (huv.symm ▸ vk)
  obtain ⟨X₁,Z₁,ox₁,q₁,t₁,r₁,_,z₁,ov₁,_,_,h₁,_⟩ :=
    w₁ univ Vj isOpen_univ (mem_univ _) oj uj
  obtain ⟨X₃,Z₃,ox₃,q₃,_,r₃,_,z₃,ov₃,_,_,h₃,_⟩ :=
    w₃ univ Vk isOpen_univ (mem_univ _) openK vk
  let Vi := X₁ ∩ X₃
  have oi := ox₁.inter ox₃
  have vi : q ∈ Vi := ⟨q₁,q₃⟩
  have hj := t₂.trans inter_subset_left
  have e₁ := z₁.trans inter_subset_left
  have e₂ := z₂.trans inter_subset_left
  have e₃ := z₃.trans inter_subset_left
  have i₁ : Vi ⊆ X₁ := inter_subset_left
  have i₃ : Vi ⊆ X₃ := inter_subset_right
  have a₁ := restrict_pair ov₁ oi i₁ oj e₁ ((mono hj).trans o₁.2.2.1)
  have a₂ := restrict_pair ov₂ oj (Subset.refl _) openK e₂ ((mono inter_subset_left).trans o₂.2.2.1)
  have a₃ := restrict_pair ov₃ oi i₃ openK e₃ ((mono inter_subset_right).trans o₃.2.2.1)
  have sub : h1SymbolCone Vi ⊆ opModDom3 Y x i j k := by
    intro w hw
    have dij := a₁.2.2.2.2.2.1 hw
    have dik := a₃.2.2.2.2.2.1 hw
    have djk := a₂.2.2.2.2.2.1 (a₁.2.2.2.2.2.2 w hw)
    exact ⟨⟨dij,dik⟩,dik.2.1,dik.2.2.1,djk.2.1,djk.2.2.1,dik.2.2.2.2.1,
      hph _ _ hw.2 dij.2.2.2.1 dij.2.2.2.2.1 dik.2.2.2.2.1,djk⟩
  have ha := hA.2.2.2.2.2
  have hb := hB'.2.2.2.2.2
  have hc := hC.2.2.2.2.2
  refine triple Vi Vj Vk Q R U cij cjk cik q hOp hStd ha hb hc oi
    (i₁.trans (t₁.trans inter_subset_right)) oj (t₂.trans inter_subset_right) openK
    (inter_subset_left.trans (c₂.trans inter_subset_right)) a₁ a₂ a₃ sub ?_ ?_ ?_
    ?_ vi (hmul.trans hv.symm) (hv.symm ▸ hz)
  · intro d v h k y hy
    exact h₁ d v (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone r₁) (mono e₁) h) k _ (mono i₁ hy)
  · intro d v h
    exact h₂ d v (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone r₂) (mono e₂) h)
  · intro d v h k y hy
    exact h₃ d v (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone r₃) (mono e₃) h) k _ (mono i₃ hy)
  · exact ana 0 _ (hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h4c2_isOpen_opCone r₂) (initial_cone_hom Z₂))

end ProjectiveTwistorEinsteinGerms.Cards
end
