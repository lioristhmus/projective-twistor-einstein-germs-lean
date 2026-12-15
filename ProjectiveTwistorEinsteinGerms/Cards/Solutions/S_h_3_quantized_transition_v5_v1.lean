module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_quantized_transition_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

private lemma h3PullWindow {D V : Set F1PhasePt} {p : F1PhasePt → F1PhasePt}
    (oD : IsOpen D) (cD : f1IsConic D)
    (reg : ContinuousOn p D ∧ ∀ x ∈ D, ∀ c : ℂ, c ≠ 0 →
      p (x.1, c • x.2) = ((p x).1, c • (p x).2))
    (oV : IsOpen V) (cV : f1IsConic V) :
    IsOpen (D ∩ p ⁻¹' V) ∧ f1IsConic (D ∩ p ⁻¹' V) := by
  refine ⟨reg.1.isOpen_inter_preimage oD oV, ?_⟩
  rintro x ⟨hx, hy⟩ c hc
  refine ⟨cD x hx c hc, ?_⟩
  change p (x.1, c • x.2) ∈ V
  rw [reg.2 x hx c hc]
  exact cV _ hy c hc

private lemma h3EdgeTrans {D : Set F1PhasePt} {P Q R : F1ZSym}
    (a : f1ZEqOn D P Q) (b : f1ZEqOn D Q R) : f1ZEqOn D P R :=
  fun d q hq => (a d q hq).trans (b d q hq)

/-- Multiplication and adjoint are compared after transporting the
analyticity bounds to the intermediate window. -/
private lemma h3EdgeCompose {X Y Z : Set F1PhasePt}
    {K L : F1ZSym → F1ZSym} {p q r : F1PhasePt → F1PhasePt}
    (k : f1IsLocalOpMap X Y K (fun u y => u (p y)))
    (l : f1IsLocalOpMap Y Z L (fun u z => u (q z)))
    (maps : MapsTo q Z Y) (path : ∀ z ∈ Z, r z = p (q z)) :
    f1IsLocalOpMap X Z (fun P => L (K P)) (fun u z => u (r z)) := by
  obtain ⟨ke,ko,ka,ks,kn,kp,kd⟩ := k
  obtain ⟨le,lo,la,ls,ln,lp,ld⟩ := l
  refine ⟨fun P Q e => le _ _ (ke _ _ e), h3EdgeTrans (le _ _ ko) lo,
    fun P Q => h3EdgeTrans (le _ _ (ka P Q)) (la _ _),
    fun c P => h3EdgeTrans (le _ _ (ks c P)) (ls _ _), ?_, ?_, ?_⟩
  · intro m P hP
    obtain ⟨hK,a⟩ := kn m P hP
    obtain ⟨hL,b⟩ := ln m (K P) hK
    refine ⟨hL, fun z hz => ?_⟩
    change f1Principal m (L (K P)) z = f1Principal m P (r z)
    rw [path z hz]
    exact (b z hz).trans (a (q z) (maps hz))
  · intro m n P Q hP hQ
    exact h3EdgeTrans (le _ _ (kp m n P Q hP hQ))
      (lp m n _ _ (kn m P hP).1 (kn n Q hQ).1)
  · intro m P hP
    exact h3EdgeTrans (le _ _ (kd m P hP)) (ld m _ (kn m P hP).1)

/-- Restrict successively by inverse images along the phase maps.
The phase of the composed operator need only agree on the test window. -/
private lemma h3EdgeLocal {S U A B : Set F1PhasePt}
    {K L M : F1ZSym → F1ZSym} {f g h Φ : F1PhasePt → F1PhasePt}
    (oA : IsOpen A) (cA : f1IsConic A) (oB : IsOpen B) (cB : f1IsConic B)
    (rg : ContinuousOn g A ∧ ∀ x ∈ A, ∀ c : ℂ, c ≠ 0 →
      g (x.1, c • x.2) = ((g x).1, c • (g x).2))
    (rh : ContinuousOn h B ∧ ∀ x ∈ B, ∀ c : ℂ, c ≠ 0 →
      h (x.1, c • x.2) = ((h x).1, c • (h x).2))
    (path : ∀ q ∈ U, Φ q ∈ S → f q ∈ A ∧ g (f q) ∈ B ∧ Φ q = h (g (f q)))
    (k : f1IsSheafLocalOpMap A U K f) (l : f1IsSheafLocalOpMap B A L g)
    (m : f1IsSheafLocalOpMap S B M h) :
    f1IsSheafLocalOpMap S U (fun P => K (L (M P))) Φ := by
  intro V W oV cV vS oW cW wU fw
  let Y := B ∩ h ⁻¹' V
  let X := A ∩ g ⁻¹' Y
  obtain ⟨oY,cY⟩ := h3PullWindow oB cB rh oV cV
  obtain ⟨oX,cX⟩ := h3PullWindow oA cA rg oY cY
  have fx : MapsTo f W X := by
    intro q hq
    obtain ⟨a,b,e⟩ := path q (wU hq) (vS (fw hq))
    exact ⟨a,b,show h (g (f q)) ∈ V from e ▸ fw hq⟩
  have gy : MapsTo g X Y := fun _ hx => hx.2
  have hk := k X W oX cX inter_subset_left oW cW wU fx
  have hl := l Y X oY cY inter_subset_left oX cX inter_subset_left gy
  have hm := m V Y oV cV vS oY cY inter_subset_left (fun _ hy => hy.2)
  have hlm := h3EdgeCompose (r := fun x => h (g x)) hm hl gy (fun _ _ => rfl)
  exact h3EdgeCompose hlm hk fx (fun q hq => (path q (wU hq) (vS (fw hq))).2.2)

/-- Cancel an interior round trip before the surrounding one. The
reverse map respects equality of all components on its source. -/
private lemma h3EdgeCancel {X Y : Set F1PhasePt}
    {K R L : F1ZSym → F1ZSym} {p q : F1PhasePt → F1PhasePt}
    (k : f1IsLocalOpMap X Y K (fun u y => u (p y)))
    (r : f1IsLocalOpMap Y X R (fun u x => u (q x)))
    (outer : ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn X (R (K P)) P)
    (inner : ∀ m P, f1ZIsAnalytic m Y P → f1ZEqOn Y (L P) P) :
    ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn X (R (L (K P))) P := by
  intro m P hP
  have hK := (k.2.2.2.2.1 m P hP).1
  exact h3EdgeTrans (r.1 _ _ (inner m _ hK)) (outer m P hP)

/-- For paired windows first impose the return constraints in the two
original charts. Then intersect each with the pullback of the other.
Inversion of the old phase on the overlap makes the new windows match.
The three local inverse laws now apply from the innermost pair out. -/
theorem S_h_3_quantized_transition_v5_v1 : T_h_3_quantized_transition_v5 := by
  unfold T_h_3_quantized_transition_v5
  intro edge regular S U A B liftI lowerI old back lowerK liftK f r g s h t Φ ΦInv
    oA cA oB cB rr rg rs rh forward reverse sg gs ei eo ek
  obtain ⟨li,di,ci⟩ := ei
  obtain ⟨lo,bo,co⟩ := eo
  obtain ⟨dk,lk,ck⟩ := ek
  refine ⟨h3EdgeLocal oA cA oB cB rg rh ?_ li lo dk,
    h3EdgeLocal oB cB oA cA rs rr ?_ lk bo di, ?_⟩
  · intro q hq hΦ
    obtain ⟨a,b,e,_⟩ := forward q hq hΦ
    exact ⟨a,b,e⟩
  · intro q hq hΦ
    obtain ⟨b,a,e,_⟩ := reverse q hq hΦ
    exact ⟨b,a,e⟩
  intro V W oV cV vS oW cW wU fw bw
  let A₀ := A ∩ r ⁻¹' W
  let B₀ := B ∩ h ⁻¹' V
  let X := A₀ ∩ g ⁻¹' B₀
  let Y := B₀ ∩ s ⁻¹' A₀
  obtain ⟨oa,ca⟩ := h3PullWindow oA cA rr oW cW
  obtain ⟨ob,cb⟩ := h3PullWindow oB cB rh oV cV
  obtain ⟨ox,cx⟩ := h3PullWindow (p := g) oa ca
    ⟨rg.1.mono inter_subset_left, fun x hx => rg.2 x hx.1⟩ ob cb
  obtain ⟨oy,cy⟩ := h3PullWindow (p := s) ob cb
    ⟨rs.1.mono inter_subset_left, fun y hy => rs.2 y hy.1⟩ oa ca
  have xA : X ⊆ A := fun _ hx => hx.1.1
  have yB : Y ⊆ B := fun _ hy => hy.1.1
  have fx : MapsTo f W X := by
    intro q hq
    obtain ⟨a,b,e,d⟩ := forward q (wU hq) (vS (fw hq))
    exact ⟨⟨a,show r (f q) ∈ W from d.symm ▸ hq⟩,b,
      show h (g (f q)) ∈ V from e ▸ fw hq⟩
  have rw' : MapsTo r X W := fun _ hx => hx.1.2
  have gy : MapsTo g X Y := by
    intro a ha
    refine ⟨ha.2, ?_⟩
    change s (g a) ∈ A₀
    rw [sg a ha.1.1 ha.2.1]
    exact ha.1
  have sx : MapsTo s Y X := by
    intro b hb
    refine ⟨hb.2, ?_⟩
    change g (s b) ∈ B₀
    rw [gs b hb.1.1 hb.2.1]
    exact hb.1
  have hv : MapsTo h Y V := fun _ hy => hy.1.2
  have ty : MapsTo t V Y := by
    intro q hq
    obtain ⟨b,a,e,d⟩ := reverse q (vS hq) (wU (bw hq))
    exact ⟨⟨b,show h (t q) ∈ V from d.symm ▸ hq⟩,a,
      show r (s (t q)) ∈ W from e ▸ bw hq⟩
  have il := li X W ox cx xA oW cW wU fx
  have idn := di W X oW cW wU ox cx xA rw'
  have orig := lo Y X oy cy yB ox cx xA gy
  have ret := bo X Y ox cx xA oy cy yB sx
  have kd := dk V Y oV cV vS oy cy yB hv
  have kl := lk Y V oy cy yB oV cV vS ty
  obtain ⟨i₁,i₂⟩ := ci X W ox cx xA oW cW wU fx rw'
  obtain ⟨o₁,o₂⟩ := co Y X oy cy yB ox cx xA gy sx
  obtain ⟨k₁,k₂⟩ := ck V Y oV cV vS oy cy yB hv ty
  have cancelX := h3EdgeCancel (L := fun P => lowerI (liftI P)) orig ret o₁ i₁
  have cancelY := h3EdgeCancel (L := fun P => lowerK (liftK P)) ret orig o₂ k₂
  exact ⟨h3EdgeCancel (L := fun P => back (lowerI (liftI (old P)))) kd kl k₁ cancelX,
    h3EdgeCancel (L := fun P => old (lowerK (liftK (back P)))) idn il i₂ cancelY⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
