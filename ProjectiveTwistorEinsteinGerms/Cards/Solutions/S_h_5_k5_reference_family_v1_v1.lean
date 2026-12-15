module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_kappa_reference_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_fixed_reference_switches_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_inverse_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem h4c2_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h : f1ZEqOn U P Q) (g : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h d q hq).trans (g d q hq)

private theorem h4c2_f1IsLocalOpMap_comp {D1 D2 D3 : Set F1PhasePt}
    {psi1 psi2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap D1 D2 psi1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap D2 D3 psi2 (fun f q => f (Φ2 q)))
    (hm2 : Set.MapsTo Φ2 D3 D2) :
    f1IsLocalOpMap D1 D3 (fun P => psi2 (psi1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    h4c2_f1ZEqOn_trans (h2.1 _ _ h1.2.1) h2.2.1,
    fun P Q => h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
    fun c P => h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
    fun m P hP => ?_,
    fun m n P Q hP hQ => ?_,
    fun m P hP => ?_⟩
  · have h1P := h1.2.2.2.2.1 m P hP
    have h2P := h2.2.2.2.2.1 m (psi1 P) h1P.1
    exact ⟨h2P.1, fun q hq => by
      rw [h2P.2 q hq]; dsimp only; exact h1P.2 (Φ2 q) (hm2 hq)⟩
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    have h1Q := (h1.2.2.2.2.1 n Q hQ).1
    exact h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
      (h2.2.2.2.2.2.1 m n (psi1 P) (psi1 Q) h1P h1Q)
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    exact h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
      (h2.2.2.2.2.2.2 m (psi1 P) h1P)

private theorem familyComp {U V W : Set F1PhasePt}
    {φ ψ : F1ZSym → F1ZSym} {f g : F1PhasePt → F1PhasePt}
    (hφ : f4IsAnalyticLocalOpMap U V φ (fun a q => a (f q)))
    (hψ : f4IsAnalyticLocalOpMap V W ψ (fun a q => a (g q)))
    (hg : Set.MapsTo g W V) :
    f4IsAnalyticLocalOpMap U W (fun P => ψ (φ P)) (fun a q => a (f (g q))) := by
  refine ⟨h4c2_f1IsLocalOpMap_comp hφ.1 hψ.1 hg,?_⟩
  intro E _ _ Ω m P hP
  exact hψ.2 E Ω m _ (hφ.2 E Ω m P hP)

private theorem identityMap {U V : Set F1PhasePt} (hV : IsOpen V)
    (hc : f1IsConic V) (hs : V ⊆ U) :
    f4IsAnalyticLocalOpMap U V id (fun f => f) := by
  refine ⟨⟨fun P Q h d q hq => h d q (hs hq),fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,?_,fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩,?_⟩
  · intro m P hp
    refine ⟨⟨fun d hd q hq => hp.1 d hd q (hs hq),hV,hc,?_,?_⟩,fun _ _ => rfl⟩
    · intro r
      exact ⟨(hp.2.2.2.1 r).1.mono hs,fun q hq c hc' => (hp.2.2.2.1 r).2 q (hs hq) c hc'⟩
    · exact fun K hK hKV => hp.2.2.2.2 K hK (hKV.trans hs)
  · intro E _ _ Ω m P hp
    refine ⟨⟨hp.1.1,hV,hc,fun μ hμ d hd q hq => hp.1.2.2.2.1 μ hμ d hd q (hs hq),?_⟩,?_⟩
    · intro r
      refine ⟨(hp.1.2.2.2.2 r).1.mono (fun x hx => ⟨hx.1,hs hx.2⟩),?_⟩
      exact fun μ hμ q hq c hc' => (hp.1.2.2.2.2 r).2 μ hμ q (hs hq) c hc'
    · exact fun S K hS hSΩ hK hKV => hp.2 S K hS hSΩ hK (hKV.trans hs)

private theorem kappaCont : Continuous h5KappaRefPhase := by
  unfold h5KappaRefPhase
  fun_prop

private theorem kappaHom (q : F1PhasePt) (c : ℂ) :
    h5KappaRefPhase (q.1,c • q.2) = ((h5KappaRefPhase q).1,c • (h5KappaRefPhase q).2) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [h5KappaRefPhase]

private theorem kappaZeta (q : F1PhasePt) : (h5KappaRefPhase q).1 2 = q.1 2 := rfl

private theorem referenceLocal (ka : T_h_5_kappa_reference_analytic_v1)
    (pi : T_h_5_pi_reference_analytic_v1) (sw : T_h_5_fixed_reference_switches_v1)
    (i j : K5Chart) (U V : Set F1PhasePt) (hU : IsOpen U) (hV : IsOpen V)
    (hcU : f1IsConic U) (hcV : f1IsConic V) (hs : U ⊆ f1ConicSector)
    (hm : Set.MapsTo (h5TrialRefPhase i j) V U)
    (hn : ∀ q ∈ V, i.1 ≠ j.1 → q.1 2 ≠ 0) :
    f4IsAnalyticLocalOpMap U V (h5K5RefOp i j) (fun f q => f (h5TrialRefPhase i j q)) := by
  by_cases eπ : i.1=j.1 <;> by_cases eκ : i.2=j.2
  · have e : h5TrialRefPhase i j = id :=
      funext fun q => by simp [h5TrialRefPhase,eπ,eκ]
    have eop : h5K5RefOp i j = id := funext fun P => by simp [h5K5RefOp,eπ,eκ]
    rw [e] at hm ⊢
    rw [eop]
    exact identityMap hV hcV hm
  · have e : h5TrialRefPhase i j = h5KappaRefPhase :=
      funext fun q => by simp [h5TrialRefPhase,eπ,eκ]
    have eop : h5K5RefOp i j = h5KappaRefOp := funext fun P => by simp [h5K5RefOp,eπ,eκ]
    rw [e] at hm ⊢
    rw [eop]
    exact ka U V hU hV hcV hm
  · have e : h5TrialRefPhase i j = h5PiRefPhase :=
      funext fun q => by simp [h5TrialRefPhase,eπ,eκ]
    have eop : h5K5RefOp i j = h5PiRefRaw := funext fun P => by simp [h5K5RefOp,eπ,eκ]
    rw [e] at hm ⊢
    rw [eop]
    exact pi U V hU hV hcU hcV (fun q hq => ⟨hn q hq eπ,hm hq,hs (hm hq)⟩)
  · let W := h5KappaRefPhase ⁻¹' V
    have hW : IsOpen W := hV.preimage kappaCont
    have hcW : f1IsConic W := by
      intro q hq c hc
      change h5KappaRefPhase (q.1,c • q.2) ∈ V
      rw [kappaHom]
      exact hcV _ hq c hc
    have hk : Set.MapsTo h5KappaRefPhase V W := by
      intro q hq
      change h5KappaRefPhase (h5KappaRefPhase q) ∈ V
      rw [sw.1 q]
      exact hq
    have hπ q (hq : q ∈ W) : h5PiRefPhase q ∈ U := by
      have h := hm hq
      change h5TrialRefPhase i j (h5KappaRefPhase q) ∈ U at h
      simpa [h5TrialRefPhase,eπ,eκ,sw.1 q] using h
    have hp := pi U W hU hW hcU hcW (fun q hq => ⟨
      kappaZeta q ▸ hn (h5KappaRefPhase q) hq eπ,hπ q hq,hs (hπ q hq)⟩)
    have eop : h5K5RefOp i j = fun P => h5KappaRefOp (h5PiRefRaw P) :=
      funext fun P => by simp [h5K5RefOp,eπ,eκ]
    rw [eop]
    simpa [h5TrialRefPhase,eπ,eκ] using familyComp hp (ka W V hW hV hcV hk) hk

private def flip (a b : Bool) : ℕ := if a=b then 0 else 1

private theorem flipCount (a b c : Bool) :
    flip a b + flip b c = flip a c ∨ (flip a b + flip b c = 2 ∧ flip a c = 0) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem refIter (i j : K5Chart) (P : F1ZSym) :
    h5K5RefOp i j P = h5KappaRefOp^[flip i.2 j.2] (h5PiRefRaw^[flip i.1 j.1] P) := by
  by_cases hp : i.1=j.1 <;> by_cases hk : i.2=j.2 <;>
    simp [h5K5RefOp,flip,hp,hk]

private theorem phaseIter (i j : K5Chart) (q : F1PhasePt) :
    h5TrialRefPhase i j q = h5PiRefPhase^[flip i.1 j.1] (h5KappaRefPhase^[flip i.2 j.2] q) := by
  by_cases hp : i.1=j.1 <;> by_cases hk : i.2=j.2 <;>
    simp [h5TrialRefPhase,flip,hp,hk]

private theorem kappaExp (sw : T_h_5_fixed_reference_switches_v1)
    (i j k : K5Chart) (P : F1ZSym) :
    h5KappaRefOp^[flip i.2 j.2 + flip j.2 k.2] P = h5KappaRefOp^[flip i.2 k.2] P := by
  rcases flipCount i.2 j.2 k.2 with h | ⟨h,e⟩
  · rw [h]
  · rw [h,e]
    exact sw.2.2.2.2.1 P

private theorem kappaEval (a b : Bool) (P : F1ZSym) (d : ℤ) (q : F1PhasePt) :
    (h5KappaRefOp^[flip a b] P) d q.1 q.2 =
      f1ZPiece P d (h5KappaRefPhase^[flip a b] q) := by
  by_cases h : a=b <;> simp [flip,h,h5KappaRefOp,f1ZPiece]

private theorem kappaZetaIter (n : ℕ) (q : F1PhasePt) :
    (h5KappaRefPhase^[n] q).1 2 = q.1 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',kappaZeta,ih]

private theorem composeRef (sw : T_h_5_fixed_reference_switches_v1)
    (inv : T_h_5_pi_reference_inverse_v1)
    (i j k : K5Chart) (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym)
    (hp : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn {q | h5TrialRefPhase i k q ∈ U ∧ (i.1 ≠ j.1 ∨ j.1 ≠ k.1 → q.1 2 ≠ 0)}
      (h5K5RefOp i j (h5K5RefOp j k P)) (h5K5RefOp i k P) := by
  intro d q hq
  have hform : h5K5RefOp i j (h5K5RefOp j k P) =
      h5KappaRefOp^[flip i.2 k.2] (h5PiRefRaw^[flip i.1 j.1 + flip j.1 k.1] P) := by
    rw [refIter,refIter]
    rw [(sw.2.2.2.2.2.symm.iterate_iterate (flip i.1 j.1) (flip j.2 k.2)) (_ : F1ZSym)]
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,kappaExp sw]
  rw [hform,refIter]
  rcases flipCount i.1 j.1 k.1 with h | ⟨h,e⟩
  · rw [h]
  · rw [h,e,kappaEval,kappaEval]
    let x := h5KappaRefPhase^[flip i.2 k.2] q
    have hz : q.1 2 ≠ 0 := by
      apply hq.2
      by_contra hb
      have hab : i.1=j.1 := by
        by_contra h'
        exact hb (Or.inl h')
      have hbc : j.1=k.1 := by
        by_contra h'
        exact hb (Or.inr h')
      simp [flip,hab,hbc] at h
    have hx : x ∈ U := by
      have he := hq.1
      rw [phaseIter,e] at he
      exact he
    have hxz : x.1 2 ≠ 0 := by
      change (h5KappaRefPhase^[flip i.2 k.2] q).1 2 ≠ 0
      rwa [kappaZetaIter]
    have he := inv U m P hp d x ⟨hxz,hx⟩
    exact he

theorem S_h_5_k5_reference_family_v1_v1 (ka : T_h_5_kappa_reference_analytic_v1)
    (pi : T_h_5_pi_reference_analytic_v1) (sw : T_h_5_fixed_reference_switches_v1)
    (inv : T_h_5_pi_reference_inverse_v1) : T_h_5_k5_reference_family_v1 := by
  refine ⟨?_,referenceLocal ka pi sw,composeRef sw inv⟩
  intro i
  funext P
  simp [h5K5RefOp]

end ProjectiveTwistorEinsteinGerms.Cards
end
