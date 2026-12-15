module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_same_finite_registration_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_finite_bianchi_step_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_bounded_input_registration_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

theorem S_7_3_same_finite_registration_v6_v1
    (hjet : T_7_3_finite_bianchi_step_v6)
    (hreg : T_7_3_bounded_input_registration_v5)
    (hfil : T_e_5_filtration_families) :
    T_7_3_same_finite_registration_v6 := by
  unfold T_7_3_same_finite_registration_v6
  intro Jet fieldJet ann Realizes P k a ha hb
  obtain ⟨e,he,hb',hc,hd,hall⟩ := hreg P k a ha hb
  refine ⟨e,he,hb',hc,hd,?_⟩
  intro Wc hWc Tc hlo hhi W K Λ g E ψ
  obtain ⟨hg,hψan,hψ,Z,hZ,hother⟩ := hall Wc hWc Tc hlo hhi
  refine ⟨hg,hψan,hψ,Z,hZ,?_,hother⟩
  obtain ⟨V,R,s,t,r,M,Ψ,H,Γ,_,_,hVW,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    I,ε,U_in,O_in,hKI,hIV,_,_,hFam,_,_,_,hrep⟩ := hZ
  refine ⟨I,hFam.1,hKI,hIV.trans hVW,?_⟩
  intro q hq
  have hw : q ∈ W := hVW (hIV hq)
  let A := Z q
  let G := g q 0
  let B := E q 0
  obtain ⟨_,hsol,hfree⟩ := hψ q hw
  obtain ⟨_,_,hφ,hℓ,hLambda,hβ,hquot,_⟩ := hrep q hq
  have hβ' : A.β false true = e1PenroseInverse G B A.φ (Γ q) (ψ q) := by
    unfold A
    rw [hβ,hφ]
    funext z
    rfl
  obtain ⟨step,hs,hm⟩ := hjet (Λ q) G Wc.radius B hquot.1 hquot.2.1
  refine ⟨R,r/2,ε,H q,Γ q,hquot.2.2.2.2.1,hℓ,?_,hβ',step,hs,?_⟩
  · rw [hφ]; exact hLambda
  intro N Solves
  have hres (φ : Point → (Fin 4 → SpinIndex) → ℂ)
      (h : IsNegMasslessOn G B Wc.radius φ)
      (hrec : ∀ i ≤ N, negMasslessFreeRecord φ i = q.2 • generationMinus (a.input q.1) i) :
      Solves (fun i _ => fieldJet φ i) := by
    intro i hi
    dsimp only
    rw [← hrec i hi]
    exact (hm Wc.radius φ h i).symm
  have hval := hres (ψ q) hsol (fun i _ => congrFun hfree i)
  have huniq : ∀ j, Solves j → j = (fun i (_ : i ≤ N) => fieldJet (ψ q) i) := by
    intro j hj
    funext i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      exact (hj i hi).trans ((congrArg (fun z => step i z
        (q.2 • generationMinus (a.input q.1) i))
        (funext fun l => funext fun hl => ih l hl ((le_of_lt hl).trans hi))).trans (hval i hi).symm)
  refine ⟨⟨_,hval,huniq⟩,hval,?_⟩
  have hf := hfil.1 (Λ q) G Wc.radius B R (r/2) ε A.U A.O A.φ (H q) (Γ q)
    hquot.1 hquot.2.1 hquot.2.2.2.1 hquot.2.2.2.2.1
  have hK (φ χ : Point → (Fin 4 → SpinIndex) → ℂ)
      (h₁ : IsNegMasslessOn G B Wc.radius φ) (h₂ : IsNegMasslessOn G B Wc.radius χ)
      (hj : ∀ i ≤ N, fieldJet φ i = fieldJet χ i) :
      e1LineNormalVanishesOn (N+1) ann (fun z =>
        e1PenroseInverse G B A.φ (Γ q) φ z - e1PenroseInverse G B A.φ (Γ q) χ z) := by
    refine hf.2.2.1 N Wc.radius φ χ hquot.2.2.2.1 le_rfl h₁ h₂ ?_
    intro C
    apply (hf.2.2.2.2.1 (N+1) Wc.radius (fun x => φ x C - χ x C)
      h₁.1 (fun x hx => (h₁.2.1 C x hx).fun_sub (h₂.2.1 C x hx))).1
    intro i hi
    have hdiff : iteratedFDeriv ℂ i (fun x => φ x C - χ x C) 0 =
        fieldJet φ i C - fieldJet χ i C :=
      iteratedFDeriv_sub_apply ((h₁.2.1 C 0 (mem_ball_self h₁.1)).contDiffAt.of_le le_top)
        ((h₂.2.1 C 0 (mem_ball_self h₂.1)).contDiffAt.of_le le_top)
    exact hdiff.trans (sub_eq_zero.mpr (congrFun (hj i (Nat.le_of_lt_succ hi)) C))
  let Extends := fun (j : ∀ i : ℕ, i ≤ N → Jet i) (φ : Point → (Fin 4 → SpinIndex) → ℂ) =>
    IsNegMasslessOn G B Wc.radius φ ∧ ∀ i hi, fieldJet φ i = j i hi
  let applyK := fun j : (∀ i : ℕ, i ≤ N → Jet i) =>
    if h : ∃ φ, Extends j φ then e1PenroseInverse G B A.φ (Γ q) h.choose else 0
  have hdesc : ∀ φ, IsNegMasslessOn G B Wc.radius φ →
      e1LineNormalVanishesOn (N+1) ann (fun z =>
        applyK (fun k _ => fieldJet φ k) z - e1PenroseInverse G B A.φ (Γ q) φ z) := by
    intro φ hφ'
    have ex : ∃ χ, Extends (fun i _ => fieldJet φ i) χ := ⟨φ,hφ',fun _ _ => rfl⟩
    have eq : applyK (fun i _ => fieldJet φ i) = e1PenroseInverse G B A.φ (Γ q) ex.choose :=
      dite_eq_left ex
    rw [eq]
    exact hK _ _ ex.choose_spec.1 hφ' ex.choose_spec.2
  refine ⟨applyK,hdesc,?_,?_⟩
  · intro j hj
    rw [huniq j hj, hβ']
    exact hdesc _ hsol
  · intro φ hφ' hrec
    have hsame : ∀ i ≤ N, fieldJet φ i = fieldJet (ψ q) i := fun i hi =>
      congrFun (congrFun (huniq _ (hres φ hφ' hrec)) i) hi
    refine ⟨hsame,?_⟩
    rw [hβ']
    exact hK _ _ hφ' hsol hsame

end ProjectiveTwistorEinsteinGerms.Cards

end
