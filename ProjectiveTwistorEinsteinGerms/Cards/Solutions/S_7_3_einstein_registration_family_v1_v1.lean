module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_einstein_registration_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_buffered_parallel_transition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_fixed_quotient_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_inner_ordinary_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_e_5_einstein_family_v1
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

private theorem reg_negMasslessFreeRecord_congr_germ
    {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ} {ε : ℝ} (hε : 0 < ε)
    (heq : ∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex, ψ₁ x B = ψ₂ x B) :
    negMasslessFreeRecord ψ₁ = negMasslessFreeRecord ψ₂ := by
  funext r
  unfold negMasslessFreeRecord
  congr 1
  funext u p
  unfold negMasslessArray
  have hev : (fun x => ψ₁ x (fun i => u (Sum.inr i))) =ᶠ[𝓝 (0 : Point)]
      fun x => ψ₂ x (fun i => u (Sum.inr i)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun x hx =>
      heq x hx (fun i => u (Sum.inr i))
  rw [(hev.iteratedFDeriv ℂ r).eq_of_nhds]


/-- The common domain and maps are fixed before choosing the descended
forms. Only their values on these maps enter the decoded records. -/
theorem S_7_3_einstein_registration_family_v1_v1
    (hComp : T_2_3_ordinary_comparable_equiv)
    (hFactor : T_7_2_buffered_parallel_transition_v1)
    (hDesc : T_7_2_fixed_quotient_descent_v1)
    (hRestr : T_7_2_inner_ordinary_restriction_v1)
    (hReg : T_7_3_ordinary_registration)
    (hOrd : T_7_4_ordinary_counits_and_cross_inverses)
    (hPI : T_e_1_penrose_inverse)
    (hE5 : T_e_2_e_5_einstein_family_v1) :
    T_7_3_einstein_registration_family_v1 := by
  intro P _ _ _ W K Λ g ρ E ψ hW hK hKn hKW hData hg hE hML hψ
  obtain ⟨V,R,s,t,r,M,Ψ,H,Γ,hV,hKV,hVW,ht,hts,hsR,hRρ,hHdef,hΓdef,hF,hΨ,hH,hΓ,
      hr,hM,hrt,hMt,hMr,hQ,hG0,hU,hO,hSat,hClosed,I,ε,U_in,O_in,hKI,hIV,hε,hεr,
      hFam,hPar,hKop,_,_,_⟩ :=
    hE5 P W K Λ g ρ E hW hK hKn hKW hData hg hE
  let U := fun b => e2BufferedUV1 r M (Γ b)
  let O := fun b => e2BufferedOV1 r M (H b) (Γ b)
  let φ := fun b => e2BufferedPhiV1 (H b)
  let U' : P → Bool → Set (Fin 3 → ℂ) := fun b a =>
    {z ∈ U b a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
  let O' : P → Bool → Bool → Set (Fin 3 → ℂ) := fun b a c =>
    {z ∈ O b a c | z ∈ U' b a ∧ φ b a c z ∈ U' b c}
  let L := fun p => e1TwoChartBundleTrans (g p) (E p) (φ p) (Γ p)
  let b := fun p => e1PenroseInverse (g p) (E p) (φ p) (Γ p) (ψ p)
  let β := fun p => e1TwoChartCocycle (g p) (E p) (φ p) (Γ p) (b p)
  have hIW : I ⊆ W := hIV.trans hVW
  have hBA : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) :=
    (hKop ρ ψ hRρ le_rfl (fun p hp => hML p (hIW hp))
      (fun B => (hψ B).mono (Set.prod_mono hIW Set.Subset.rfl))).2.2
  have hFib : ∀ p : P,
      ∃ (aK : Bool → (Fin 3 → ℂ) → ℂ) (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
        (κ : Bool → ℂ → Bool → ℂ), p ∈ I →
        IsNormalizedQuotientOrdinary (Λ p) (g p) ρ (E p) R (r/2) ε
          (U' p) (O' p) (φ p) (H p) (Γ p) aK τ (β p) κ ∧
        ∀ a, ∀ z ∈ U' p a, ∀ y ∈ ball (0 : Fin 2 → ℂ) r,
          let t₁ := e1ParallelFactor1 (g p) (E p) (Γ p) a y z
          let q := Γ p a y z
          let dH := fderiv ℂ (H p a) q
          (∀ w : Point × ℂ, t₁ ^ 2 * alphaThetaForm (g p) (E p) a q w = τ a z (dH w)) ∧
          ∀ w₀ w₁ w₂ : Point × ℂ,
            t₁ ^ 4 * alphaThreeForm (g p) (E p) a q w₀ w₁ w₂ =
              aK a z * (Matrix.of ![dH w₀,dH w₁,dH w₂]).det := by
    intro p
    by_cases hp : p ∈ I
    · have hQp := hQ p (hIV hp)
      obtain ⟨hh,hE',hNeg⟩ := hData p (hIW hp)
      have hE2 := (hFam.2.2.2.2.2.1 p hp).2.2.1
      obtain ⟨tF,lam,aK,τ,hfd,hbase,hLam,hSl,hτ,hAK,κ,hObj,hPhys⟩ :=
        hDesc (Λ p) (g p) ρ (E p) R r (U p) (O p) (φ p) (Ψ p) (H p) (Γ p)
          (e1QuotientSkyLine (H p)) hh hE' hNeg hRρ hQp.1 hQp.2
      obtain ⟨hTF,hLamEq,hCoc⟩ :=
        hFactor (Λ p) (g p) ρ (E p) R r M ε (U p) (O p) (φ p) (Ψ p) (H p) (Γ p)
          (e1QuotientSkyLine (H p)) tF lam aK τ hh hE' hNeg (by linarith) hRρ hQp.1 hQp.2
          hfd hbase hLam hSl hτ rfl (hΓdef p) hE2
      have hPinv := hPI (Λ p) (g p) ρ (E p) R (r/2) ε (U' p) (O' p) (φ p) (H p) (Γ p)
        hh hE' hRρ hE2
      have hb := hCoc (b p) (hPinv.2.2.1.2.1 ρ (ψ p) hRρ le_rfl (hML p (hIW hp))).1.differentiableOn
      have hRes := hRestr (Λ p) (g p) (E p) R r ε (U p) (O p) (φ p) (Ψ p) (H p) (Γ p)
        (e1QuotientSkyLine (H p)) lam aK τ κ (fun _ _ _ => 0) (β p)
        hQp.2 hObj hPhys hE2 hLamEq hb.1 hb.2
      refine ⟨aK,τ,κ, fun _ => ⟨⟨hh,hE',hNeg,hRρ,hE2,hRes.1,hRes.2,?_⟩,?_⟩⟩
      · intro c z hz w
        have hτ0 := hτ c z hz.1 0 (mem_ball_self (by linarith)) w
        have hΓ0 := ((hE2.2.2.2.2.2.1 c).2.2.1 z hz).1
        rw [(hbase c z hz.1).1,hΓ0] at hτ0
        simpa using hτ0
      · intro c z hz y hy
        have hy' := ball_subset_ball (by linarith : r ≤ 2*r) hy
        dsimp only
        rw [← hTF c z hz y hy]
        exact ⟨hτ c z hz.1 y hy',hAK c z hz.1 y hy'⟩
    · exact ⟨0,0,0,fun h => (hp h).elim⟩
  choose aK τ κ hZ using hFib
  let Z : P → OrdinaryTuple Bool := fun p =>
    ⟨U' p, O' p, φ p, e1QuotientSkyLine (H p), L p, aK p, τ p, β p, κ p⟩
  refine ⟨Z,V,R,s,t,r,M,Ψ,H,Γ,hV,hKV,hVW,ht,hts,hsR,hRρ,hHdef,hΓdef,hF,hΨ,hH,hΓ,
    hr,hM,hrt,hMt,hMr,hQ,hG0,hU,hO,hSat,hClosed,I,ε,U_in,O_in,hKI,hIV,hε,hεr,hFam,
    hBA,hPar.2,?_,?_⟩
  · intro C hC hsub
    obtain ⟨L₀,hL₀⟩ := (hK.prod hC).exists_bound_of_continuousOn
      (hBA.continuousOn.mono (Set.prod_mono hKI hsub))
    exact ⟨L₀,fun p hp z hz => hL₀ (p,z) ⟨hp,hz⟩⟩
  intro p hp
  let A := Z p
  have hNorm := (hZ p hp).1
  have hObj : IsOrdinaryTuple (Λ p) A := hNorm.2.2.2.2.2.1
  have hRight := hReg.2.2.2 (Λ p) A (g p) ρ (E p) R (r/2) ε (H p) (Γ p) (ψ p)
    hNorm rfl rfl (hML p (hIW hp)) (fun _ _ => rfl)
  have hDec : IsOrdinaryDecodedRecords (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ
      (germPlusRecord (Λ p) (g p)) (negMasslessFreeRecord (ψ p)) :=
    ⟨g p,ρ,E p,R,r/2,ε,A.U,A.O,A.φ,H p,Γ p,A.aK,A.τ,A.β,A.κ,hNorm,
      hComp.2.2.2.1 hNorm.2.2.2.2.2.1.1.1,rfl,
      (reg_negMasslessFreeRecord_congr_germ hε hRight.1).symm⟩
  obtain ⟨hUniq,hChosen,hd,hPlus,hMinus⟩ := hOrd.1 (Λ p) Bool A hObj
  have heq : (ordinaryFreePlus (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ,
    ordinaryFreeMinus (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ) =
    (germPlusRecord (Λ p) (g p),negMasslessFreeRecord (ψ p)) := hUniq.unique hChosen hDec
  have hdPlus := hPlus.trans (congrArg Prod.fst heq)
  have hdMinus := hMinus.trans (congrArg Prod.snd heq)
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,hNorm,hObj,(hZ p hp).2,hRight.1,hRight.2.2,hDec,
    hd,hdPlus,hdMinus,?_⟩
  intro a ha hP hN
  have hdp : generationPlus (ordinaryTupleDecodeInput (Λ p) A) = generationPlus a := hdPlus.trans hP
  have hdn : generationMinus (ordinaryTupleDecodeInput (Λ p) A) = generationMinus a := hdMinus.trans hN
  have hΓa := hReg.2.1 (Λ p) a ha
  let B := ordinaryRegister (Λ p) a
  have hB : IsOrdinaryTuple (Λ p) B := hΓa.2.1
  obtain ⟨_,_,hdB,hBp,hBn⟩ := hOrd.1 (Λ p) Bool B hB
  have hdp' := hdp.trans (hBp.trans hΓa.2.2.2.1).symm
  have hdn' := hdn.trans (hBn.trans hΓa.2.2.2.2.1).symm
  exact ⟨⟨g p,ρ,E p,R,r/2,ε,H p,Γ p,ψ p,hNorm,rfl,rfl,hML p (hIW hp),fun _ _ => rfl,hP,hN⟩,
    (hReg.1 _ _ hd ha).2 ⟨hdp,hdn⟩,(hReg.1 _ _ ha hd).2 ⟨hdp.symm,hdn.symm⟩,
    (hOrd.2.2.2.1 (Λ p) Bool Bool A B hObj hB).2 ((hReg.1 _ _ hd hdB).2 ⟨hdp',hdn'⟩),
    (hOrd.2.2.2.1 (Λ p) Bool Bool B A hB hObj).2 ((hReg.1 _ _ hdB hd).2 ⟨hdp'.symm,hdn'.symm⟩)⟩

end ProjectiveTwistorEinsteinGerms.Cards
