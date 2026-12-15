module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_physical_rehit_pivot_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology BigOperators

private theorem physicalFrameJetInverse (hCal : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    (M : ℂ → Matrix Index Index ℂ) (hM : ∀ a b, AnalyticAt ℂ (fun ε => M ε a b) 0)
    (hDet : (M 0).det ≠ 0) :
    let J : Matrix Index Index (JetAlgebra N) := fun a b => jetTrunc N (fun ε => M ε a b)
    let I : Matrix Index Index (JetAlgebra N) := fun a b => jetTrunc N (fun ε => (M ε)⁻¹ a b)
    I * J = 1 := by
  intro J I
  obtain ⟨_, hCong, _, hZero, hOne, _, hMul, _, _, hSum, _⟩ := hCal.1
  have hInv := AnalyticMatrixInverse.analyticAt_inverse_component M hM hDet
  have hNear := (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.eventually_ne hDet
  ext a b
  change (∑ c : Index, jetTrunc N (fun ε => (M ε)⁻¹ a c) * jetTrunc N (fun ε => M ε c b)) =
    (1 : Matrix Index Index (JetAlgebra N)) a b
  have hSum₁ := hSum N Finset.univ (fun c ε => (M ε)⁻¹ a c * M ε c b)
    (fun c _ => (hInv a c).fun_mul (hM c b))
  have hSum₂ := hSum₁.trans
    (Finset.sum_congr rfl fun c _ => hMul N (hInv a c) (hM c b))
  have hPt : (fun ε => ∑ c : Index, (M ε)⁻¹ a c * M ε c b) =ᶠ[𝓝 (0 : ℂ)]
      fun _ => if a = b then 1 else 0 := by
    filter_upwards [hNear] with ε he
    change ((M ε)⁻¹ * M ε) a b = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he), Matrix.one_apply]
  have hVal : jetTrunc N (fun _ => if a = b then 1 else 0) = if a = b then 1 else 0 := by
    by_cases he : a = b
    · simpa only [ite_eq_left he] using hOne N
    · simpa only [ite_eq_right he] using hZero N
  exact hSum₂.symm.trans ((hCong N hPt).trans (hVal.trans (by rw [Matrix.one_apply])))

theorem S_9_7_adjacent_physical_rehit_pivot_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) (hTrunc : T_6_jet_trunc_truncate) :
    T_9_7_adjacent_physical_rehit_pivot_v1 := by
  intro N P Λ C C' D D' R R' L L' A A' i z c w w' y y' K K' speed speed' u hT hT'
    hz hz' hw hw' hspeed hspeed' hFrame hDet hSame hBase hV
  let pivot := (p1Hat c.1, p1Hat c.2)
  let dir₁ := (p1Other c.1, p1Hat c.2)
  let dir₂ := (p1Hat c.1, p1Other c.2)
  let base₃ := (p1Other c.1, p1Other c.2)
  let e := fun (speed : ℂ → ℂ) (w : ℂ → P9Pt) ε (a : Index) =>
    speed ε * nullDir c (hitDir (w ε)) a
  let Kₙ : Matrix Index Index (JetAlgebra N) := fun a b => jetTrunc N (fun ε => K ε a b)
  let Kₙ' : Matrix Index Index (JetAlgebra N) := fun a b => jetTrunc N (fun ε => K' ε a b)
  let I : Matrix Index Index (JetAlgebra N) := fun a b => jetTrunc N (fun ε => (K ε)⁻¹ a b)
  let Eₙ := jetTruncVec N (e speed w)
  let Eₙ' := jetTruncVec N (e speed' w')
  have hK : Kₙ = Kₙ' := by ext a b; exact hSame a b
  have hI : I * Kₙ = 1 := physicalFrameJetInverse hCal N K (fun a b => (hFrame a b).1) hDet
  have hE (f : ℂ → P9Pt) (speed : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
      (hhspeedF : AnalyticAt ℂ speed 0) (a : Index) :
      AnalyticAt ℂ (fun ε => e speed f ε a) 0 := by
    have hW (s : Fin 5) : AnalyticAt ℂ (fun ε => f ε s) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) s).analyticAt _).comp hf
    have hSpin (il : Bool) (s : SpinIndex) (m : Fin 5) :
        AnalyticAt ℂ (fun ε => p1Spinor il (f ε m) s) 0 := by
      by_cases h : s = p1Hat il
      · simp [p1Spinor, h, analyticAt_const]
      · simpa only [p1Spinor, ite_eq_right h] using hW m
    exact hhspeedF.fun_mul ((hSpin c.1 a.1 3).fun_mul (hSpin c.2 a.2 4))
  obtain ⟨_, _, _, _, _, _, hMul, _, _, hSum, _⟩ := hCal.1
  have hMV (F : ℂ → Matrix Index Index ℂ) (v : ℂ → MPt)
      (hF : ∀ a b : Index, AnalyticAt ℂ (fun ε => F ε a b) 0)
      (hv : ∀ a : Index, AnalyticAt ℂ (fun ε => v ε a) 0) :
      jetTruncVec N (fun ε => (F ε).mulVec (v ε)) =
        Matrix.mulVec (Matrix.of (fun a b : Index => jetTrunc N (fun ε => F ε a b)))
          (jetTruncVec N v) := by
    funext a
    change jetTrunc N (fun ε => ∑ b : Index, F ε a b * v ε b) =
      ∑ b : Index, jetTrunc N (fun ε => F ε a b) * jetTrunc N (fun ε => v ε b)
    exact (hSum N Finset.univ (fun b ε => F ε a b * v ε b)
      (fun b _ => (hF a b).fun_mul (hv b))).trans
      (Finset.sum_congr rfl fun b _ => hMul N (hF a b) (hv b))
  obtain ⟨_, _, hNonzero, _, _, _, _, _, _, hVel, _⟩ := hT.2.2.2.2.2 i z hz
  obtain ⟨_, _, _, _, _, _, _, _, _, hVel', _⟩ := hT'.2.2.2.2.2 i z hz'
  have hEq (F : ℂ → Matrix Index Index ℂ) (speed : ℂ → ℂ) (f : ℂ → P9Pt) :
      (fun ε => speed ε • (F ε).mulVec (nullDir c (hitDir (f ε)))) =
        fun ε => (F ε).mulVec (e speed f ε) := by
    funext ε
    rw [← Matrix.mulVec_smul]
    rfl
  have hLeft : jetTruncVec N (u L) = Kₙ.mulVec Eₙ := by
    calc
      _ = jetTruncVec N (fun ε => speed ε • (K ε).mulVec (nullDir c (hitDir (w ε)))) := funext hVel
      _ = jetTruncVec N (fun ε => (K ε).mulVec (e speed w ε)) := congrArg (jetTruncVec N) (hEq K speed w)
      _ = _ := hMV K (e speed w) (fun a b => (hFrame a b).1) (hE w speed hw hspeed)
  have hRight : jetTruncVec N (u L') = Kₙ'.mulVec Eₙ' := by
    have hVelₙ (a : Index) :
        jetTrunc N (fun ε => u L' ε a) =
          jetTrunc N (fun ε => speed' ε * (K' ε).mulVec (nullDir c (hitDir (w' ε))) a) :=
      ((hTrunc N (N+1) (Nat.le_succ N) _).symm.trans
        (congrArg (restriction N) (hVel' a))).trans (hTrunc N (N+1) (Nat.le_succ N) _)
    calc
      _ = jetTruncVec N (fun ε => speed' ε • (K' ε).mulVec (nullDir c (hitDir (w' ε)))) := funext hVelₙ
      _ = jetTruncVec N (fun ε => (K' ε).mulVec (e speed' w' ε)) := congrArg (jetTruncVec N) (hEq K' speed' w')
      _ = _ := hMV K' (e speed' w') (fun a b => (hFrame a b).2) (hE w' speed' hw' hspeed')
  have hProd : Kₙ.mulVec Eₙ = Kₙ.mulVec Eₙ' := by
    rw [hK] at hLeft ⊢
    exact hLeft.symm.trans (hV.trans hRight)
  have hEeq : Eₙ = Eₙ' := by
    have h := congrArg I.mulVec hProd
    simpa only [Matrix.mulVec_mulVec, hI, Matrix.one_mulVec] using h
  have hPhasePivot (f : P9Pt) : nullDir c (hitDir f) pivot = 1 := by
    simp [nullDir, pivot, p1Spinor]
  have hPhaseFirst (f : P9Pt) : nullDir c (hitDir f) dir₁ = f 3 := by
    rcases c with ⟨c₁,c₂⟩
    cases c₁ <;> cases c₂ <;> simp [nullDir, dir₁, hitDir, p1Spinor, p1Hat, p1Other]
  have hPhaseSecond (f : P9Pt) : nullDir c (hitDir f) dir₂ = f 4 := by
    rcases c with ⟨c₁,c₂⟩
    cases c₁ <;> cases c₂ <;> simp [nullDir, dir₂, hitDir, p1Spinor, p1Hat, p1Other]
  have hScale : jetTrunc N speed = jetTrunc N speed' := by
    simpa only [Eₙ, Eₙ', jetTruncVec, e, hPhasePivot, mul_one] using congrFun hEeq pivot
  have hAngular (a : Index) (s : Fin 5) (hs : ∀ f : P9Pt, nullDir c (hitDir f) a = f s) :
      jetTrunc N (fun ε => w ε s) = jetTrunc N (fun ε => w' ε s) := by
    have he : jetTrunc N (fun ε => speed ε * w ε s) = jetTrunc N (fun ε => speed' ε * w' ε s) := by
      simpa only [Eₙ, Eₙ', jetTruncVec, e, hs] using congrFun hEeq a
    have hwₛ : AnalyticAt ℂ (fun ε => w ε s) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) s).analyticAt _).comp hw
    have hwₛ' : AnalyticAt ℂ (fun ε => w' ε s) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) s).analyticAt _).comp hw'
    rw [hMul N hspeed hwₛ, hMul N hspeed' hwₛ', ← hScale] at he
    let Ispeed := jetTrunc N (fun ε => (speed ε)⁻¹)
    have hi : Ispeed * jetTrunc N speed = 1 := (hCal.1.2.2.2.2.2.2.2.2.2.2.1 N hspeed hNonzero).1
    simpa only [← mul_assoc, hi, one_mul] using congrArg (Ispeed * ·) he
  have hBase₁ (f : P9Pt) : hitBase c f dir₁ = f 0 := by
    rcases c with ⟨c₁,c₂⟩
    cases c₁ <;> cases c₂ <;> simp [hitBase, dir₁, p1Hat, p1Other]
  have hBase₂ (f : P9Pt) : hitBase c f dir₂ = f 1 := by
    rcases c with ⟨c₁,c₂⟩
    cases c₁ <;> cases c₂ <;> simp [hitBase, dir₂, p1Hat, p1Other]
  have hBase₃ (f : P9Pt) : hitBase c f base₃ = f 2 := by
    rcases c with ⟨c₁,c₂⟩
    cases c₁ <;> cases c₂ <;> simp [hitBase, base₃, p1Hat, p1Other]
  refine ⟨?_, hScale⟩
  funext s
  fin_cases s
  · change jetTrunc N (fun ε => w ε 0) = jetTrunc N (fun ε => w' ε 0)
    simpa only [jetTruncVec, y, y', hBase₁] using congrFun hBase dir₁
  · change jetTrunc N (fun ε => w ε 1) = jetTrunc N (fun ε => w' ε 1)
    simpa only [jetTruncVec, y, y', hBase₂] using congrFun hBase dir₂
  · change jetTrunc N (fun ε => w ε 2) = jetTrunc N (fun ε => w' ε 2)
    simpa only [jetTruncVec, y, y', hBase₃] using congrFun hBase base₃
  · exact hAngular dir₁ 3 hPhaseFirst
  · exact hAngular dir₂ 4 hPhaseSecond

end ProjectiveTwistorEinsteinGerms.Cards

end
