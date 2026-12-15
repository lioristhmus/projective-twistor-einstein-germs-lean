module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_straightened_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_finite_uniform_angular_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_angular_straightening_windows_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical


open Metric


set_option maxHeartbeats 1250000
theorem S_h_1_uniform_straightened_cover_v1_v1
    (hc : T_h_1_finite_uniform_angular_cover_v1)
    (hw : T_h_1_angular_straightening_windows_v1) :
    T_h_1_uniform_straightened_cover_v1 := by
  intro F _ _ _ _ M Ω δ r V Y c I J E hM hΩ hMΩ hδ hr hV hcV hY hY₀ hLeg
  let G := fun i : K5Chart => fun U : Set P9Pt => fun W : Set (F × MPt) =>
      ∃ (V : Set H3ModQ) (rZ rTh : ℝ)
         (φ ψ : (F × MPt) → F1PhasePt → F1PhasePt)
         (st stI : (F × MPt) → F1ZSym → F1ZSym),
        let T := h3Tube V rZ rTh
        let D := {z ∈ f1ConicSector | f1PhaseToContact z ∈ U}
        IsOpen V ∧ IsPreconnected V ∧ 0 < rZ ∧ 0 < rTh ∧
        ∀ t ∈ W,
        (∀ q ∈ J, Y i t q ∈ U → (![q.1, q.2] : H3ModQ) ∈ V) ∧
        AnalyticOnNhd ℂ (φ t) (T) ∧
        AnalyticOnNhd ℂ (ψ t) D ∧
        Set.MapsTo (ψ t) D (T) ∧
        (∀ q ∈ T,
          φ t q ∈ f1ConicSector ∧ ψ t (φ t q) = q) ∧
        (∀ w ∈ D, φ t (ψ t w) = w) ∧
        (∀ q ∈ T, ∀ c : ℂ, c ≠ 0 →
          φ t (q.1, c • q.2) = ((φ t q).1, c • (φ t q).2)) ∧
        (∀ w ∈ D, ∀ c : ℂ, c ≠ 0 →
          ψ t (w.1, c • w.2) = ((ψ t w).1, c • (ψ t w).2)) ∧
        (∀ q ∈ T, ∀ v : F1PhasePt,
          ∑ m : Fin 3, (φ t q).2 m * (fderiv ℂ (φ t) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
        (∀ q ∈ T ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
          ∃ t' : ℂ, t' ≠ 0 ∧ φ t q = f1ContactToPhase (Y i t q2) t') ∧
        f1IsSheafLocalOpMap D (T)
          (st t) (φ t) ∧
        f1IsSheafLocalOpMap (T) D
          (stI t) (ψ t) ∧
        (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ D →
          IsOpen V_t → f1IsConic V_t → V_t ⊆ T →
          IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
          Set.MapsTo (φ t) V_t V_s → Set.MapsTo (ψ t) V_r V_t →
          ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (stI t (st t P)) P) ∧
        (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ T →
          IsOpen V_r → f1IsConic V_r → V_r ⊆ D →
          IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
          Set.MapsTo (ψ t) V_r V_t → Set.MapsTo (φ t) V_i V_r →
          ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (st t (stI t P)) P)
  have hIJ : I ⊆ J := closedBall_subset_closedBall hr.le
  have hE : IsOpen E := hΩ.prod isOpen_ball
  obtain ⟨n,ref,U,K,A,d,ho,hMA,hA,hp,hsmall,hcov,hcell,hst⟩ :=
    hc F M Ω δ V Y G hM hΩ hMΩ hδ hV hcV
      (fun i => (hY i).continuousOn.mono (Set.prod_mono (Subset.refl _) hIJ))
      (fun i s hs q hq => hY₀ i s hs q (hIJ hq))
      (fun i q hq s hs => hw _ E r (Y i) (s,0) q hE
        ⟨hMΩ hs, mem_ball_self hδ⟩ (closedBall_subset_ball hr hq) (hY i)
        (hY₀ i s hs) (hLeg i))
  refine ⟨n,ref,U,K,A,d,ho,hMA,hA,hp,hsmall,hcov,hcell,?_⟩
  intro s hs j
  obtain ⟨W,_,hwj,_,B,rZ,rTh,φ,ψ,st,stI,hB,hcB,hZ,hTh,he⟩ := hst s hs j
  exact ⟨B,rZ,rTh,fun x => φ (s,x),fun x => ψ (s,x),fun x => st (s,x),fun x => stI (s,x),
    hB,hcB,hZ,hTh,fun x hx => he (s,x) (hwj ⟨rfl,hx⟩)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
