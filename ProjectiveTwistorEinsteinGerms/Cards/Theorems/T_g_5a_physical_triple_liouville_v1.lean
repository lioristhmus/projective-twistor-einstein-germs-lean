module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- The physical triple comparison on a single overlap cone with both
associators, proved using the actual coordinate images and their phase. -/
def T_g_5a_physical_triple_liouville_v1 : Prop :=
  ∀ (U_Vk O_Vjk O3_Vijk U_Uk W_jk W_ijk : Set F1PhasePt)
      (k_i k_j k_k φV_ij φV_jk φV_ik φU_ij φU_jk φU_ik : F1ZSym → F1ZSym)
      (Ek_i Ek_k EV_ij EV_jk EV_ik EU_ij EU_jk EU_ik : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (T_ij T_jk T_ik C_U C_V : F1ZSym) (Φ_k Φ_Uik : F1PhasePt → F1PhasePt),
      let Φ := Φ_k ∘ Φ_Uik
      IsOpen U_Vk → f1IsConic U_Vk → IsOpen W_ijk → f1IsConic W_ijk → W_ijk ⊆ f1ConicSector →
      f1IsLocalOpMap O3_Vijk W_ijk k_i Ek_i →
      f1IsLocalOpMap U_Vk U_Uk k_k Ek_k →
      f1IsLocalOpMap W_jk W_ijk φU_ij EU_ij →
      f1IsLocalOpMap U_Uk W_jk φU_jk EU_jk →
      f1IsLocalOpMap U_Uk W_ijk φU_ik EU_ik →
      f1IsLocalOpMap U_Vk O_Vjk φV_jk EV_jk →
      f1IsLocalOpMap O_Vjk O3_Vijk φV_ij EV_ij →
      f1IsLocalOpMap U_Vk O3_Vijk φV_ik EV_ik →
      g5IsNormalizedUnitary W_ijk T_ij →
      g5IsNormalizedUnitary W_jk T_jk →
      g5IsNormalizedUnitary W_ijk T_ik →
      g5IsNormalizedUnitary W_ijk C_U →
      g5IsNormalizedUnitary O3_Vijk C_V →
      (∀ m P, f1ZIsAnalytic m O_Vjk P →
        f1ZEqOn W_ijk (k_i (φV_ij P)) (g5Ad T_ij m (φU_ij (k_j P)))) →
      (∀ m P, f1ZIsAnalytic m U_Vk P →
        f1ZEqOn W_jk (k_j (φV_jk P)) (g5Ad T_jk m (φU_jk (k_k P))) ∧
        f1ZIsAnalytic m W_jk (k_j (φV_jk P))) →
      (∀ m P, f1ZIsAnalytic m U_Vk P →
        f1ZEqOn W_ijk (k_i (φV_ik P)) (g5Ad T_ik m (φU_ik (k_k P)))) →
      (∀ m P, f1ZIsAnalytic m U_Uk P →
        f1ZEqOn W_ijk (φU_ij (φU_jk P)) (g5Ad C_U m (φU_ik P))) →
      (∀ m P, f1ZIsAnalytic m U_Vk P →
        f1ZEqOn O3_Vijk (φV_ij (φV_jk P)) (g5Ad C_V m (φV_ik P))) →
      Set.MapsTo Φ_Uik W_ijk U_Uk →
      (∀ f q, q ∈ U_Uk → Ek_k f q = f (Φ_k q)) →
      (∀ f q, q ∈ W_ijk → EU_ik f q = f (Φ_Uik q)) →
      (∀ q ∈ W_ijk, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ q).2 a * fderiv ℂ (fun z => (Φ z).1 a) q v =
          ∑ a : Fin 3, q.2 a * v.1 a) →
      g5SatisfiesBothAssocDescent W_ijk k_i φU_ij T_ij T_jk T_ik C_U C_V

end ProjectiveTwistorEinsteinGerms.Cards

end
