module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_simultaneous_diagram_comparisons_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6b_curved_lt_naturality_and_lorentz_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6c_lorentz_ruling_swap_witness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_5_source_obstruction_six_modes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_7_lorentz_antilinear_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_projective_infinity_tractor_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5a_physical_op_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5d_coupled_lorentz_op_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_op_composition_and_mixed_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1

/-!
# Solution Card for Theorem J.6: Simultaneous Diagram Comparisons `β_O = Q(θ_O) ∘ ρ_O`
and `α_A = Can(η_A) ∘ β_{𝒮_op A}` (`S_j_6_simultaneous_diagram_comparisons_v1_v1`)

Slim modular assembly combining Helper Cards `T_j_6a_curved_lt_bundle_and_beta_v1`,
`T_j_6b_curved_lt_naturality_and_lorentz_ode_v1`, and `T_j_6c_lorentz_ruling_swap_witness_v1`
with Parts I, III.3–4, IV, and V.2–3b. Strictly 1 public declaration
(`theorem S_j_6_simultaneous_diagram_comparisons_v1_v1`), zero `S_extra_defs`, zero
`C_*`/`S_*`/direct-`D_*` imports, zero warnings, zero division by `Λ`, and strictly standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Private Utility Lemmas -/

private theorem j6_g5IsNormalizedUnitary_mono {U V : Set F1PhasePt} {T : F1ZSym}
    (hV_open : IsOpen V) (hV_conic : f1IsConic V) (hsub : V ⊆ U)
    (hT : g5IsNormalizedUnitary U T) : g5IsNormalizedUnitary V T := by
  rcases hT with ⟨⟨hfilt, _, _, hpieces, hgev⟩, ⟨hfilt1, h0⟩, hadjL, hadjR⟩
  refine ⟨⟨fun d hd q hq => hfilt d hd q (hsub hq), hV_open, hV_conic, ?_, ?_⟩,
    ⟨fun d hd q hq => hfilt1 d hd q (hsub hq), fun q hq => h0 q (hsub hq)⟩,
    fun d q hq => hadjL d q (hsub hq), fun d q hq => hadjR d q (hsub hq)⟩
  · intro r
    exact ⟨(hpieces r).1.mono hsub, fun q hq c hc => (hpieces r).2 q (hsub hq) c hc⟩
  · intro K hK hKV
    exact hgev K hK (hKV.trans hsub)


private theorem j6_comp_id_germ {f g : MPt → MPt}
    (hf : f =ᶠ[𝓝 (0 : MPt)] id) (hg : g =ᶠ[𝓝 (0 : MPt)] id) :
    (g ∘ f) =ᶠ[𝓝 (0 : MPt)] id := by
  have hf0 : f 0 = 0 := hf.self_of_nhds
  have hf_cont : ContinuousAt f 0 := continuousAt_id.congr hf.symm
  have hgf : ∀ᶠ x in 𝓝 (0 : MPt), g (f x) = f x :=
    hf_cont.eventually (by rw [hf0]; exact hg)
  filter_upwards [hf, hgf] with x hfx hgfx
  show g (f x) = x
  rw [hgfx]
  exact hfx

private theorem j6_comp_id_germ_fun {f g : MPt → MPt}
    (hf : f =ᶠ[𝓝 (0 : MPt)] id) (hg : g =ᶠ[𝓝 (0 : MPt)] id) :
    (fun x => g (f x)) =ᶠ[𝓝 (0 : MPt)] id :=
  j6_comp_id_germ hf hg

private theorem j6_comp_germ_right_id {f g : MPt → MPt}
    (hf : f =ᶠ[𝓝 (0 : MPt)] id) :
    (g ∘ f) =ᶠ[𝓝 (0 : MPt)] g := by
  filter_upwards [hf] with x hfx
  simp [Function.comp, hfx]


/-! ### Part 1: Exact Actual Operator/Module Comparison Composition & Coherence -/

private theorem j6_part1a
    (hf1 : T_f_1_local_model_v1)
    (hh4comp : T_h_4c2c_op_composition_and_mixed_conjugation_v1) :
    ∀ {ι₁ ι₂ ι₃ : Type} (O_s : IndependentOperatorTuple ι₁)
      (O_t : IndependentOperatorTuple ι₂) (O_u : IndependentOperatorTuple ι₃)
      (x_s x_t x_u : MPt) (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) (l₁ l₂ : ι₃)
      (U_s1 U_s2 U_t1 U_t2 U_u1 U_u2 D_ov_s D_ov_t D_ov_u D3_s D3_t D3_u : Set F1PhasePt)
      (W_s1 W_s2 W_t1 W_t2 W_u1 : Set ((ℂ × ℂ) × ℂ))
      (Φ_a1 Φ_a2 Φ_b1 Φ_b2 φ_s_12 φ_t_12 φ_u_12 : F1PhasePt → F1PhasePt)
      (k_i k_j l_i l_j φ_s φ_t φ_u : F1ZSym → F1ZSym)
      (U_ij U_jk U_ik V_ij V_jk V_ik C_s C_t C_u : F1ZSym)
      (F_i F_j G_i G_j : OpModSec → OpModSec),
      IsOpen U_s1 → f1IsConic U_s1 → IsOpen U_s2 → f1IsConic U_s2 →
      IsOpen U_t1 → f1IsConic U_t1 → IsOpen U_t2 → f1IsConic U_t2 →
      IsOpen U_u1 → f1IsConic U_u1 → IsOpen U_u2 → f1IsConic U_u2 →
      IsOpen D_ov_s → f1IsConic D_ov_s → D_ov_s ⊆ U_s1 →
      IsOpen D_ov_t → f1IsConic D_ov_t → D_ov_t ⊆ U_t1 →
      IsOpen D_ov_u → f1IsConic D_ov_u → D_ov_u ⊆ U_u1 →
      IsOpen D3_s → f1IsConic D3_s → D3_s ⊆ D_ov_s →
      IsOpen D3_t → f1IsConic D3_t → D3_t ⊆ D_ov_t →
      IsOpen D3_u → f1IsConic D3_u → D3_u ⊆ D_ov_u →
      Set.MapsTo Φ_a1 U_t1 U_s1 → Set.MapsTo Φ_a2 U_t2 U_s2 →
      Set.MapsTo Φ_b1 U_u1 U_t1 → Set.MapsTo Φ_b2 U_u2 U_t2 →
      Set.MapsTo φ_s_12 D_ov_s U_s2 → Set.MapsTo φ_t_12 D_ov_t U_t2 →
      Set.MapsTo φ_u_12 D_ov_u U_u2 →
      Set.MapsTo Φ_a1 D_ov_t D_ov_s → Set.MapsTo Φ_b1 D_ov_u D_ov_t →
      Set.MapsTo Φ_a1 D3_t D3_s → Set.MapsTo Φ_b1 D3_u D3_t →
      Set.MapsTo φ_u_12 D3_u U_u2 → Set.MapsTo (fun q => Φ_b2 (φ_u_12 q)) D3_u U_t2 →
      (∀ q ∈ D_ov_u, Φ_b2 (φ_u_12 q) = φ_t_12 (Φ_b1 q)) →
      ContinuousOn Φ_a1 U_t1 →
      (∀ q ∈ U_t1, ∀ c : ℂ, c ≠ 0 → Φ_a1 (q.1, c • q.2) = ((Φ_a1 q).1, c • (Φ_a1 q).2)) →
      ContinuousOn Φ_a2 U_t2 →
      (∀ q ∈ U_t2, ∀ c : ℂ, c ≠ 0 → Φ_a2 (q.1, c • q.2) = ((Φ_a2 q).1, c • (Φ_a2 q).2)) →
      ContinuousOn Φ_b2 U_u2 →
      (∀ q ∈ U_u2, ∀ c : ℂ, c ≠ 0 → Φ_b2 (q.1, c • q.2) = ((Φ_b2 q).1, c • (Φ_b2 q).2)) →
      ContinuousOn φ_t_12 D_ov_t →
      (∀ q ∈ D_ov_t, ∀ c : ℂ, c ≠ 0 → φ_t_12 (q.1, c • q.2) = ((φ_t_12 q).1, c • (φ_t_12 q).2)) →
      f1IsSheafLocalOpMap U_s1 U_t1 k_i Φ_a1 →
      f1IsSheafLocalOpMap U_s2 U_t2 k_j Φ_a2 →
      f1IsSheafLocalOpMap U_t1 U_u1 l_i Φ_b1 →
      f1IsSheafLocalOpMap U_t2 U_u2 l_j Φ_b2 →
      f1IsSheafLocalOpMap U_s2 D_ov_s φ_s φ_s_12 →
      f1IsSheafLocalOpMap U_t2 D_ov_t φ_t φ_t_12 →
      f1IsSheafLocalOpMap U_u2 D_ov_u φ_u φ_u_12 →
      g5IsNormalizedUnitary U_t2 U_jk → g5IsNormalizedUnitary D3_t U_ik →
      g5IsNormalizedUnitary U_u2 V_jk → g5IsNormalizedUnitary D3_u V_ik →
      f1ZIsAnalytic 0 D3_s C_s → f1ZIsAnalytic 0 D3_t C_t → f1ZIsAnalytic 0 D3_u C_u →
      (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s2 →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ D_ov_t →
        Set.MapsTo (fun q => Φ_a2 (φ_t_12 q)) V_t V_s →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_t (k_i (φ_s P)) (g5Ad U_ij m (φ_t (k_j P)))) →
      (∀ V_t V_u, IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t2 →
        IsOpen V_u → f1IsConic V_u → V_u ⊆ D_ov_u →
        Set.MapsTo (fun q => Φ_b2 (φ_u_12 q)) V_u V_t →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_u (l_i (φ_t P)) (g5Ad V_ij m (φ_u (l_j P)))) →
      OpIsLocallyStandardModuleAtV2 O_t x_t →
      OpIsLocallyStandardModuleAtV2 O_u x_u →
      OpModDomLiftsInto O_t x_t j₁ D_ov_t W_t1 →
      OpModDomLiftsInto O_u x_u l₁ D_ov_u W_u1 →
      U_t1 = D_ov_t → U_u1 = D_ov_u →
      (∀ d v, opModIsAnalytic d W_s2 v →
        opModIsAnalytic d W_s1 (O_s.tauMod x_s i₁ i₂ v) ∧
        opModIsAnalytic d W_t2 (F_j v) ∧
        opModIsAnalytic d W_t1 (O_t.tauMod x_t j₁ j₂ (F_j v))) →
      (∀ d w, opModIsAnalytic d W_t2 w →
        opModIsAnalytic d W_u1 (O_u.tauMod x_u l₁ l₂ (G_j w))) →
      J6ActualOpModComparisonRep U_s1 U_s2 D_ov_t D3_t W_s1 W_s2 W_t1
        k_i k_j φ_s φ_t U_ij U_jk U_ik C_s C_t
        (O_s.modAct x_s i₁) (O_t.modAct x_t j₁)
        (O_s.tauMod x_s i₁ i₂) (O_t.tauMod x_t j₁ j₂) F_i F_j →
      J6ActualOpModComparisonRep U_t1 U_t2 D_ov_u D3_u W_t1 W_t2 W_u1
        l_i l_j φ_t φ_u V_ij V_jk V_ik C_t C_u
        (O_t.modAct x_t j₁) (O_u.modAct x_u l₁)
        (O_t.tauMod x_t j₁ j₂) (O_u.tauMod x_u l₁ l₂) G_i G_j →
      let W_ij := j6CompUnit l_i U_ij V_ij
      let W_jk := j6CompUnit l_j U_jk V_jk
      let W_ik := j6CompUnit l_i U_ik V_ik
      f1IsSheafLocalOpMap U_s1 U_u1 (l_i ∘ k_i) (Φ_a1 ∘ Φ_b1) ∧
      J6ActualOpModComparisonRep U_s1 U_s2 D_ov_u D3_u W_s1 W_s2 W_u1
        (l_i ∘ k_i) (l_j ∘ k_j) φ_s φ_u W_ij W_jk W_ik C_s C_u
        (O_s.modAct x_s i₁) (O_u.modAct x_u l₁)
        (O_s.tauMod x_s i₁ i₂) (O_u.tauMod x_u l₁ l₂) (G_i ∘ F_i) (G_j ∘ F_j) := by
  intro ι₁ ι₂ ι₃ O_s O_t O_u x_s x_t x_u i₁ i₂ j₁ j₂ l₁ l₂
    U_s1 U_s2 U_t1 U_t2 U_u1 U_u2 D_ov_s D_ov_t D_ov_u D3_s D3_t D3_u
    W_s1 W_s2 W_t1 W_t2 W_u1
    Φ_a1 Φ_a2 Φ_b1 Φ_b2 φ_s_12 φ_t_12 φ_u_12
    k_i k_j l_i l_j φ_s φ_t φ_u
    U_ij U_jk U_ik V_ij V_jk V_ik C_s C_t C_u
    F_i F_j G_i G_j
    hUs1_o hUs1_c hUs2_o hUs2_c hUt1_o hUt1_c hUt2_o hUt2_c hUu1_o hUu1_c hUu2_o hUu2_c
    hDovs_o hDovs_c hDovs_sub hDovt_o hDovt_c hDovt_sub hDovu_o hDovu_c hDovu_sub
    hD3s_o hD3s_c hD3s_sub hD3t_o hD3t_c hD3t_sub hD3u_o hD3u_c hD3u_sub
    hmap_a1 hmap_a2 hmap_b1 hmap_b2 hmap_φs hmap_φt hmap_φu
    hmap_a1ov hmap_b1ov hmap_a1d3 hmap_b1d3 hmap_φud3 hmap_b2φud3 hComm
    hca1 hha1 hca2 hha2 hcb2 hhb2 hcφt hhφt
    hki hkj hli hlj hφs hφt hφu
    hUjk hUik hVjk hVik hCs hCt hCu
    hShSt hShTu hMod_t hMod_u hLift_t hLift_u hUt1_eq hUu1_eq hAn_s hAn_t
    hRep_st hRep_tu
  have hOp := hh4comp.1 U_s1 U_s2 U_t1 U_t2 U_u1 U_u2 D_ov_s D_ov_t D_ov_u D3_s D3_t D3_u
    Φ_a1 Φ_a2 Φ_b1 Φ_b2 φ_s_12 φ_t_12 φ_u_12
    k_i k_j l_i l_j φ_s φ_t φ_u
    U_ij U_jk U_ik V_ij V_jk V_ik C_s C_t C_u
    hUs1_o hUs1_c hUs2_o hUs2_c hUt1_o hUt1_c hUt2_o hUt2_c hUu1_o hUu1_c hUu2_o hUu2_c
    hDovs_o hDovs_c hDovs_sub hDovt_o hDovt_c hDovt_sub hDovu_o hDovu_c hDovu_sub
    hD3s_o hD3s_c hD3s_sub hD3t_o hD3t_c hD3t_sub hD3u_o hD3u_c hD3u_sub
    hmap_a1 hmap_a2 hmap_b1 hmap_b2 hmap_φs hmap_φt hmap_φu
    hmap_a1ov hmap_b1ov hmap_a1d3 hmap_b1d3 hmap_φud3 hmap_b2φud3
    hca1 hha1 hca2 hha2 hcb2 hhb2 hcφt hhφt
    hki hkj hli hlj hφs hφt hφu
    hRep_st.1 hUjk hUik hRep_tu.1 hVjk hVik hCs hCt hCu
    hShSt hShTu hRep_st.2.2.1 hRep_tu.2.2.1
  have hPhys : g5SatisfiesOpPhysicalDescent U_s2 D_ov_u (l_i ∘ k_i) (l_j ∘ k_j) φ_s φ_u
      (j6CompUnit l_i U_ij V_ij) := by
    intro m P hP
    exact hOp.2.2.1 U_s2 D_ov_u hUs2_o hUs2_c Subset.rfl hDovu_o hDovu_c Subset.rfl
      (fun q hq => hmap_a2 (hmap_b2 (hmap_φu hq)))
      (fun q hq => hmap_b2 (hmap_φu hq)) hComm m P hP
  have hLift_t' : OpModDomLiftsInto O_t x_t j₁ U_t1 W_t1 := by rwa [hUt1_eq]
  have hLift_u' : OpModDomLiftsInto O_u x_u l₁ U_u1 W_u1 := by rwa [hUu1_eq]
  have hUij_an : f1ZIsAnalytic 0 U_t1 U_ij := by rw [hUt1_eq]; exact hRep_st.1.1
  have hVij_an : f1ZIsAnalytic 0 U_u1 V_ij := by rw [hUu1_eq]; exact hRep_tu.1.1
  have hOne_t : f1ZIsAnalytic 0 U_t1 f1ZOne := hf1.2.2.2.2.2.2.2.2.2.2.1.2.1 U_t1 hUt1_o hUt1_c
  have hOne_u : f1ZIsAnalytic 0 U_u1 f1ZOne := hf1.2.2.2.2.2.2.2.2.2.2.1.2.1 U_u1 hUu1_o hUu1_c
  have hki_loc := hki U_s1 U_t1 hUs1_o hUs1_c Subset.rfl hUt1_o hUt1_c Subset.rfl hmap_a1
  have hli_loc := hli U_t1 U_u1 hUt1_o hUt1_c Subset.rfl hUu1_o hUu1_c Subset.rfl hmap_b1
  have hMod := hh4comp.2.2.1 O_s O_t O_u x_s x_t x_u i₁ i₂ j₁ j₂ l₁ l₂
    U_s1 U_t1 U_u1 W_s1 W_s2 W_t1 W_t2 W_u1 k_i l_i F_i F_j F_i G_i G_j G_i U_ij V_ij f1ZOne f1ZOne
    hMod_t hMod_u hLift_t' hLift_u' hUij_an hVij_an hOne_t hOne_u
    (fun m A hA => (hki_loc.2.2.2.2.1 m A hA).1)
    (fun m A hA => (hli_loc.2.2.2.2.1 m A hA).1)
    hRep_st.2.2.2.1 hRep_tu.2.2.2.1 hRep_tu.2.2.2.1.1
    (fun d v hv => ⟨(hAn_s d v hv).1, (hAn_s d v hv).2.1, (hAn_s d v hv).2.2, hRep_st.2.2.2.2 d v hv⟩)
    (fun d w hw => ⟨hAn_t d w hw, hRep_tu.2.2.2.2 d w hw⟩)
    (fun d v hv =>
      have hFi : opModIsAnalytic d W_t1 (F_i v) := hRep_st.2.2.2.1.2.2.2.1 d v hv
      ⟨hFi, fun k pt hpt => (hMod_t.2.2.2.2.2.2.1 j₁ U_t1 W_t1 d (F_i v) hLift_t' hFi k pt hpt).symm⟩)
    (fun d w hw =>
      have hGi : opModIsAnalytic d W_u1 (G_i w) := hRep_tu.2.2.2.1.2.2.2.1 d w hw
      fun k pt hpt => (hMod_u.2.2.2.2.2.2.1 l₁ U_u1 W_u1 d (G_i w) hLift_u' hGi k pt hpt).symm)
  exact ⟨hOp.1, hOp.2.1, hPhys, hOp.2.2.2, hMod.1, hMod.2.1⟩

private theorem j6_part1b
    (hh4comp : T_h_4c2c_op_composition_and_mixed_conjugation_v1) :
    ∀ (U_s U_t U_u U_t2 U_u2 D_ov_t D_ov_u : Set F1PhasePt)
      (Φ_a Φ_b Φ_b2 φ_t φ_u : F1PhasePt → F1PhasePt)
      (k_i k_i' l_i l_i' l_j φ_t_op φ_u_op : F1ZSym → F1ZSym)
      (U_ij U_ij' V_ij V_ij' P₁ P₂ Q₁ Q₂ : F1ZSym),
      IsOpen U_s → f1IsConic U_s → IsOpen U_t → f1IsConic U_t → IsOpen U_u → f1IsConic U_u →
      IsOpen U_t2 → f1IsConic U_t2 → IsOpen U_u2 → f1IsConic U_u2 →
      IsOpen D_ov_t → f1IsConic D_ov_t → D_ov_t ⊆ U_t →
      IsOpen D_ov_u → f1IsConic D_ov_u → D_ov_u ⊆ U_u →
      Set.MapsTo Φ_a U_t U_s → Set.MapsTo Φ_b U_u U_t →
      Set.MapsTo Φ_b2 U_u2 U_t2 →
      Set.MapsTo φ_t D_ov_t U_t2 → Set.MapsTo φ_u D_ov_u U_u2 →
      Set.MapsTo Φ_b D_ov_u D_ov_t →
      f1IsSheafLocalOpMap U_s U_t k_i Φ_a → f1IsSheafLocalOpMap U_s U_t k_i' Φ_a →
      f1IsSheafLocalOpMap U_t U_u l_i Φ_b → f1IsSheafLocalOpMap U_t U_u l_i' Φ_b →
      f1IsSheafLocalOpMap U_t2 U_u2 l_j Φ_b2 →
      f1IsSheafLocalOpMap U_t2 D_ov_t φ_t_op φ_t → f1IsSheafLocalOpMap U_u2 D_ov_u φ_u_op φ_u →
      g5IsNormalizedUnitary U_t P₁ → g5IsNormalizedUnitary U_t2 P₂ →
      g5IsNormalizedUnitary U_u Q₁ → g5IsNormalizedUnitary U_u2 Q₂ →
      g5IsNormalizedUnitary D_ov_t U_ij → g5IsNormalizedUnitary D_ov_t U_ij' →
      g5IsNormalizedUnitary D_ov_u V_ij → g5IsNormalizedUnitary D_ov_u V_ij' →
      (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t →
        Set.MapsTo Φ_a V_t V_s →
        ∀ m A, f1ZIsAnalytic m V_s A → f1ZEqOn V_t (k_i' A) (g5Ad P₁ m (k_i A))) →
      (∀ V_t V_u, IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t →
        IsOpen V_u → f1IsConic V_u → V_u ⊆ U_u →
        Set.MapsTo Φ_b V_u V_t →
        ∀ m B, f1ZIsAnalytic m V_t B → f1ZEqOn V_u (l_i' B) (g5Ad Q₁ m (l_i B))) →
      (∀ m B, f1ZIsAnalytic m U_t2 B →
        f1ZEqOn D_ov_u (l_i (φ_t_op B)) (g5Ad V_ij m (φ_u_op (l_j B)))) →
      f1ZEqOn D_ov_t (f1ZProd 0 0 U_ij' (φ_t_op P₂)) (f1ZProd 0 0 P₁ U_ij) →
      f1ZEqOn D_ov_u (f1ZProd 0 0 V_ij' (φ_u_op Q₂)) (f1ZProd 0 0 Q₁ V_ij) →
      let R₁ := j6CompEquivUnit l_i P₁ Q₁
      let R₂ := j6CompEquivUnit l_j P₂ Q₂
      let W_ij := j6CompUnit l_i U_ij V_ij
      let W_ij' := j6CompUnit l_i' U_ij' V_ij'
      g5IsNormalizedUnitary U_u R₁ ∧
      (∀ m A, f1ZIsAnalytic m U_s A → f1ZEqOn U_u (l_i' (k_i' A)) (g5Ad R₁ m (l_i (k_i A)))) ∧
      J6NormalizedRepComparison D_ov_u φ_u_op W_ij' W_ij R₁ R₂ := by
  intro U_s U_t U_u U_t2 U_u2 D_ov_t D_ov_u Φ_a Φ_b Φ_b2 φ_t φ_u
    k_i k_i' l_i l_i' l_j φ_t_op φ_u_op U_ij U_ij' V_ij V_ij' P₁ P₂ Q₁ Q₂
    hUs_o hUs_c hUt_o hUt_c hUu_o hUu_c hUt2_o hUt2_c hUu2_o hUu2_c
    hDovt_o hDovt_c hDovt_sub hDovu_o hDovu_c hDovu_sub
    hmap_a hmap_b hmap_b2 hmap_φt hmap_φu hmap_bov
    hki hki' hli hli' hlj hφt hφu
    hP1 hP2 hQ1 hQ2 hUij hUij' hVij hVij'
    hAdj1 hAdj2 hOv hEq1 hEq2
  have h := hh4comp.2.1 U_s U_t U_u U_t2 U_u2 D_ov_t D_ov_u Φ_a Φ_b Φ_b2 φ_t φ_u
    k_i k_i' l_i l_i' l_j φ_t_op φ_u_op U_ij U_ij' V_ij V_ij' P₁ P₂ Q₁ Q₂
    hUs_o hUs_c hUt_o hUt_c hUu_o hUu_c hUt2_o hUt2_c hUu2_o hUu2_c
    hDovt_o hDovt_c hDovt_sub hDovu_o hDovu_c hDovu_sub
    hmap_a hmap_b hmap_b2 hmap_φt hmap_φu hmap_bov
    hki hki' hli hli' hlj hφt hφu
    hP1 hP2 hQ1 hQ2 hUij hUij' hVij hVij'
    hAdj1 hAdj2 hOv hEq1 hEq2
  exact ⟨h.1, h.2.1, j6_g5IsNormalizedUnitary_mono hDovu_o hDovu_c hDovu_sub h.1, h.2.2⟩

private theorem j6_part1c
    (hf1 : T_f_1_local_model_v1)
    (hg5a : T_g_5a_physical_op_descent_v1) :
    (∀ (U_Wj U_Vj W_ij W_j : Set F1PhasePt)
      (k_i k_j l_i l_j k13_i k13_j φ_s φ_t φ_u : F1ZSym → F1ZSym)
      (El_i Eφ_u : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (U_ij V_ij T13_ij P_i P_j : F1ZSym),
      IsOpen W_ij → f1IsConic W_ij → W_ij ⊆ f1ConicSector →
      f1IsLocalOpMap U_Vj W_ij l_i El_i →
      f1IsLocalOpMap W_j W_ij φ_u Eφ_u →
      g5IsNormalizedUnitary U_Vj U_ij →
      g5IsNormalizedUnitary W_ij V_ij →
      g5IsNormalizedUnitary W_ij T13_ij →
      g5IsNormalizedUnitary W_ij P_i →
      g5IsNormalizedUnitary W_j P_j →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn U_Vj (k_i (φ_s P)) (g5Ad U_ij m (φ_t (k_j P))) ∧
        f1ZIsAnalytic m U_Vj (k_i (φ_s P)) ∧
        f1ZIsAnalytic m U_Vj (φ_t (k_j P))) →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn W_ij (l_i (φ_t (k_j P))) (g5Ad V_ij m (φ_u (l_j (k_j P)))) ∧
        f1ZIsAnalytic m W_j (l_j (k_j P))) →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn W_ij (k13_i (φ_s P)) (g5Ad T13_ij m (φ_u (k13_j P))) ∧
        f1ZEqOn W_ij (k13_i (φ_s P)) (g5Ad P_i m (l_i (k_i (φ_s P)))) ∧
        f1ZEqOn W_j (k13_j P) (g5Ad P_j m (l_j (k_j P)))) →
      (∀ a : Fin 3, ∃ P_a : F1ZSym,
        f1ZIsAnalytic 0 U_Wj P_a ∧ f1ZEqOn W_ij (φ_u (k13_j P_a)) (f1ZCoordY a)) →
      J6NormalizedRepComparison W_ij φ_u T13_ij (j6CompUnit l_i U_ij V_ij) P_i P_j) ∧
    (∀ (U_j W_ij W_ijk : Set F1PhasePt) (φ_ij : F1ZSym → F1ZSym)
      (E_ij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (C_ijk : F1ZSym),
      f1IsLocalOpMap U_j W_ij φ_ij E_ij → W_ijk ⊆ W_ij → g5IsNormalizedUnitary W_ijk C_ijk →
      g5SatisfiesOpPhysicalDescent U_j W_ij id id φ_ij φ_ij f1ZOne ∧
      g5SatisfiesBothAssocDescent W_ijk id φ_ij f1ZOne f1ZOne f1ZOne C_ijk C_ijk) ∧
    (∀ (U_src W_tgt : Set F1PhasePt) (k₁ k₂ k₃ : F1ZSym → F1ZSym)
      (P₁₂ P₂₃ P₁₃ : F1ZSym),
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ f1ConicSector →
      g5IsNormalizedUnitary W_tgt P₁₂ →
      g5IsNormalizedUnitary W_tgt P₂₃ →
      g5IsNormalizedUnitary W_tgt P₁₃ →
      (∀ m P, f1ZIsAnalytic m U_src P →
        f1ZIsAnalytic m W_tgt (k₁ P) ∧
        f1ZEqOn W_tgt (k₂ P) (g5Ad P₁₂ m (k₁ P)) ∧
        f1ZEqOn W_tgt (k₃ P) (g5Ad P₂₃ m (k₂ P)) ∧
        f1ZEqOn W_tgt (k₃ P) (g5Ad P₁₃ m (k₁ P))) →
      (∀ a : Fin 3, ∃ P_a : F1ZSym,
        f1ZIsAnalytic 0 U_src P_a ∧ f1ZEqOn W_tgt (k₁ P_a) (f1ZCoordY a)) →
      f1ZEqOn W_tgt (f1ZProd 0 0 P₂₃ P₁₂) P₁₃ ∧
      (∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn W_tgt (k₁ P) (g5Ad (f1ZAdjoint 0 P₁₂) m (k₂ P)))) ∧
    (∃ (k : Fin 3 → F1ZSym → F1ZSym)
      (φV φU : Fin 3 → Fin 3 → F1ZSym → F1ZSym)
      (T : Fin 3 → Fin 3 → F1ZSym) (C_U C_V : F1ZSym),
      (∀ i, f1IsLocalOpMap f1ConicSector f1ConicSector (k i) id) ∧
      (∀ i j, f1IsLocalOpMap f1ConicSector f1ConicSector (φV i j) id ∧
        f1IsLocalOpMap f1ConicSector f1ConicSector (φU i j) id ∧
        g5IsNormalizedUnitary f1ConicSector (T i j) ∧
        g5SatisfiesOpPhysicalDescent f1ConicSector f1ConicSector (k i) (k j) (φV i j) (φU i j) (T i j)) ∧
      g5IsNormalizedUnitary f1ConicSector C_U ∧
      g5IsNormalizedUnitary f1ConicSector C_V ∧
      (∀ m P, f1ZIsAnalytic m f1ConicSector P →
        f1ZEqOn f1ConicSector (φU 0 1 (φU 1 2 P)) (g5Ad C_U m (φU 0 2 P)) ∧
        f1ZEqOn f1ConicSector (φV 0 1 (φV 1 2 P)) (g5Ad C_V m (φV 0 2 P))) ∧
      g5SatisfiesBothAssocDescent f1ConicSector (k 0) (φU 0 1) (T 0 1) (T 1 2) (T 0 2) C_U C_V ∧
      ∃ q ∈ f1ConicSector,
        C_U (-1) q.1 q.2 ≠ 0 ∧ C_V (-1) q.1 q.2 ≠ 0 ∧
        C_U (-1) q.1 q.2 ≠ C_V (-1) q.1 q.2 ∧
        T 0 1 (-1) q.1 q.2 ≠ 0 ∧ T 1 2 (-1) q.1 q.2 ≠ 0 ∧
        g5Ad (T 0 1) 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0) := by
  refine ⟨?_, hg5a.2.2.2.2.2.2.1.2.1, hg5a.2.2.2.2.2.2.1.2.2, ?_⟩
  · intro U_Wj U_Vj W_ij W_j k_i k_j l_i l_j k13_i k13_j φ_s φ_t φ_u El_i Eφ_u
      U_ij V_ij T13_ij P_i P_j
      hW_o hW_c hW_sub hl_i hφ_u hU hV hT13 hPi hPj h1 h2 h3 h4
    have hEq1 := hg5a.2.2.2.2.2.2.1.1 U_Wj U_Vj W_ij W_j
      k_i k_j l_i l_j k13_i k13_j φ_s φ_t φ_u El_i Eφ_u
      U_ij V_ij T13_ij P_i P_j
      hW_o hW_c hW_sub hl_i hφ_u hU hV hT13 hPi hPj h1 h2 h3 h4
    have hAssoc := hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_ij 0 0 0 P_i (l_i U_ij) V_ij
      hPi.1 (hl_i.2.2.2.2.1 0 U_ij hU.1).1 hV.1
    refine ⟨hPi, fun d q hq => (hEq1 d q hq).trans (hAssoc d q hq)⟩
  · rcases hg5a.2.2.2.2.2.2.2 with ⟨k, φV, φU, T, CU, CV, h5p⟩
    rcases h5p.2.2.2 with ⟨q, hq, h5q⟩
    exact ⟨k, φV, φU, T, CU 0 1 2, CV 0 1 2, h5p.1, h5p.2.1,
      (h5p.2.2.1 0 1 2).1, (h5p.2.2.1 0 1 2).2.1, (h5p.2.2.1 0 1 2).2.2.1, (h5p.2.2.1 0 1 2).2.2.2,
      q, hq, h5q.2.2.1, h5q.2.2.2.1, h5q.2.2.2.2.1, h5q.1, h5q.2.1, h5q.2.2.2.2.2⟩


/-! ### Part 4: Source-Side Simultaneous Comparison `α_A = Can(η_A) ∘ β_{𝒮_op A}` & Pre-Admission -/

private theorem j6_part4a_square_zero
    (h5sym : T_5_symbol_correction)
    (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (a : V →ₗ[ℂ] D5Q (n + 2)) (Z : V →ₗ[ℂ] D5W (n + 2)) :
    J6GeneralSquareZeroCorrection (n + 2) a Z := by
  have hInv := (h5sym (n + 2) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro ha_sym
  let f : V → D5C (n + 2) := fun v => -d5L (n + 2) (a v) + d5Iota (n + 2) (Z v)
  have hf_add : ∀ u v : V, f (u + v) = f u + f v := by
    intro u v
    have hu := hInv (a u) (ha_sym u) (Z u)
    have hv := hInv (a v) (ha_sym v) (Z v)
    have huv := hInv (a (u + v)) (ha_sym (u + v)) (Z (u + v))
    refine (huv.2.2 (f u + f v) ?_ ?_).symm
    · rw [map_add, hu.1, hv.1, map_add, neg_add]
    · rw [map_add, hu.2.1, hv.2.1, map_add]
  have hf_smul : ∀ (r : ℂ) (v : V), f (r • v) = r • f v := by
    intro r v
    have hv := hInv (a v) (ha_sym v) (Z v)
    have hrv := hInv (a (r • v)) (ha_sym (r • v)) (Z (r • v))
    refine (hrv.2.2 (r • f v) ?_ ?_).symm
    · rw [map_smul, hv.1, map_smul, smul_neg]
    · rw [map_smul, hv.2.1, map_smul]
  let c : V →ₗ[ℂ] D5C (n + 2) := ⟨⟨f, hf_add⟩, hf_smul⟩
  refine ⟨c, ⟨fun v => ⟨(hInv (a v) (ha_sym v) (Z v)).1, (hInv (a v) (ha_sym v) (Z v)).2.1⟩,
    fun _ => rfl⟩, ?_⟩
  intro c' ⟨hc'1, _⟩
  ext v
  exact (hInv (a v) (ha_sym v) (Z v)).2.2 (c' v) (hc'1 v).1 (hc'1 v).2


private theorem j6_part4b_source_alpha
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h41inv : T_4_1_record_fixed_mark_invariant)
    (h41uniq : T_4_1_marked_isometry_uniqueness)
    (h57rec : T_5_7_affine_recognition_v1)
    (hh4affcomp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hh4root : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1)
    {Λ : ℂ} {ι α : Type} [Fintype α] {O_A : IndependentOperatorTuple ι} {x_s : MPt → MPt}
    {rs : MPt → ι → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O_A) x_s rs}
    {g_A : MetricField}
    (hOA : IsIndependentOperatorObjectV2 Λ O_A)
    (hCs : J6SkyCoveringRootAtlas O_A x_s Cs)
    (hgA : IsMarkedEinsteinGerm Λ g_A)
    (hMatch : ∀ g_read : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O_A) g_read →
      germPlusRecord Λ g_read = germPlusRecord Λ g_A ∧
      germMinusRecord Λ g_read = germMinusRecord Λ g_A) :
    ∃ g_read : MetricField, J6SourceSideAlphaComparison Λ O_A x_s Cs g_read g_A := by
  have hCA : IsCalibratedAffineObject Λ (opToCalibratedAffine O_A) := (hi3b.1.1 Λ ι O_A hOA).1.2
  rcases hi3b.1.2.2.1 Λ ι (opToCalibratedAffine O_A) hCA with ⟨g_read, hgR⟩
  have hRecR := hgR.1
  have hEinR := hgR.2.2.1
  have hOutA : J6SimultaneousOutputDiagram Λ O_A g_read :=
    hj6a.2.2.2.1 Λ ι O_A g_read hOA hRecR hEinR
  have hRecs := hMatch g_read hRecR
  have hFixedIso : FixedMarkIsometric g_read g_A :=
    h41uniq Λ g_read g_A hEinR hgA hRecs.1 hRecs.2
  have hRecsCheck := h41inv Λ g_read g_A hEinR hgA hFixedIso
  rcases hFixedIso with ⟨η_A, hηVia⟩
  -- Canonical models Can(g_read) and Can(g_A)
  rcases hj6a.2.2.2.2.1 Λ g_read hEinR with
    ⟨κ_read, hfinR, n_read, S_read, C_read, Q_read, h_read_to, h_read_from, hCanRp⟩
  have hCanRead := hCanRp.1
  rcases hCanRp.2 with ⟨A_read, hSkyRead⟩
  rcases hj6a.2.2.2.2.1 Λ g_A hgA with
    ⟨κ_gA, hfinA, n_gA, S_gA, C_gA, Q_gA, h_gA_to, h_gA_from, hCanGAp⟩
  have hCanGA := hCanGAp.1
  rcases hCanGAp.2 with ⟨A_gA, hSkyGA⟩
  have hQread : IsIndependentOperatorObjectV2 Λ Q_read := hCanRead.2.2.2.2.2.2.1
  have hQgA : IsIndependentOperatorObjectV2 Λ Q_gA := hCanGA.2.2.2.2.2.2.1
  have hCQread : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_read) :=
    (hi3b.1.1 Λ (Fin n_read) Q_read hQread).1.2
  have hCQgA : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_gA) :=
    (hi3b.1.1 Λ (Fin n_gA) Q_gA hQgA).1.2
  have hRecQread : CalibratedAffineRecovers (opToCalibratedAffine Q_read) g_read :=
    hCanRead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  have hRecQgA : CalibratedAffineRecovers (opToCalibratedAffine Q_gA) g_A :=
    hCanGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  -- Classical comparisons h_beta, h_CanEta, and exact composite h_alpha := h4CompAffHom C_Qread h_beta h_CanEta
  have hBi := hi3b.2.1.2.1 Λ ι (Fin n_read) (opToCalibratedAffine O_A) (opToCalibratedAffine Q_read)
    g_read hCA hCQread hRecR hRecQread
  rcases hBi.1 with ⟨h_beta, hBp⟩
  have hBetaCmp := hBp.1
  have hBetaBase := hBp.2
  rcases hBi.2.1 with ⟨h_betaInv, hBIp⟩
  have hBetaInvCmp := hBIp.1
  have hBetaInvBase := hBIp.2
  rcases (h57rec.2.2.1 Λ (Fin n_read) (Fin n_gA) (opToCalibratedAffine Q_read)
      (opToCalibratedAffine Q_gA) hCQread hCQgA g_read g_A hRecQread hRecQgA).2.1 η_A hηVia with
    ⟨h_CanEta, hCEp⟩
  have hCanEtaCmp := hCEp.1
  have hCanEtaBase := hCEp.2
  rcases h57rec.2.1.2.2 Λ (Fin n_read) (Fin n_gA) (opToCalibratedAffine Q_read)
      (opToCalibratedAffine Q_gA) hCQread hCQgA h_CanEta hCanEtaCmp with ⟨h_CanEtaInv, hCEIp⟩
  have hCanEtaInvCmp := hCEIp.1
  have hCanEtaL := hCEIp.2.1
  have hCanEtaR := hCEIp.2.2.1
  let h_alpha := h4CompAffHom (opToCalibratedAffine Q_read) h_beta h_CanEta
  have hAlphaCmp : IsCalibratedAffineComparison (opToCalibratedAffine O_A) (opToCalibratedAffine Q_gA) h_alpha :=
    hh4affcomp Λ ι (Fin n_read) (Fin n_gA) (opToCalibratedAffine O_A) (opToCalibratedAffine Q_read)
      (opToCalibratedAffine Q_gA) h_beta h_CanEta hCA hCQread hCQgA hBetaCmp hCanEtaCmp
  have hAlphaBase : h_alpha.base =ᶠ[𝓝 (0 : MPt)] η_A :=
    (j6_comp_germ_right_id hBetaBase).trans hCanEtaBase
  rcases h57rec.2.1.2.2 Λ ι (Fin n_gA) (opToCalibratedAffine O_A) (opToCalibratedAffine Q_gA)
      hCA hCQgA h_alpha hAlphaCmp with ⟨h_alphaInv, hAIp⟩
  have hAlphaInvCmp := hAIp.1
  have hAlphaL := hAIp.2.1
  have hAlphaR := hAIp.2.2.1
  have hIdA := h57rec.2.1.1 Λ ι (opToCalibratedAffine O_A) hCA
  have hIdR := h57rec.2.1.1 Λ (Fin n_read) (opToCalibratedAffine Q_read) hCQread
  have hIdGA := h57rec.2.1.1 Λ (Fin n_gA) (opToCalibratedAffine Q_gA) hCQgA
  have hBetaRt1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O_A) (opToCalibratedAffine O_A)
      (h4CompAffHom (opToCalibratedAffine Q_read) h_beta h_betaInv)
      (idCalibratedAffineHom (opToCalibratedAffine O_A)) :=
    (h57rec.2.2.1 Λ ι ι _ _ hCA hCA g_read g_read hRecR hRecR).2.2 _ _
      (hh4affcomp Λ ι (Fin n_read) ι _ _ _ h_beta h_betaInv hCA hCQread hCA hBetaCmp hBetaInvCmp) hIdA
      (by change (fun x => h_betaInv.base (h_beta.base x)) =ᶠ[𝓝 (0 : MPt)] id
          exact j6_comp_id_germ_fun hBetaBase hBetaInvBase)
  have hBetaRt2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_read) (opToCalibratedAffine Q_read)
      (h4CompAffHom (opToCalibratedAffine O_A) h_betaInv h_beta)
      (idCalibratedAffineHom (opToCalibratedAffine Q_read)) :=
    (h57rec.2.2.1 Λ (Fin n_read) (Fin n_read) _ _ hCQread hCQread g_read g_read hRecQread hRecQread).2.2 _ _
      (hh4affcomp Λ (Fin n_read) ι (Fin n_read) _ _ _ h_betaInv h_beta hCQread hCA hCQread hBetaInvCmp hBetaCmp) hIdR
      (by change (fun x => h_beta.base (h_betaInv.base x)) =ᶠ[𝓝 (0 : MPt)] id
          exact j6_comp_id_germ_fun hBetaInvBase hBetaBase)
  have hCanEtaRt1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_read) (opToCalibratedAffine Q_read)
      (h4CompAffHom (opToCalibratedAffine Q_gA) h_CanEta h_CanEtaInv)
      (idCalibratedAffineHom (opToCalibratedAffine Q_read)) :=
    (h57rec.2.2.1 Λ (Fin n_read) (Fin n_read) _ _ hCQread hCQread g_read g_read hRecQread hRecQread).2.2 _ _
      (hh4affcomp Λ (Fin n_read) (Fin n_gA) (Fin n_read) _ _ _ h_CanEta h_CanEtaInv hCQread hCQgA hCQread hCanEtaCmp hCanEtaInvCmp) hIdR
      hCanEtaL
  have hCanEtaRt2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_gA) (opToCalibratedAffine Q_gA)
      (h4CompAffHom (opToCalibratedAffine Q_read) h_CanEtaInv h_CanEta)
      (idCalibratedAffineHom (opToCalibratedAffine Q_gA)) :=
    (h57rec.2.2.1 Λ (Fin n_gA) (Fin n_gA) _ _ hCQgA hCQgA g_A g_A hRecQgA hRecQgA).2.2 _ _
      (hh4affcomp Λ (Fin n_gA) (Fin n_read) (Fin n_gA) _ _ _ h_CanEtaInv h_CanEta hCQgA hCQread hCQgA hCanEtaInvCmp hCanEtaCmp) hIdGA
      hCanEtaR
  have hAlphaRefl : CalibratedAffineComparisonGermEq (opToCalibratedAffine O_A) (opToCalibratedAffine Q_gA)
      h_alpha h_alpha :=
    (h57rec.2.2.2 Λ ι (Fin n_gA) _ _ hCA hCQgA).1 h_alpha hAlphaCmp
  have hAlphaRt1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O_A) (opToCalibratedAffine O_A)
      (h4CompAffHom (opToCalibratedAffine Q_gA) h_alpha h_alphaInv)
      (idCalibratedAffineHom (opToCalibratedAffine O_A)) :=
    (h57rec.2.2.1 Λ ι ι _ _ hCA hCA g_read g_read hRecR hRecR).2.2 _ _
      (hh4affcomp Λ ι (Fin n_gA) ι _ _ _ h_alpha h_alphaInv hCA hCQgA hCA hAlphaCmp hAlphaInvCmp) hIdA
      hAlphaL
  have hAlphaRt2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_gA) (opToCalibratedAffine Q_gA)
      (h4CompAffHom (opToCalibratedAffine O_A) h_alphaInv h_alpha)
      (idCalibratedAffineHom (opToCalibratedAffine Q_gA)) :=
    (h57rec.2.2.1 Λ (Fin n_gA) (Fin n_gA) _ _ hCQgA hCQgA g_A g_A hRecQgA hRecQgA).2.2 _ _
      (hh4affcomp Λ (Fin n_gA) ι (Fin n_gA) _ _ _ h_alphaInv h_alpha hCQgA hCA hCQgA hAlphaInvCmp hAlphaCmp) hIdGA
      hAlphaR
  -- Lift β_{O_A}, Can(η_A), and α_A via T_h_4c2c_fixed_mark_root_chart_selected_counit_v1
  have hLiftBeta := hh4root Λ ι (Fin n_read) α (Fin n_read) O_A Q_read
    1 (fun _ => 1) id id h_beta h_betaInv
    hOA hQread zero_lt_one rfl rfl rfl (hasFDerivAt_id (0 : Point))
    hBetaCmp hBetaInvCmp
    (j6_comp_id_germ hBetaBase hBetaInvBase) (j6_comp_id_germ hBetaInvBase hBetaBase)
    x_s (fun _ => (0 : MPt)) Cs A_read hCs.1 hSkyRead.1 hCs.2.1 hSkyRead.2.1
    hCs.2.2.1 hSkyRead.2.2.1 hCs.2.2.2 hSkyRead.2.2.2
  have hLiftCanEta := hh4root Λ (Fin n_read) (Fin n_gA) (Fin n_read) (Fin n_gA) Q_read Q_gA
    1 (fun _ => 1) id id h_CanEta h_CanEtaInv
    hQread hQgA zero_lt_one rfl rfl rfl (hasFDerivAt_id (0 : Point))
    hCanEtaCmp hCanEtaInvCmp hCanEtaL hCanEtaR
    (fun _ => (0 : MPt)) (fun _ => (0 : MPt)) A_read A_gA
    hSkyRead.1 hSkyGA.1 hSkyRead.2.1 hSkyGA.2.1
    hSkyRead.2.2.1 hSkyGA.2.2.1 hSkyRead.2.2.2 hSkyGA.2.2.2
  have hLiftAlpha := hh4root Λ ι (Fin n_gA) α (Fin n_gA) O_A Q_gA
    1 (fun _ => 1) id id h_alpha h_alphaInv
    hOA hQgA zero_lt_one rfl rfl rfl (hasFDerivAt_id (0 : Point))
    hAlphaCmp hAlphaInvCmp hAlphaL hAlphaR
    x_s (fun _ => (0 : MPt)) Cs A_gA hCs.1 hSkyGA.1 hCs.2.1 hSkyGA.2.1
    hCs.2.2.1 hSkyGA.2.2.1 hCs.2.2.2 hSkyGA.2.2.2
  exact ⟨g_read, hOutA, hRecsCheck.1, hRecsCheck.2, η_A, hηVia,
    κ_read, hfinR, n_read, S_read, C_read, Q_read, h_read_to, h_read_from,
    κ_gA, hfinA, n_gA, S_gA, C_gA, Q_gA, h_gA_to, h_gA_from,
    h_beta, h_betaInv, h_CanEta, h_CanEtaInv, h_alpha, h_alphaInv,
    hCanRead, hCanGA, hBetaCmp, hBetaBase, hBetaInvCmp, hBetaInvBase, hBetaRt1, hBetaRt2,
    hCanEtaCmp, hCanEtaBase, hCanEtaInvCmp, hCanEtaL, hCanEtaR, hCanEtaRt1, hCanEtaRt2,
    hAlphaCmp, hAlphaBase, hAlphaInvCmp, hAlphaL, hAlphaR, hAlphaRefl, hAlphaRt1, hAlphaRt2,
    A_read, A_gA, hSkyRead, hSkyGA, hLiftBeta, hLiftCanEta, hLiftAlpha⟩


/-! ### Part 5b: Lorentz Duality Naturality -/

private theorem j6_part5b_duality_nat
    (hj7 : T_j_7_lorentz_antilinear_duality_v1)
    (Λ : ℂ) {ι κ : Type} (comp : OpPhysicalComparison ι κ) :
    J6LorentzDualityNaturality Λ comp := by
  have hEqMat : ∀ g : FullSpinGroup.Spin, i3FullSpinMatrix g = j7FullSpinMatrix g := fun _ => rfl
  have hEqCov : ∀ c : ℂ, i3InfinityCov c = j7InfinityCov c := fun _ => rfl
  have hEqContra : ∀ c : ℂ, i3InfinityContra c = j7InfinityContra c := fun _ => rfl
  have hEqCovJet : ∀ (M : ℕ) (c : Amplitude.JetAlgebra M),
      i3InfinityCovOver (Amplitude.JetAlgebra M) c = j7InfinityCov c := fun _ _ => rfl
  have hEqContraJet : ∀ (M : ℕ) (c : Amplitude.JetAlgebra M),
      i3InfinityContraOver (Amplitude.JetAlgebra M) c = j7InfinityContra c := fun _ _ => rfl
  refine ⟨hj7.1.1, hj7.1.2.1, rfl, ?_, ?_, ?_, ?_, hj7.2.2.2.1.1,
    fun X => (hj7.2.2.2.1.2.2.1 X).2.1, ?_, ?_⟩
  · simpa [j3InducedLTMatrix, hEqMat] using (hj7.2.1.1 comp.spin).2.2.1
  · intro Z
    have hInv : (j7FullSpinMatrix (spinConj comp.spin))⁻¹ =
        j7FullSpinMatrix (spinConj comp.spin)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [← hj7.2.1.2.2.1, mul_inv_cancel, hj7.2.1.2.1]
    simpa [j3InducedLTMatrix, hEqMat, hInv] using (hj7.2.1.1 comp.spin).2.2.2 Z
  · intro hReal
    simpa [j3InducedLTMatrix, hEqMat] using hj7.2.1.2.2.2.1 comp.spin hReal
  · intro Z
    simpa [hEqMat] using hj7.2.1.2.2.2.2.2.2 Z
  · simpa [hEqCov, hEqContra] using (hj7.2.2.2.1.2.2.2.1 (Λ / 6)).1
  · intro M
    simpa [hEqCovJet, hEqContraJet] using
      (hj7.2.2.2.2.1.2.2.1 M ((Λ / 6 : ℂ) • Amplitude.parameter M)).1


/-! ### Main Theorem Assembly: Strictly 1 Public Declaration Matching Exact `--uses` Binder Order -/

/-- Solution proof of **Theorem J.6** (`T_j_6_simultaneous_diagram_comparisons_v1`). -/
theorem S_j_6_simultaneous_diagram_comparisons_v1_v1
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj6b : T_j_6b_curved_lt_naturality_and_lorentz_ode_v1)
    (hj6c : T_j_6c_lorentz_ruling_swap_witness_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj5 : T_j_5_source_obstruction_six_modes_v1)
    (hj7 : T_j_7_lorentz_antilinear_duality_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h41inv : T_4_1_record_fixed_mark_invariant)
    (h41uniq : T_4_1_marked_isometry_uniqueness)
    (h5sym : T_5_symbol_correction)
    (h57rec : T_5_7_affine_recognition_v1)
    (hf1 : T_f_1_local_model_v1)
    (hg5a : T_g_5a_physical_op_descent_v1)
    (hg5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hh4affcomp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hh4root : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1)
    (hh4comp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    (hh4faith : T_h_4c2c_rooted_faithfulness_v1)
    (hh4real : T_h_4c2d_real_structure_transport_v1) :
    T_j_6_simultaneous_diagram_comparisons_v1 := by
  refine ⟨?_, hj6a.1, ?_, ?_, ?_⟩
  -- Part 1: Exact actual operator/module comparison composition & coherence
  · exact ⟨j6_part1a hf1 hh4comp, j6_part1b hh4comp, j6_part1c hf1 hg5a⟩
  -- Part 3: Naturality, moving-frame bundle naturality, normalized 2-iso shadow, sky-covering counit uniqueness, central Spin
  · refine ⟨hj6b.1.1, hj6b.1.2, ⟨?_, ?_, ?_⟩⟩
    · intro ι κ O₁ O₂ c₁ c₂ P hIso
      have h := hj2.2.2.2.2.2.1.1 ι κ O₁ O₂ c₁ c₂ P hIso
      exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · intro Lam ι κ α β _ _ O₁ O₂ rho E phi psi c₁ c₂ P P' rs rt Cs Ct₁ hO₁ hO₂ hRoot hIso₁ hIso₂
      exact hh4faith.2.1 Cs Ct₁ hO₁ hO₂ hRoot hIso₁ hIso₂
    · have h7a := hj2.2.2.2.2.2.2.1
      have h7b := hj2.2.2.2.2.2.2.2
      refine ⟨h7a.1, h7a.2.1, h7a.2.2.1, h7a.2.2.2.1, ?_, ?_⟩
      · intro k a b
        rw [h7a.1]
        ext v
        simp only [Set.mem_image, SetLike.mem_coe, Matrix.toLin'_apply, Matrix.neg_mulVec,
          Matrix.one_mulVec]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact Submodule.neg_mem _ hx
        · intro hv
          exact ⟨-v, Submodule.neg_mem _ hv, neg_neg v⟩
      · intro Λ ι _ O rho E phi psi hO hArr
        rcases h7b Λ ι O rho E phi psi hO hArr with ⟨n, R, ref, h7bp⟩
        exact ⟨n, R, ref, h7bp.1, h7bp.2.1, h7bp.2.2.1, h7bp.2.2.2.1,
          h7bp.2.2.2.2.2.1, h7bp.2.2.2.2.2.2.2⟩
  -- Part 4: Source-side simultaneous comparison α_A = Can(η_A) ∘ β_{𝒮_op A} & pre-admission trial
  · refine ⟨⟨hj5.1.2.2.2.2.2, hj5.2.1.2, j6_part4a_square_zero h5sym, ?_⟩, ?_⟩
    · intro k P a E N p hStage
      have hSt := hj5.2.2 P a E N p hStage
      rcases hSt.1 with ⟨r_pt, hrp⟩
      rcases hSt.2.2 with ⟨R_rad, hRp⟩
      exact ⟨⟨r_pt, hrp.1, hrp.2.1⟩, R_rad, hRp.1, fun m => (hRp.2.1 m).2, hRp.2.2.1, hRp.2.2.2⟩
    · intro Λ ι α _ O_A x_s rs Cs g_A hOA hCs hgA hMatch
      exact j6_part4b_source_alpha hj6a hi3b h41inv h41uniq h57rec hh4affcomp hh4root
        hOA hCs hgA hMatch
  -- Part 5: Typed coupled Lorentz compatibility (J.7 + G.5 + H.4 + curved 𝒯_{LT,ray})
  · refine ⟨hj6b.2, ⟨j6_part5b_duality_nat hj7, hj7.2.2.2.2.2.2.2.2.1, ?_⟩, ?_⟩
    · intro Λ ι O hO g hRec
      have h5 := hg5d.2.1.2.2.1 Λ ι O hO g hRec
      exact h5.2.2.1.trans h5.2.2.2.1
    · refine ⟨?_, hg5d.2.2.2.1.2, hj6c⟩
      intro ι κ O₁ O₂ i ci j cj U1 U1c U2 U2c W1 W1c W2 W2c ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv
        J1 J1_c k kInv k_c k_cInv Z1 U_c V j1 j1_c F FInv F_c F_cInv
        hM1 hM2 hL1 hL1c hL2 hL2c hmJ1c hmk hJ1 hJ1c hk hkInv hkcInv
        hZ1 hUc hV hsq1 hkc_rt hk_rt hs1 hs1c hsF hsFinv hsFc hsFcinv hmsq1 hFc_rt hF_rt
      have hOp := hh4real.2.1.1 U1 U1c U2 ΦJ1 ΦJ1c Φk ΦkInv J1 J1_c k kInv k_c k_cInv Z1 U_c V
        hmJ1c hmk hJ1 hJ1c hk hkInv hZ1 hUc hV hsq1 hkc_rt hk_rt
      have hMod := hh4real.2.2.1 O₁ O₂ i ci j cj U1 U1c U2 U2c W1 W1c W2 W2c
        ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv J1 J1_c k kInv k_c k_cInv Z1 U_c V j1 j1_c F FInv F_c F_cInv
        hM1 hM2 hL1 hL1c hL2 hL2c hJ1 hJ1c hk hkInv hkcInv hZ1 hUc hV
        hs1 hs1c hsF hsFinv hsFc hsFcinv hmsq1 hFc_rt hF_rt
      exact ⟨hOp.1, hOp.2, hMod.1, hMod.2.1, hMod.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
