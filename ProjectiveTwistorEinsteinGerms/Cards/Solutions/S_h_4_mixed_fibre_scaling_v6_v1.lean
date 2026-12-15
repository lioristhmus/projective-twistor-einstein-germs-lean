module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_fibre_scaling_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_germ_ratio_cocycle_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fibre_glue_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma moduleGen (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGen⟩ := hB.2.2.2.2
  exact hGen _ (coneOpen hV) (coneStable V)


theorem S_h_4_mixed_fibre_scaling_v6_v1
    (cocycle : T_h_3_germ_ratio_cocycle_v5)
    (glue : T_h_3_fibre_glue_v5)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4_mixed_fibre_scaling_v6 := by
  classical
  intro D ι α _ _ O p Z label N A q J Y x U quant loc three win cov cont move raw symb c solves o
  have choice (i j : α) (z : F1QuadricPt) :
      ∃ Q, z ∈ U i ∩ U j →
        H3FibreGermRatioV5 Y x (label i) (label j) (A i) (A j) (q i z) Q (J i j) ∧
        ∀ R, IsOpen R → q j z ∈ R → ∀ v, opModIsAnalytic 0 (h1SymbolCone R) v →
          opModPrincipal 0 (Q v) (q i z 0,q i z 1) 1 =
            opModPrincipal 0 v (q j z 0,q j z 1) 1 * J i j (q i z) := by
    by_cases h : z ∈ U i ∩ U j
    · obtain ⟨Q,law⟩ := raw i j z h
      exact ⟨Q,fun _ => law⟩
    · exact ⟨id,fun hz => (h hz).elim⟩
  choose Q hQ using choice
  refine glue Y x Z o label A q Q J (fun i => (win i).2) cov cont
    (fun i j z hz => (hQ i j z hz).1) ?_
  intro i j k z hz
  have ij := hz.1
  have jk : z ∈ U j ∩ U k := ⟨ij.2,hz.2⟩
  have ik : z ∈ U i ∩ U k := ⟨ij.1,hz.2⟩
  have e := move i j z ij
  have g := (hQ j k z jk).1
  have pp : opModPrincipal 0 (Q i j z (Q j k z opModGen0)) (q i z 0,q i z 1) 1 =
      J i k (q i z) := by
    obtain ⟨X,T,oX,qX,_,oT,_,_,_,_,ana,_⟩ :=
      g.2.2.2.2 univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
    have a := ana 0 _ (moduleGen base oT)
    exact ((hQ i j z ij).2 X oX qX _ a).trans
      ((congrArg (· * J i j (q i z)) g.2.2.1).trans ((mul_comm _ _).trans (symb i j k z hz)))
  have eq : h3FibreMoveV5 Y (label j) (label k) (h3FibreMoveV5 Y (label i) (label j) (q i z)) =
      h3FibreMoveV5 Y (label i) (label k) (q i z) := by
    rw [e,move j k z jk,move i k z ik]
  have g' : H3FibreGermRatioV5 Y x (label j) (label k) (A j) (A k)
      (h3FibreMoveV5 Y (label i) (label j) (q i z)) (Q j k z) (J j k) := by rw [e]; exact g
  have prod := cocycle O p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ quant loc (three _ _ _)
    (win i).1 (win j).1 (win k).1 eq (hQ i j z ij).1 g' (hQ i k z ik).1 pp
  change h3FibreRatioV5 Y x _ _ _ _ _ _ *
      h3FibreRatioV5 Y x _ _ _ _ _ (h3FibreMoveV5 Y (label i) (label j) (q i z)) = _ at prod
  rw [e] at prod
  exact prod

end ProjectiveTwistorEinsteinGerms.Cards
end
