module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5a_physical_liouville_elimination_v1

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped BigOperators Topology

private theorem h5LiouvilleBracketDirection (f g : F1PhasePt → ℂ) (q : F1PhasePt) :
    fderiv ℂ g q ((fun i => f1DP i f q), fun i => -f1DY i f q) = f1Poisson f g q := by
  have hbasis :
      ((fun i => f1DP i f q), fun i => -f1DY i f q) =
        (∑ i : Fin 3, f1DP i f q • (Pi.single i (1 : ℂ), (0 : F1Coord))) +
        (∑ i : Fin 3, (-f1DY i f q) • ((0 : F1Coord), Pi.single i (1 : ℂ))) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hbasis, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, f1Poisson, ← Finset.sum_add_distrib, f1DY, f1DP]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem S_g_5a_physical_liouville_elimination_v1_v1
    (hF1 : T_f_1_local_model_v1) : T_g_5a_physical_liouville_elimination_v1 := by
  intro W Φ Q D hWo hWc hD hQ hPrincipal hLiouville hComm
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, hF, _⟩
  have hlower : ∀ (d : ℤ), d < 0 → f1InFiltration d W D → f1InFiltration (d - 1) W D := by
    intro d hd hDfil
    let f := f1Principal d D
    let r := (-1 - d).toNat
    have hdegree : -1 - (r : ℤ) = d := by
      dsimp [r]
      omega
    have hpiece : f1Piece (f1ToDrop (-1) D) r = f := by
      funext x
      simp only [f1Piece, f1ToDrop, f, f1Principal, hdegree]
    have hfA : AnalyticOnNhd ℂ f W := hpiece ▸ (hD.2.2.2.1 r).1
    have hfH : f1IsHomog d W f := by
      rw [← hdegree, ← hpiece]
      exact (hD.2.2.2.1 r).2
    intro e he q hq
    by_cases hde : d < e
    · exact hDfil e hde q hq
    · have heq : e = d := by omega
      subst e
      let v : F1PhasePt := ((fun i => f1DP i f q), fun i => -f1DY i f q)
      have hX : ∀ a : Fin 3, fderiv ℂ (fun z => (Φ z).1 a) q v = 0 := by
        intro a
        have hle : d ≤ -1 := by omega
        have h1 := hF.1 W hWo d (-1) 0 0 hle le_rfl D (Q a) hDfil (hQ a).1
        have h2 := hF.1 W hWo 0 0 d (-1) le_rfl hle (Q a) D (hQ a).1 hDfil
        have hC := hComm a (d - 1) q hq
        change f1ZProd (-1) 0 D (Q a) (d - 1) q.1 q.2 -
            f1ZProd 0 (-1) (Q a) D (d - 1) q.1 q.2 = 0 at hC
        rw [h1 (d - 1) q hq, h2 (d - 1) q hq] at hC
        have hbr := (hF.2.2.1 W d 0 D (Q a)).2 q hq
        change f1ZProd d 0 D (Q a) (d + 0 - 1) q.1 q.2 -
            f1ZProd 0 d (Q a) D (d + 0 - 1) q.1 q.2 =
              f1Poisson f (f1Principal 0 (Q a)) q at hbr
        have hfzero : f1Poisson f (f1Principal 0 (Q a)) q = 0 :=
          hbr.symm.trans (by simpa only [add_zero] using hC)
        have hev : f1Principal 0 (Q a) =ᶠ[𝓝 q] fun z => (Φ z).1 a :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hWo.mem_nhds hq, fun z hz => hPrincipal a z hz⟩
        rw [← hev.fderiv_eq]
        exact (h5LiouvilleBracketDirection f (f1Principal 0 (Q a)) q).trans hfzero
      have hLi : 0 = ∑ i : Fin 3, q.2 i * f1DP i f q := calc
        0 = ∑ a : Fin 3, (Φ q).2 a * fderiv ℂ (fun z => (Φ z).1 a) q v := by simp [hX]
        _ = _ := hLiouville q hq v
      have hEuler := hF.2.2.2.1 d W hWc f hfA hfH q hq
      have hzero : (d : ℂ) * f q = 0 := hEuler.symm.trans hLi.symm
      exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast ne_of_lt hd)
  have hFilt : ∀ n : ℕ, f1InFiltration (-1 - (n : ℤ)) W D := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, sub_zero] using hD.1
    | succ n ih =>
      have hn : -1 - (n : ℤ) < 0 := by omega
      have hnext := hlower (-1 - (n : ℤ)) hn ih
      have heq : -1 - ((n + 1 : ℕ) : ℤ) = -1 - (n : ℤ) - 1 := by omega
      simpa only [heq] using hnext
  intro e q hq
  change D e q.1 q.2 = 0
  have he : -1 - ((-e).toNat : ℤ) < e := by omega
  exact hFilt (-e).toNat e he q hq

end ProjectiveTwistorEinsteinGerms.Cards

end
