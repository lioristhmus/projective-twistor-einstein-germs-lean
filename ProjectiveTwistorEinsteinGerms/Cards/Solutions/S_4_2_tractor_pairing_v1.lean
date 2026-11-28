module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_pairing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_form_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_bundle_form_fderiv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_2_tractor_pairing_v1.form_diff (g : MetricField) (x : Point) (u u' : Fin 6 → ℂ)
    (hg : ∀ p q, DifferentiableAt ℂ (fun y => g y p q) x) :
    DifferentiableAt ℂ (fun y => trFormAt (g y) u u') x := by
  simp only [trFormAt, metricPair, dotProduct, Matrix.mulVec]
  exact (DifferentiableAt.fun_sum fun p _ => (DifferentiableAt.fun_sum fun q _ =>
    (hg p q).mul_const (trMu u' q)).const_mul (trMu u p)).const_add _

theorem S_4_2_tractor_pairing_v1 (hL : T_4_2_tractor_linear) (hP : T_4_tractor_form_parallel)
    (hB : T_4_bundle_form_fderiv) : T_4_2_tractor_pairing := by
  unfold T_4_2_tractor_pairing
  intro Λ g f a b t hdet hsym hg hf ha hb
  obtain ⟨hlin, hbf, -⟩ := hL
  have hP' := hP
  unfold T_4_tractor_form_parallel at hP'
  have hB' := hB
  unfold T_4_bundle_form_fderiv at hB'
  have hFd : ∀ u u' : Fin 6 → ℂ, DifferentiableAt ℂ (fun y => trFormAt (g y) u u') (f t) :=
    fun u u' => S_4_2_tractor_pairing_v1.form_diff g (f t) u u' hg
  have hMd : ∀ i j, DifferentiableAt ℂ (fun s => trFormMatAt (g (f s)) i j) t :=
    fun i j => (hFd (Pi.single i 1) (Pi.single j 1)).comp t hf
  obtain ⟨hdiff, hfd⟩ := hB' ℂ (fun s => trFormMatAt (g (f s))) a b t hMd ha.differentiableAt
    hb.differentiableAt
  obtain ⟨-, hfd0⟩ := hB' ℂ (fun s => trFormMatAt (g (f s))) (fun _ => a t) (fun _ => b t) t
    hMd (differentiableAt_const _) (differentiableAt_const _)
  have hnegL : ∀ (m : Matrix Index Index ℂ) (x w : Fin 6 → ℂ),
      trFormAt m (-x) w = -trFormAt m x w := by
    intro m x w
    rw [← neg_one_smul ℂ x, (hlin m x 0 w (-1)).2.1]
    ring
  have hnegR : ∀ (m : Matrix Index Index ℂ) (x w : Fin 6 → ℂ),
      trFormAt m w (-x) = -trFormAt m w x := by
    intro m x w
    rw [← neg_one_smul ℂ x, (hlin m x 0 w (-1)).2.2.2]
    ring
  have hfrozen : fderiv ℂ (fun s => bundleForm (trFormMatAt (g (f s))) (a t) (b t)) t 1 =
      trFormAt (g (f t)) (trConn Λ g (f t) (deriv f t) (a t)) (b t) +
        trFormAt (g (f t)) (a t) (trConn Λ g (f t) (deriv f t) (b t)) := by
    have e1 : (fun s => bundleForm (trFormMatAt (g (f s))) (a t) (b t)) =
        (fun y => trFormAt (g y) (a t) (b t)) ∘ f := by
      funext s
      exact hbf _ _ _
    rw [e1, fderiv_comp t (hFd _ _) hf, ContinuousLinearMap.comp_apply,
      fderiv_apply_one_eq_deriv]
    exact hP' Λ g (f t) hdet hsym hg (deriv f t) (a t) (b t)
  have hz1 : bundleForm (trFormMatAt (g (f t))) (fderiv ℂ (fun _ : ℂ => a t) t 1) (b t) = 0 := by
    rw [fderiv_const_apply]
    exact zero_dotProduct _
  have hz2 : bundleForm (trFormMatAt (g (f t))) (a t) (fderiv ℂ (fun _ : ℂ => b t) t 1) = 0 := by
    rw [fderiv_const_apply]
    show a t ⬝ᵥ (trFormMatAt (g (f t))).mulVec 0 = 0
    rw [Matrix.mulVec_zero, dotProduct_zero]
  have hmat := hfd0 1
  rw [hz1, hz2, add_zero, add_zero] at hmat
  have hzero : fderiv ℂ (fun s => bundleForm (trFormMatAt (g (f s))) (a s) (b s)) t 1 = 0 := by
    rw [hfd 1, ← hmat, hfrozen, fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, ha.deriv,
      hb.deriv, hbf, hbf, hnegL, hnegR]
    ring
  have hfun : (fun s => trFormAt (g (f s)) (a s) (b s)) =
      fun s => bundleForm (trFormMatAt (g (f s))) (a s) (b s) :=
    funext fun s => (hbf _ _ _).symm
  rw [hfun]
  have h1 := hdiff.hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, hzero] at h1
  exact h1

end ProjectiveTwistorEinsteinGerms.Cards
