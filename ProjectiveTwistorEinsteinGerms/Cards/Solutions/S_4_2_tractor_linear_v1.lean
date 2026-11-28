module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_tractor_linear_v1.trMu_add (u u' : Fin 6 → ℂ) :
    trMu (u + u') = trMu u + trMu u' := rfl

theorem S_4_2_tractor_linear_v1.trMu_smul (a : ℂ) (u : Fin 6 → ℂ) :
    trMu (a • u) = a • trMu u := rfl

theorem S_4_2_tractor_linear_v1.sum_single {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) →ₗ[ℂ] ℂ) (u : ι → ℂ) : f u = ∑ l : ι, u l * f (Pi.single l 1) := by
  rw [f.pi_apply_eq_sum_univ u]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_mul, show (fun j => if l = j then (1 : ℂ) else 0) = Pi.single l 1 from by
    funext j
    simp [Pi.single_apply, eq_comm]]

theorem S_4_2_tractor_linear_v1.chr_add_mu (g : MetricField) (x v μ μ' : Point) :
    christoffelAction g x v (μ + μ') = christoffelAction g x v μ + christoffelAction g x v μ' := by
  funext m
  simp only [christoffelAction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem S_4_2_tractor_linear_v1.chr_smul_mu (g : MetricField) (x v μ : Point) (c : ℂ) :
    christoffelAction g x v (c • μ) = c • christoffelAction g x v μ := by
  funext m
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem S_4_2_tractor_linear_v1.chr_add_v (g : MetricField) (x v v' μ : Point) :
    christoffelAction g x (v + v') μ = christoffelAction g x v μ + christoffelAction g x v' μ := by
  funext m
  simp only [christoffelAction, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem S_4_2_tractor_linear_v1.chr_smul_v (g : MetricField) (x v μ : Point) (c : ℂ) :
    christoffelAction g x (c • v) μ = c • christoffelAction g x v μ := by
  funext m
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem S_4_2_tractor_linear_v1.trVec_add (σ σ' ρ ρ' : ℂ) (μ μ' : Point) :
    trVec (σ + σ') (μ + μ') (ρ + ρ') = trVec σ μ ρ + trVec σ' μ' ρ' := by
  funext l
  simp only [trVec, Pi.add_apply]
  split_ifs <;> rfl

theorem S_4_2_tractor_linear_v1.trVec_smul (a σ ρ : ℂ) (μ : Point) :
    trVec (a * σ) (a • μ) (a * ρ) = a • trVec σ μ ρ := by
  funext l
  simp only [trVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

theorem S_4_2_tractor_linear_v1.frame_add (F : Matrix Index Index ℂ) (u u' : Fin 6 → ℂ) :
    trFrame F (u + u') = trFrame F u + trFrame F u' := by
  simp only [trFrame, S_4_2_tractor_linear_v1.trMu_add, Matrix.mulVec_add, Pi.add_apply]
  exact S_4_2_tractor_linear_v1.trVec_add _ _ _ _ _ _

theorem S_4_2_tractor_linear_v1.frame_smul (F : Matrix Index Index ℂ) (a : ℂ)
    (u : Fin 6 → ℂ) : trFrame F (a • u) = a • trFrame F u := by
  simp only [trFrame, S_4_2_tractor_linear_v1.trMu_smul, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul]
  exact S_4_2_tractor_linear_v1.trVec_smul _ _ _ _

theorem S_4_2_tractor_linear_v1.conn_add_u (Λ : ℂ) (g : MetricField) (x v : Point)
    (u u' : Fin 6 → ℂ) : trConn Λ g x v (u + u') = trConn Λ g x v u + trConn Λ g x v u' := by
  funext l
  simp only [trConn, trVec, Pi.add_apply, S_4_2_tractor_linear_v1.trMu_add,
    S_4_2_tractor_linear_v1.chr_add_mu, metricPair, Matrix.mulVec_add, dotProduct_add,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem S_4_2_tractor_linear_v1.conn_smul_u (Λ : ℂ) (g : MetricField) (x v : Point) (a : ℂ)
    (u : Fin 6 → ℂ) : trConn Λ g x v (a • u) = a • trConn Λ g x v u := by
  funext l
  simp only [trConn, trVec, Pi.add_apply, S_4_2_tractor_linear_v1.trMu_smul,
    S_4_2_tractor_linear_v1.chr_smul_mu, metricPair, Matrix.mulVec_smul, dotProduct_smul,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem S_4_2_tractor_linear_v1.conn_add_v (Λ : ℂ) (g : MetricField) (x v v' : Point)
    (u : Fin 6 → ℂ) : trConn Λ g x (v + v') u = trConn Λ g x v u + trConn Λ g x v' u := by
  funext l
  simp only [trConn, trVec, Pi.add_apply, S_4_2_tractor_linear_v1.chr_add_v, metricPair,
    add_dotProduct, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem S_4_2_tractor_linear_v1.conn_smul_v (Λ : ℂ) (g : MetricField) (x v : Point) (a : ℂ)
    (u : Fin 6 → ℂ) : trConn Λ g x (a • v) u = a • trConn Λ g x v u := by
  funext l
  simp only [trConn, trVec, Pi.add_apply, S_4_2_tractor_linear_v1.chr_smul_v, metricPair,
    smul_dotProduct, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem S_4_2_tractor_linear_v1.form_add_left (m : Matrix Index Index ℂ) (u u' w : Fin 6 → ℂ) :
    trFormAt m (u + u') w = trFormAt m u w + trFormAt m u' w := by
  simp only [trFormAt, metricPair, S_4_2_tractor_linear_v1.trMu_add, add_dotProduct,
    Pi.add_apply]
  ring

theorem S_4_2_tractor_linear_v1.form_smul_left (m : Matrix Index Index ℂ) (a : ℂ)
    (u w : Fin 6 → ℂ) : trFormAt m (a • u) w = a * trFormAt m u w := by
  simp only [trFormAt, metricPair, S_4_2_tractor_linear_v1.trMu_smul, smul_dotProduct,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem S_4_2_tractor_linear_v1.form_add_right (m : Matrix Index Index ℂ) (u u' w : Fin 6 → ℂ) :
    trFormAt m w (u + u') = trFormAt m w u + trFormAt m w u' := by
  simp only [trFormAt, metricPair, S_4_2_tractor_linear_v1.trMu_add, Matrix.mulVec_add,
    dotProduct_add, Pi.add_apply]
  ring

theorem S_4_2_tractor_linear_v1.form_smul_right (m : Matrix Index Index ℂ) (a : ℂ)
    (u w : Fin 6 → ℂ) : trFormAt m w (a • u) = a * trFormAt m w u := by
  simp only [trFormAt, metricPair, S_4_2_tractor_linear_v1.trMu_smul, Matrix.mulVec_smul,
    dotProduct_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `u ↦ trFormAt m w u` as a linear map. -/
def S_4_2_tractor_linear_v1.formR (m : Matrix Index Index ℂ) (w : Fin 6 → ℂ) :
    (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun u := trFormAt m w u
  map_add' u u' := S_4_2_tractor_linear_v1.form_add_right m u u' w
  map_smul' a u := S_4_2_tractor_linear_v1.form_smul_right m a u w

/-- `u ↦ trFormAt m u w` as a linear map. -/
def S_4_2_tractor_linear_v1.formL (m : Matrix Index Index ℂ) (w : Fin 6 → ℂ) :
    (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun u := trFormAt m u w
  map_add' u u' := S_4_2_tractor_linear_v1.form_add_left m u u' w
  map_smul' a u := S_4_2_tractor_linear_v1.form_smul_left m a u w

/-- `u ↦ trFrame F u l` as a linear map. -/
def S_4_2_tractor_linear_v1.frameL (F : Matrix Index Index ℂ) (l : Fin 6) :
    (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun u := trFrame F u l
  map_add' u u' := by
    change trFrame F (u + u') l = trFrame F u l + trFrame F u' l
    rw [S_4_2_tractor_linear_v1.frame_add]
    rfl
  map_smul' a u := by
    change trFrame F (a • u) l = a • trFrame F u l
    rw [S_4_2_tractor_linear_v1.frame_smul]
    rfl

/-- `u ↦ trConn Λ g x v u l` as a linear map. -/
def S_4_2_tractor_linear_v1.connU (Λ : ℂ) (g : MetricField) (x v : Point) (l : Fin 6) :
    (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun u := trConn Λ g x v u l
  map_add' u u' := by
    change trConn Λ g x v (u + u') l = trConn Λ g x v u l + trConn Λ g x v u' l
    rw [S_4_2_tractor_linear_v1.conn_add_u]
    rfl
  map_smul' a u := by
    change trConn Λ g x v (a • u) l = a • trConn Λ g x v u l
    rw [S_4_2_tractor_linear_v1.conn_smul_u]
    rfl

/-- `v ↦ trConn Λ g x v u l` as a linear map. -/
def S_4_2_tractor_linear_v1.connV (Λ : ℂ) (g : MetricField) (x : Point) (u : Fin 6 → ℂ)
    (l : Fin 6) : Point →ₗ[ℂ] ℂ where
  toFun v := trConn Λ g x v u l
  map_add' v v' := by
    change trConn Λ g x (v + v') u l = trConn Λ g x v u l + trConn Λ g x v' u l
    rw [S_4_2_tractor_linear_v1.conn_add_v]
    rfl
  map_smul' a v := by
    change trConn Λ g x (a • v) u l = a • trConn Λ g x v u l
    rw [S_4_2_tractor_linear_v1.conn_smul_v]
    rfl

theorem S_4_2_tractor_linear_v1.bundle (m : Matrix Index Index ℂ) (u u' : Fin 6 → ℂ) :
    bundleForm (trFormMatAt m) u u' = trFormAt m u u' := by
  have hL := S_4_2_tractor_linear_v1.sum_single (S_4_2_tractor_linear_v1.formL m u') u
  change trFormAt m u u' = ∑ l : Fin 6, u l * trFormAt m (Pi.single l 1) u' at hL
  rw [hL]
  unfold bundleForm
  simp only [dotProduct, Matrix.mulVec, trFormMatAt, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hR := S_4_2_tractor_linear_v1.sum_single
    (S_4_2_tractor_linear_v1.formR m (Pi.single l 1)) u'
  change trFormAt m (Pi.single l 1) u' =
    ∑ l' : Fin 6, u' l' * trFormAt m (Pi.single l 1) (Pi.single l' 1) at hR
  rw [hR]
  exact Finset.sum_congr rfl fun l' _ => mul_comm _ _

theorem S_4_2_tractor_linear_v1 : T_4_2_tractor_linear := by
  unfold T_4_2_tractor_linear
  refine ⟨fun m u u' w a => ⟨S_4_2_tractor_linear_v1.form_add_left m u u' w,
      S_4_2_tractor_linear_v1.form_smul_left m a u w,
      S_4_2_tractor_linear_v1.form_add_right m u u' w,
      S_4_2_tractor_linear_v1.form_smul_right m a u w⟩,
    S_4_2_tractor_linear_v1.bundle, ?_,
    fun Λ g x v v' u u' a => ⟨S_4_2_tractor_linear_v1.conn_add_u Λ g x v u u',
      S_4_2_tractor_linear_v1.conn_smul_u Λ g x v a u,
      S_4_2_tractor_linear_v1.conn_add_v Λ g x v v' u,
      S_4_2_tractor_linear_v1.conn_smul_v Λ g x v a u⟩, ?_, ?_⟩
  · intro F u
    funext l
    have h := S_4_2_tractor_linear_v1.sum_single (S_4_2_tractor_linear_v1.frameL F l) u
    change trFrame F u l = ∑ l' : Fin 6, u l' * trFrame F (Pi.single l' 1) l at h
    rw [h]
    simp only [Matrix.mulVec, dotProduct, trFrameMat, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l' _ => mul_comm _ _
  · intro Λ g x v u l
    have h := S_4_2_tractor_linear_v1.sum_single (S_4_2_tractor_linear_v1.connU Λ g x v l) u
    change trConn Λ g x v u l = ∑ k : Fin 6, u k * trConn Λ g x v (Pi.single k 1) l at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro Λ g y v l k
    have h := S_4_2_tractor_linear_v1.sum_single
      (S_4_2_tractor_linear_v1.connV Λ g y (Pi.single k 1) l) v
    change trConn Λ g y v (Pi.single k 1) l =
      ∑ a : Index, v a * trConn Λ g y (Pi.single a 1) (Pi.single k 1) l at h
    rw [h]
    simp only [trConnCLM, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end ProjectiveTwistorEinsteinGerms.Cards
