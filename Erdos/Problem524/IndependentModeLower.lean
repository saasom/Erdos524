module

public import Erdos.Problem524.FiniteSmallBall

/-!
# Erdos/Problem524/IndependentModeLower.lean
-/

@[expose] public section

namespace Erdos.Problem524

open MeasureTheory ProbabilityTheory Matrix Set WithLp Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Synthesis in the covariance eigenbasis, including zero modes. -/
noncomputable def spectralSample {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : ι → ℝ) :
    EuclideanSpace ℝ ι :=
  hS.1.eigenvectorBasis.repr.symm (toLp 2 fun i => Real.sqrt (hS.1.eigenvalues i) * x i)

theorem spectralSample_energy {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : ι → ℝ) :
    ‖spectralSample hS x‖ ^ 2 = ∑ i, hS.1.eigenvalues i * x i ^ 2 := by
  simp [spectralSample, EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (hS.eigenvalues_nonneg _)]

/-- The PSD Gaussian law is the image of independent standard real normals
under spectral synthesis. -/
theorem spectralSample_preserving {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    MeasurePreserving (spectralSample hS) (Measure.pi fun _ => gaussianReal 0 1)
      (multivariateGaussian 0 S) := by
  let U : Matrix ι ι ℝ := hS.1.eigenvectorUnitary
  let d := fun i => Real.sqrt (hS.1.eigenvalues i)
  let C := U * diagonal d
  have hC : C * Cᴴ = S := by
    have hd : diagonal d * (diagonal d)ᴴ = diagonal (RCLike.ofReal ∘ hS.1.eigenvalues) := by
      simp [d, Real.mul_self_sqrt (hS.eigenvalues_nonneg _)]
    calc
      _ = U * (diagonal d * (diagonal d)ᴴ) * Uᴴ := by simp only [C, conjTranspose_mul, mul_assoc]
      _ = S := by rw [hd]; exact hS.1.spectral_theorem.symm
  have h := Erdos.Problem1144.candidate_measurePreserving_pi_gaussian_linear C
  rw [hC] at h
  convert h using 1
  funext x
  rw [spectralSample, ← OrthonormalBasis.sum_repr_symm]
  ext i
  simp only [ofLp_sum, ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro j _
  simp only [C, U, d, mul_diagonal, Matrix.IsHermitian.eigenvectorUnitary_apply]
  ring

/-- A lower box on one block and an arbitrary event on the remaining
coordinates factor exactly. Either block may be empty. -/
theorem gaussian_box_tail {I J : Type*} [Fintype I] [Fintype J]
    (r : I → ℝ) (T : Set (J → ℝ)) (hT : MeasurableSet T) :
    (Measure.pi fun _ : I ⊕ J => gaussianReal 0 1)
      {x | (∀ i, x (.inl i) ∈ Icc (-r i) (r i)) ∧ (fun j => x (.inr j)) ∈ T} =
      (∏ i, gaussianReal 0 1 (Icc (-r i) (r i))) *
        (Measure.pi fun _ : J => gaussianReal 0 1) T := by
  let B := univ.pi fun i => Icc (-r i) (r i)
  have hm := measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => gaussianReal 0 1)
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  convert hm.measure_preimage (hB.prod hT).nullMeasurableSet using 1
  · congr 1
    ext x
    change ((∀ i, _) ∧ _) ↔ ((fun i => x (.inl i)) ∈ B ∧ _)
    simp only [B, Set.mem_pi, Set.mem_univ, forall_const]
    rfl
  · rw [Measure.prod_prod, Measure.pi_pi]


/-- A pointwise test with an energy bound under a PSD law inherits the
eigenvalue Chernoff bound. For a grid box use `grid_energy_le` on its
quadrature-weighted coordinates. -/
theorem spectral_event_upper {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {A : Set (EuclideanSpace ℝ ι)} (hm : MeasurableSet A) {s b : ℝ} (hs : 0 ≤ s)
    (hA : ∀ y ∈ A, ‖y‖ ^ 2 ≤ b) :
    Real.exp (-s * b) * (multivariateGaussian 0 S).real A ≤
      ∏ i, (Real.sqrt (1 + 2 * (s * hS.1.eigenvalues i)))⁻¹ := by
  unfold Measure.real
  rw [← (spectralSample_preserving hS).measure_preimage hm.nullMeasurableSet]
  apply gaussian_energy_laplace _ hS.eigenvalues_nonneg _ hs
  intro x hx
  rw [← spectralSample_energy hS]
  exact hA _ hx

omit [DecidableEq ι] in
/-- Markov at a positive tail budget costs at most one half when the sum
of tail eigenvalues is at most half that budget. -/
theorem gaussian_tail_half (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) {b : ℝ} (hb : 0 < b)
    (htrace : ∑ i, v i ≤ b / 2) :
    1/2 ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real
      {x | ∑ i, v i * x i ^ 2 ≤ b} := by
  let μ := Measure.pi fun _ : ι => gaussianReal 0 1
  let Q := fun x : ι → ℝ => ∑ i, v i * x i ^ 2
  have hsq : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) :=
    IsGaussian.memLp_two_id.integrable_sq
  have hμ (i : ι) : Integrable (fun x : ι → ℝ => v i * x i ^ 2) μ :=
    (integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x ^ 2) hsq).const_mul _
  have h1 : ∫ x : ℝ, x^2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_eq_integral (μ := gaussianReal 0 1) (X := id) measurable_id.aemeasurable
    simpa using h.symm
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := Q)
    (ae_of_all _ fun x => sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _))
    (integrable_finsetSum _ fun i _ => hμ i) b
  have hE : ∫ x, Q x ∂μ = ∑ i, v i := by
    dsimp only [Q]
    rw [integral_finsetSum _ fun i _ => hμ i]
    apply sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x ^ 2) hsq.1, h1, mul_one]
  have hl : μ.real {x | b ≤ Q x} ≤ 1/2 := by
    rw [hE] at hm
    nlinarith [htrace]
  have hc : MeasurableSet {x | b ≤ Q x} := measurableSet_le measurable_const
    (by dsimp [Q]; fun_prop)
  have hsub : {x | b ≤ Q x}ᶜ ⊆ {x | Q x ≤ b} :=
    fun x hx => (lt_of_not_ge (show ¬ b ≤ Q x from hx)).le
  have h := measureReal_mono (μ := μ) hsub
  rw [measureReal_compl hc, probReal_univ] at h
  change 1/2 ≤ μ.real {x | Q x ≤ b}
  linarith

/-- Lower bound in spectral coordinates for an ellipsoid, combining the
low-mode box with a genuinely independent high-mode energy event. -/
theorem gaussian_energy_lower {I J : Type*} [Fintype I] [Fintype J]
    (v : I ⊕ J → ℝ) (hv : ∀ i, 0 ≤ v i) (r : I → ℝ) {a b : ℝ} (hb : 0 < b)
    (hbox : ∑ i, v (.inl i) * r i ^ 2 ≤ a) (htrace : ∑ j, v (.inr j) ≤ b / 2) :
    (∏ i, (gaussianReal 0 1).real (Icc (-r i) (r i))) / 2 ≤
      (Measure.pi fun _ : I ⊕ J => gaussianReal 0 1).real
        {x | ∑ i, v i * x i ^ 2 ≤ a + b} := by
  let T : Set (J → ℝ) := {x | ∑ j, v (.inr j) * x j ^ 2 ≤ b}
  have ht : MeasurableSet T := measurableSet_le (by fun_prop) measurable_const
  have h := gaussian_box_tail r T ht
  let μ := Measure.pi fun _ : I ⊕ J => gaussianReal 0 1
  have hm : μ.real {x | (∀ i, x (.inl i) ∈ Icc (-r i) (r i)) ∧
      (fun j => x (.inr j)) ∈ T} ≤ μ.real {x | ∑ i, v i * x i ^ 2 ≤ a + b} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    change ∑ i, v i * x i ^ 2 ≤ a + b
    rw [Fintype.sum_sum_type]
    apply add_le_add _ hx.2
    apply le_trans _ hbox
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hv _)
    have hi := abs_le.mpr (hx.1 i)
    simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
  unfold Measure.real at hm ⊢
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_prod] at hm
  apply le_trans _ hm
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  simpa [Measure.real, T, one_div] using
    (gaussian_tail_half (fun j => v (.inr j)) (fun j => hv _) hb htrace)

/-- A PSD Gaussian ball bounded below after splitting its spectral index into
the low and high blocks. -/
theorem spectral_ball_lower {I J : Type*} [Fintype I] [Fintype J]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (e : I ⊕ J ≃ ι) (r : I → ℝ) {a b : ℝ}
    (hb : 0 < b) (hbox : ∑ i, hS.1.eigenvalues (e (.inl i)) * r i ^ 2 ≤ a)
    (htrace : ∑ j, hS.1.eigenvalues (e (.inr j)) ≤ b / 2) :
    (∏ i, (gaussianReal 0 1).real (Icc (-r i) (r i))) / 2 ≤
      (multivariateGaussian 0 S).real {y | ‖y‖ ^ 2 ≤ a + b} := by
  let perm := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hp := measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e
  have hm : MeasurableSet {y : EuclideanSpace ℝ ι | ‖y‖ ^ 2 ≤ a + b} :=
    measurableSet_le (by fun_prop) measurable_const
  unfold Measure.real
  rw [← ((spectralSample_preserving hS).comp hp).measure_preimage hm.nullMeasurableSet]
  have hperm (x : I ⊕ J → ℝ) : ‖spectralSample hS (perm x)‖ ^ 2 =
      ∑ i, hS.1.eigenvalues (e i) * x i ^ 2 := by
    rw [spectralSample_energy, ← e.sum_comp (fun i => hS.1.eigenvalues i * (perm x i)^2)]
    simp [perm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  change _ ≤ ((Measure.pi fun _ : I ⊕ J => gaussianReal 0 1)
    {x | ‖spectralSample hS (perm x)‖ ^ 2 ≤ a + b}).toReal
  simp_rw [hperm]
  exact gaussian_energy_lower _ (fun i => hS.eigenvalues_nonneg (e i)) r hb hbox htrace

end Erdos.Problem524
