module

public import Erdos.Problem524.ThetaOneAudit
public import Erdos.Problem524.CollisionEllipsoid

/-!
# Erdos/Problem524/CubeCollision.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set WithLp Real

open scoped Function ENNReal

namespace Erdos.Problem524

/-- Standard Gaussian noise in the original coefficient coordinates. -/
noncomputable abbrev gaussianCoeffs (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Rotation of two independent coefficient vectors, on the product space
where the two good events and the collision are tested. -/
theorem measurePreserving_gaussianDifference (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => (p.1 i - p.2 i) / sqrt 2)
      ((gaussianCoeffs n).prod (gaussianCoeffs n)) (gaussianCoeffs n) := by
  let A : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := fun i =>
    Sum.elim (fun j => if j = i then (sqrt 2)⁻¹ else 0)
      (fun j => if j = i then -(sqrt 2)⁻¹ else 0)
  have hg : A * Aᴴ = 1 := by
    ext i j
    simp only [mul_apply, conjTranspose_apply, star_trivial]
    by_cases h : i = j
    · subst j
      simp [A, Fintype.sum_sum_type, ite_mul]
      field_simp
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [A, Fintype.sum_sum_type, ite_mul, h, Ne.symm h]
  have hp := Problem1144.candidate_measurePreserving_pi_gaussian_linear A
  rw [hg, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian] at hp
  have hb : MeasurePreserving (ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ))
      ((gaussianCoeffs n).map (toLp 2)) (gaussianCoeffs n) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hi := MeasurePreserving.symm _
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => gaussianReal 0 1))
  convert (hb.comp hp).comp hi using 1
  funext p i
  change _ = ∑ j, A i j * Sum.elim p.1 p.2 j
  simp [A, Fintype.sum_sum_type, ite_mul]
  ring

/-- Rotate pairs in the same good cell. Only an inclusion is required for
the target event, so this works even when it is given as an existential image. -/
theorem gaussian_same_cell_lower {n : ℕ} {ι : Type*} [Fintype ι]
    (cell : ι → Set (Fin n → ℝ)) (hd : Pairwise (Disjoint on cell))
    (hm : ∀ i, MeasurableSet (cell i)) (T : Set (Fin n → ℝ))
    (hT : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, (fun j => (x j - y j) / sqrt 2) ∈ T) :
    ((gaussianCoeffs n).real (⋃ i, cell i)) ^ 2 ≤
      Fintype.card ι * (gaussianCoeffs n).real T := by
  let μ := gaussianCoeffs n
  let rot := fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i => (p.1 i - p.2 i) / sqrt 2
  have hp := measurePreserving_gaussianDifference n
  have hsub : (⋃ i, cell i ×ˢ cell i) ⊆ rot ⁻¹' T := by
    intro p h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hT i _ hi.1 _ hi.2
  apply (same_cell_product_lower μ cell hd hm).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  change (μ.prod μ) _ ≤ μ T
  exact ((measure_mono hsub).trans (Measure.le_map_apply hp.measurable.aemeasurable T)).trans_eq
    (congrArg (fun ν : Measure (Fin n → ℝ) => ν T) hp.map_eq)

private def unitCube {k : ℕ} (m : Fin k → ℤ) : Set (Fin k → ℝ) :=
  univ.pi fun i => Ico (m i : ℝ) (m i + 1)

private lemma mem_unitCube {k : ℕ} {m : Fin k → ℤ} {x : Fin k → ℝ} :
    x ∈ unitCube m ↔ ∀ i, ⌊x i⌋ = m i := by
  simp [unitCube, Int.floor_eq_iff, Set.mem_Ico]

private lemma measurableSet_unitCube {k : ℕ} (m : Fin k → ℤ) : MeasurableSet (unitCube m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma disjoint_unitCube {k : ℕ} : Pairwise (Disjoint on @unitCube k) := by
  intro m m' h
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h (funext fun i => ((mem_unitCube.mp hx) i).symm.trans (mem_unitCube.mp hy i))

private lemma volume_unitCube {k : ℕ} (m : Fin k → ℤ) : volume (unitCube m) = 1 := by
  simp [unitCube, volume_pi_pi, Real.volume_Ico]

private lemma norm_sub_in_cube {k : ℕ} {m : Fin k → ℤ} {x y : Fin k → ℝ}
    (hx : x ∈ unitCube m) (hy : y ∈ unitCube m) : ‖toLp 2 (x - y)‖ ≤ sqrt k := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      have hh := Int.abs_sub_lt_one_of_floor_eq_floor
        ((mem_unitCube.mp hx i).trans (mem_unitCube.mp hy i).symm)
      change (x i - y i) ^ 2 ≤ 1
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hh.le
    _ = _ := by simp

/-- Collision lower bound for arbitrary good input events and even singular
observation Grams. The conclusion retains both good witnesses. -/
theorem gaussian_cube_collision {n k : ℕ} (Z : Matrix (Fin k) (Fin n) ℝ)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) (hmass : 3 / 4 ≤ (gaussianCoeffs n).real B) :
    1 / (4 * ((3 * sqrt (2 * π * exp 1)) ^ k * sqrt (1 + Z * Zᴴ).det)) ≤
      (gaussianCoeffs n).real {g | ‖Z *ᵥ g‖ ≤ 1 / sqrt 2 ∧
        ∃ x ∈ B, ∃ y ∈ B, g = fun i => (x i - y i) / sqrt 2} := by
  classical
  let μ := gaussianCoeffs n
  let h := posSemidef_self_mul_conjTranspose Z
  let E := {x | ‖ellipsoidCoords h x‖ ≤ 2 * sqrt k}
  let U := {x | ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k}
  let idx := {m : Fin k → ℤ // (unitCube m ∩ E).Nonempty}
  let D := (3 * sqrt (2 * π * exp 1)) ^ k * sqrt (1 + Z * Zᴴ).det
  have hcover : (⋃ m : idx, unitCube m.val) ⊆ U := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, he⟩ := m.property
    have hn := (norm_ellipsoidCoords_le h (x - y)).trans (norm_sub_in_cube hm hy)
    rw [ellipsoidCoords_sub] at hn
    have hh := norm_add_le (ellipsoidCoords h x - ellipsoidCoords h y) (ellipsoidCoords h y)
    rw [sub_add_cancel] at hh
    change ‖ellipsoidCoords h y‖ ≤ 2 * sqrt k at he
    change ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k
    linarith
  have hd : Pairwise (Disjoint on fun m : idx => unitCube m.val) :=
    fun i j hij => disjoint_unitCube (fun he => hij (Subtype.ext he))
  have hcount : (∑' _ : idx, (1 : ℝ≥0∞)) ≤ ENNReal.ofReal D := by
    have hv := (measure_mono hcover).trans (volume_ellipsoidCoords h)
    rwa [measure_iUnion hd (fun m => measurableSet_unitCube m.val),
      show (fun m : idx => volume (unitCube m.val)) = (fun _ => 1) from
        funext fun _ => volume_unitCube _] at hv
  have : Finite idx := Finite.of_not_infinite fun hi => by
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hcount
    exact ENNReal.ofReal_ne_top (top_unique hcount)
  let := Fintype.ofFinite idx
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcard : (Fintype.card idx : ℝ) ≤ D := by
    simpa [tsum_fintype, ENNReal.toReal_ofReal hD] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcount
  let z := fun g => Z *ᵥ g
  have hz : Measurable z := Z.toLin'.continuous_of_finiteDimensional.measurable
  let cell := fun m : idx => B ∩ z ⁻¹' unitCube m.val
  have hcell : Pairwise (Disjoint on cell) := fun i j hij =>
    ((hd hij).preimage z).mono inter_subset_right inter_subset_right
  have hhalf : 1 / 2 ≤ μ.real (⋃ m, cell m) := by
    have hsub : B ∩ z ⁻¹' E ⊆ ⋃ m, cell m := by
      intro x hx
      let m := fun i => ⌊z x i⌋
      have hc : z x ∈ unitCube m := mem_unitCube.mpr fun _ => rfl
      exact mem_iUnion.mpr ⟨⟨m, z x, hc, hx.2⟩, hx.1, hc⟩
    apply le_trans _ (measureReal_mono hsub)
    have he : 3 / 4 ≤ μ.real (z ⁻¹' E) := gaussian_ellipsoid_mass Z
    have hu := measureReal_union_add_inter' (μ := μ) (t := z ⁻¹' E) hB
    have hle : μ.real (B ∪ z ⁻¹' E) ≤ 1 := measureReal_le_one
    change 3 / 4 ≤ μ.real B at hmass
    linarith
  let T := {g | ‖Z *ᵥ g‖ ≤ 1 / sqrt 2 ∧ ∃ x ∈ B, ∃ y ∈ B, g = fun i => (x i - y i) / sqrt 2}
  have hit := gaussian_same_cell_lower cell hcell
    (fun m => hB.inter (hz (measurableSet_unitCube m.val))) T (by
      intro m x hx y hy
      refine ⟨?_, x, hx.1, y, hy.1, rfl⟩
      rw [show (fun i => (x i - y i) / sqrt 2) = (sqrt 2)⁻¹ • (x - y) by
        ext i; simp [div_eq_inv_mul], mulVec_smul, mulVec_sub]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      have hh := Int.abs_sub_lt_one_of_floor_eq_floor
        ((mem_unitCube.mp hx.2 i).trans (mem_unitCube.mp hy.2 i).symm)
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (sqrt 2)⁻¹), one_div]
      exact mul_le_of_le_one_right (by positivity) hh.le)
  have hprod : (1 / 2 : ℝ) ^ 2 ≤ D * μ.real T :=
    ((pow_le_pow_left₀ (by norm_num) hhalf 2).trans hit).trans
      (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)
  have hpos : 0 < D := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (measureReal_nonneg (μ := μ) (s := T))]
  apply (div_le_iff₀ (show 0 < 4 * D by positivity)).mpr
  change 1 ≤ μ.real T * (4 * D)
  linarith only [hprod]

/-- Any common seminorm bound on the two good witnesses transfers to their
normalized difference, with the exact factor √2. -/
theorem seminorm_normalized_difference_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) {x y : E} {h : ℝ} (hx : p x ≤ h) (hy : p y ≤ h) :
    p ((sqrt 2)⁻¹ • (x - y)) ≤ sqrt 2 * h := by
  rw [map_smul_eq_mul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  have hs : 0 < sqrt 2 := by positivity
  rw [inv_mul_eq_div, div_le_iff₀ hs]
  calc
    _ ≤ p x + p y := map_sub_le_add p x y
    _ ≤ h + h := add_le_add hx hy
    _ = _ := by rw [mul_right_comm, mul_self_sqrt (by norm_num), two_mul]

end Erdos.Problem524
