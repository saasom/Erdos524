module

public import Erdos.Problem524.GaussianRowBudget
public import Erdos.Problem524.SmallBallInterface

/-!
# Erdos/Problem524/ShortAnalyticChart.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Real Finset Filter
open scoped Topology ENNReal

namespace Erdos.Problem524

noncomputable def shortRow {n : ℕ} (j : ℕ) (k : Fin n) : ℝ :=
  (sqrt n)⁻¹ * (((k : ℝ) + 1) / n) ^ j

/-- Each unscaled Taylor observable has variance at most one. -/
theorem shortRow_energy {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∑ k : Fin n, shortRow j k ^ 2 ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _k : Fin n, (sqrt n)⁻¹ ^ 2 := by
      apply sum_le_sum
      intro k _
      have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have ht := (div_le_one hn').mpr hk
      rw [shortRow, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity)
        (pow_le_one₀ (by positivity) ht))
    _ = 1 := by simp [inv_pow, sq_sqrt hn'.le, hn'.ne']

private theorem exp_hasSum (x : ℝ) : HasSum (fun i : ℕ => x ^ i / i.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem finiteGaussPoly_hasSum {n : ℕ} (g : Fin n → ℝ) (s : ℝ) :
    HasSum (fun j : ℕ => (-s) ^ j / j.factorial * (shortRow j ⬝ᵥ g)) (finiteGaussPoly n g s) := by
  let x := fun k : Fin n => ((k : ℝ) + 1) / n
  have h := (hasSum_sum (s := univ) fun (k : Fin n) _ =>
    (exp_hasSum (-s * x k)).mul_left (g k)).mul_left (sqrt n)⁻¹
  convert h using 1
  · funext j
    simp only [dotProduct, shortRow, mul_sum, mul_pow, x]
    apply sum_congr rfl
    intro k _
    ring
  · simp only [finiteGaussPoly, x]
    congr 1
    apply sum_congr rfl
    intro k _
    ring_nf

/-- Short polynomial using the actual finite-degree Gaussian linear forms.
The parameter d counts retained coefficients, including order zero. -/
noncomputable def shortPolynomial {n : ℕ} (d : ℕ) (g : Fin n → ℝ) (s : ℝ) :=
  ∑ j ∈ range d, (-s) ^ j / j.factorial * (shortRow j ⬝ᵥ g)

def shortChartGood {n : ℕ} (L : ℝ) (d : ℕ) (h : ℝ) : Set (Fin n → ℝ) :=
  {g | ∀ s ∈ Icc 0 L, |finiteGaussPoly n g s - shortPolynomial d g s| ≤ h}

theorem measurableSet_shortChartGood {n : ℕ} (L h : ℝ) (d : ℕ) :
    MeasurableSet (shortChartGood (n := n) L d h) := by
  apply IsClosed.measurableSet
  simp only [shortChartGood, setOf_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le (by unfold finiteGaussPoly shortPolynomial dotProduct; fun_prop)
    continuous_const

/-- The expected uniform short-chart residual is bounded by the actual tail of
the exponential series at L. -/
theorem short_remainder_mean {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) (d : ℕ) :
    (∫⁻ g, ⨆ s : Icc 0 L, ‖finiteGaussPoly n g s - shortPolynomial d g s‖ₑ ∂gaussianCoeffs n) ≤
      ∑' m : ℕ, ENNReal.ofReal (L ^ (m + d) / (m + d).factorial) := by
  let w := fun m : ℕ => L ^ (m + d) / (m + d).factorial
  have hw m : 0 ≤ w m := by dsimp [w]; positivity
  apply le_trans (b := ∫⁻ g, ∑' m : ℕ, ENNReal.ofReal
    (w m * |shortRow (m + d) ⬝ᵥ g|) ∂gaussianCoeffs n)
  · apply lintegral_mono
    intro g
    apply iSup_le
    intro s
    apply (series_remainder_enorm (finiteGaussPoly_hasSum g s) d).trans
    apply ENNReal.tsum_le_tsum
    intro m
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg s.property.1,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ s.property.1 s.property.2 _) (by positivity)) (abs_nonneg _))
  apply (gaussian_row_series_mean (fun m => shortRow (m + d)) w hw).trans
  apply ENNReal.tsum_le_tsum
  intro m
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hw _)
    ((sqrt_le_one).mpr (shortRow_energy hn _)))

theorem short_remainder_mass {n : ℕ} (hn : 0 < n) {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) (d : ℕ) :
    1 - exp (2 * L) / H ≤ (gaussianCoeffs n).real
      (shortChartGood L d ((1 / 2 : ℝ) ^ d * H)) := by
  let q := (1 / 2 : ℝ) ^ d
  have hq : 0 < q := by dsimp [q]; positivity
  have he := exp_hasSum (2 * L)
  let t := fun m : ℕ => (2 * L) ^ (m + d) / (m + d).factorial
  have hs := (hasSum_nat_add_iff' d).mpr he
  have hv : (∑' m : ℕ, ENNReal.ofReal (L ^ (m + d) / (m + d).factorial)) ≤
      ENNReal.ofReal (q * exp (2 * L)) := by
    calc
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (q * t m) := by
        apply ENNReal.tsum_le_tsum
        intro m
        apply ENNReal.ofReal_le_ofReal
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left d m)
        have hc : 1 ≤ (1 / (2 : ℝ) ^ d) * 2 ^ (m + d) := by
          rwa [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        convert mul_le_mul_of_nonneg_right hc
          (by positivity : 0 ≤ L ^ (m + d) / (m + d).factorial) using 1
        · rw [one_mul]
        · dsimp [q, t]; rw [mul_pow, _root_.one_div_pow]; ring
      _ = ENNReal.ofReal (q * (exp (2 * L) - ∑ i ∈ range d, (2 * L) ^ i / i.factorial)) := by
        have ht : HasSum t _ := hs
        rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun m => q * t m)
          (fun m => by dsimp [t]; positivity) (ht.summable.mul_left q), tsum_mul_left, ht.tsum_eq]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_self _
        (sum_nonneg fun i _ => by positivity)) hq.le)
  have hm := good_mass_of_mean (measurableSet_shortChartGood (n := n) L (q * H) d)
    (fun g => ⨆ s : Icc 0 L, ‖finiteGaussPoly n g s - shortPolynomial d g s‖ₑ)
    (mul_pos hq hH) (mul_nonneg hq.le (exp_pos _).le) (by
      intro g hg
      obtain ⟨s, hs', hh⟩ : ∃ s ∈ Icc 0 L,
          q * H < |finiteGaussPoly n g s - shortPolynomial d g s| := by
        simpa [shortChartGood, and_assoc] using hg
      apply le_trans _ (le_iSup _ (⟨s, hs'⟩ : Icc 0 L))
      exact (Real.enorm_eq_ofReal_abs _).symm ▸ ENNReal.ofReal_le_ofReal hh.le)
    ((short_remainder_mean hn hL.le d).trans hv)
  rwa [mul_div_mul_left _ _ hq.ne'] at hm

end Erdos.Problem524
