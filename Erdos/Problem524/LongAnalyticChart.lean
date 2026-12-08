module

public import Erdos.Problem524.FiniteAnalyticMesh
public import Erdos.Problem524.ShortAnalyticChart
public import Erdos.Problem524.CosineMesh

/-!
# Erdos/Problem524/LongAnalyticChart.lean
-/

@[expose] public section

open MeasureTheory Matrix Finset Real Set
open scoped ENNReal

namespace Erdos.Problem524

noncomputable def longProfile {n : ℕ} (L : ℝ) (g : Fin n → ℝ) (t : ℝ) :=
  sqrt L * finiteGaussPoly n g (L * exp t)

noncomputable def longPolynomial {n : ℕ} (L c : ℝ) (d : ℕ) (g : Fin n → ℝ) (u : ℝ) :=
  ∑ m ∈ range d, u ^ m * (longTaylorRow n L c m ⬝ᵥ g)

/-- Joint cost of the coefficient series over all intervals starting at b.
The geometric sums in time and Taylor order converge separately. -/
noncomputable def longSeriesConstant :=
  longFeatureConstant * ((1 - exp (-1 / 2))⁻¹ * (1 - (1 / 2 : ℝ))⁻¹)

theorem longSeriesConstant_pos : 0 < longSeriesConstant := by
  have hc : 0 < cos 1 := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_gt_three])
  have ht : 0 < 1 - exp (-1 / 2) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  dsimp [longSeriesConstant, longFeatureConstant]
  positivity

/-- Uniform truncated-chart residual. Taking d = 0 gives the entire infinite
tail starting at b. -/
def longChartGood {n : ℕ} (L b : ℝ) (d : ℕ) (h : ℝ) : Set (Fin n → ℝ) :=
  {g | ∀ j : ℕ, ∀ u : ℝ, |u| ≤ 1 / 2 →
    let c := b + j + 1 / 2
    |longProfile L g (c + u) - longPolynomial L c d g u| ≤ h}

theorem measurableSet_longChartGood {n : ℕ} (L b h : ℝ) (d : ℕ) :
    MeasurableSet (longChartGood (n := n) L b d h) := by
  apply IsClosed.measurableSet
  simp only [longChartGood, setOf_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le (by unfold longProfile longPolynomial finiteGaussPoly dotProduct; fun_prop)
    continuous_const

/-- The expected supremum of the remainder over every slab starting at b.
At order zero this bounds the expected supremum over the entire long tail. -/
theorem long_remainder_mean {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) (b : ℝ) (d : ℕ) :
    (∫⁻ g, ⨆ j : ℕ, ⨆ u : {u : ℝ // |u| ≤ 1 / 2},
      ‖longProfile L g (b + j + 1 / 2 + u) -
        longPolynomial L (b + j + 1 / 2) d g u‖ₑ ∂gaussianCoeffs n) ≤
      ENNReal.ofReal (longSeriesConstant * exp (-b / 2) * (1 / 2 : ℝ) ^ d) := by
  let c := fun j : ℕ => b + j + 1 / 2
  let a := fun p : ℕ × ℕ => longTaylorRow n L (c p.1) (p.2 + d)
  let w := fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.2 + d)
  let q := exp (-1 / 2)
  let C := longFeatureConstant * exp (-b / 2) * (1 / 2 : ℝ) ^ d
  let v := fun p : ℕ × ℕ => C * (q ^ p.1 * (1 / 2 : ℝ) ^ p.2)
  have hw p : 0 ≤ w p := by dsimp [w]; positivity
  have hq := hasSum_geometric_of_lt_one (exp_pos (-1 / 2)).le (exp_lt_one_iff.mpr (by norm_num))
  have hr := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsum : HasSum v (longSeriesConstant * exp (-b / 2) * (1 / 2 : ℝ) ^ d) := by
    convert (hq.mul hr (hq.summable.mul_of_nonneg hr.summable
      (fun j => by positivity) (fun m => by positivity))).mul_left C using 1
    dsimp [longSeriesConstant, C]
    ring
  have hbound (p) : w p * sqrt (∑ k, a p k ^ 2) ≤ v p := by
    apply (mul_le_mul_of_nonneg_left (longTaylorRow_energy hn hL (c p.1) (p.2 + d)) (hw p)).trans
    have hh : exp (-(c p.1) / 2) ≤ exp (-b / 2) * q ^ p.1 := by
      rw [show q ^ p.1 = exp (p.1 * (-1 / 2 : ℝ)) by rw [exp_nat_mul], ← exp_add]
      apply exp_le_exp.mpr
      dsimp [c]
      linarith
    calc
      _ ≤ w p * (longFeatureConstant * (exp (-b / 2) * q ^ p.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)) (hw _)
      _ = _ := by dsimp [w, C, v]; rw [pow_add]; ring
  apply le_trans (b := ∫⁻ g, ∑' p : ℕ × ℕ, ENNReal.ofReal (w p * |a p ⬝ᵥ g|)
    ∂gaussianCoeffs n)
  · apply lintegral_mono
    intro g
    apply iSup_le
    intro j
    apply iSup_le
    intro u
    apply (series_remainder_enorm (longTaylorRow_hasSum n L (c j) u g) d).trans
    change _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (w p * |a p ⬝ᵥ g|)
    rw [ENNReal.tsum_prod']
    apply le_trans _ (ENNReal.le_tsum j)
    apply ENNReal.tsum_le_tsum
    intro m
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) u.property _) (abs_nonneg _))
  apply (gaussian_row_series_mean a w hw).trans
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun p => (mul_nonneg (hw _) (sqrt_nonneg _)).trans (hbound p)) hsum.summable]
  exact ENNReal.tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal (hbound p)

theorem longChartGood_mass {n : ℕ} (hn : 0 < n) {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (b : ℝ) (d : ℕ) :
    1 - longSeriesConstant * exp (-b / 2) / H ≤ (gaussianCoeffs n).real
      (longChartGood L b d ((1 / 2 : ℝ) ^ d * H)) := by
  let q := (1 / 2 : ℝ) ^ d
  have hq : 0 < q := by dsimp [q]; positivity
  have hm := good_mass_of_mean (measurableSet_longChartGood (n := n) L b (q * H) d)
    (fun g => ⨆ j : ℕ, ⨆ u : {u : ℝ // |u| ≤ 1 / 2},
      ‖longProfile L g (b + j + 1 / 2 + u) - longPolynomial L (b + j + 1 / 2) d g u‖ₑ)
    (mul_pos hq hH) (by positivity [longSeriesConstant_pos]) (by
      intro g hg
      obtain ⟨j, u, hu, hh⟩ : ∃ (j : ℕ) (u : ℝ), |u| ≤ 1 / 2 ∧ q * H <
          |longProfile L g (b + j + 1 / 2 + u) - longPolynomial L (b + j + 1 / 2) d g u| := by
        simpa [longChartGood] using hg
      apply le_trans _ (le_iSup _ j)
      apply le_trans _ (le_iSup _ (⟨u, hu⟩ : {u : ℝ // |u| ≤ 1 / 2}))
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hh.le) (long_remainder_mean hn hL b d)
  change 1 - longSeriesConstant * exp (-b / 2) * q / (q * H) ≤ _ at hm
  rwa [mul_comm _ q, mul_div_mul_left _ _ hq.ne'] at hm

end Erdos.Problem524
