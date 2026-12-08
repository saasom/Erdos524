module

public import Erdos.Problem524.JointObservation
public import Erdos.Problem524.LongAnalyticChart

/-!
# Erdos/Problem524/ChartCollision.lean
-/

@[expose] public section

open Real Matrix Finset Set MeasureTheory

namespace Erdos.Problem524

noncomputable def meshTime {b M : ℕ} (i : Fin (b * (M + 1))) : ℝ :=
  let p := (@finProdFinEquiv b (M + 1)).symm i
  (p.1 : ℝ) + 1 / 2 + cos (π * (p.2 : ℝ) / M) / 2

lemma meshTime_nonneg {b M : ℕ} (i : Fin (b * (M + 1))) : 0 ≤ meshTime i := by
  unfold meshTime
  dsimp only
  linarith [neg_one_le_cos (π * (((@finProdFinEquiv b (M + 1)).symm i).2 : ℝ) / M),
    Nat.cast_nonneg (α := ℝ) (((@finProdFinEquiv b (M + 1)).symm i).1 : ℕ)]

private noncomputable def diff {n : ℕ} (x y : Fin n → ℝ) := fun i => (x i - y i) / sqrt 2

private lemma abs_diff_le {a b H : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) :
    |(a - b) / sqrt 2| ≤ 2 * H := by
  rw [abs_div, abs_of_pos (by positivity : 0 < sqrt 2)]
  apply (div_le_self (abs_nonneg _) (one_le_sqrt.mpr (by norm_num))).trans
  linarith [abs_sub a b]

private lemma finiteGaussPoly_diff {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) :
    finiteGaussPoly n (diff x y) s = (finiteGaussPoly n x s - finiteGaussPoly n y s) / sqrt 2 := by
  simp only [finiteGaussPoly, diff, div_mul_eq_mul_div, sub_mul, ← sum_div,
    sum_sub_distrib, ← mul_div_assoc, mul_sub]

private lemma dot_diff {n : ℕ} (a x y : Fin n → ℝ) :
    a ⬝ᵥ diff x y = (a ⬝ᵥ x - a ⬝ᵥ y) / sqrt 2 := by
  simp only [dotProduct, diff, ← mul_div_assoc, mul_sub, sum_sub_distrib, ← sum_div]

private lemma longGood_diff {n d : ℕ} {L b H : ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ longChartGood L b d H) (hy : y ∈ longChartGood L b d H) :
    diff x y ∈ longChartGood L b d (2 * H) := by
  intro j u hu
  have hh := abs_diff_le (hx j u hu) (hy j u hu)
  simp only [longProfile, longPolynomial, finiteGaussPoly_diff, dot_diff, ← mul_div_assoc,
    mul_sub, ← sum_div, sum_sub_distrib]
  convert hh using 2
  dsimp [longProfile, longPolynomial]
  ring

private lemma shortGood_diff {n d : ℕ} {L H : ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ shortChartGood L d H) (hy : y ∈ shortChartGood L d H) :
    diff x y ∈ shortChartGood L d (2 * H) := by
  intro s hs
  have hh := abs_diff_le (hx s hs) (hy s hs)
  simp only [shortPolynomial, finiteGaussPoly_diff, dot_diff, ← mul_div_assoc, mul_sub,
    ← sum_div, sum_sub_distrib]
  convert hh using 2
  dsimp [shortPolynomial]
  ring

private lemma shortPolynomial_le {n d : ℕ} {L a s : ℝ} {g : Fin n → ℝ} (hs : s ∈ Icc 0 L)
    (ha : 0 ≤ a) (hg : ∀ j < d, |shortRow j ⬝ᵥ g| ≤ a) :
    |shortPolynomial d g s| ≤ exp L * a := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ range d, L ^ j / (j.factorial : ℝ) * a := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hs.1, abs_of_nonneg (by positivity)]
      have hL := hs.1.trans hs.2
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 j) (by positivity))
        (hg j (mem_range.mp hj)) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ ha
      rw [Real.exp_eq_exp_ℝ]
      have h := NormedSpace.expSeries_div_hasSum_exp L
      exact (h.summable.sum_le_tsum _ fun _ _ => by positivity [hs.1.trans hs.2]).trans_eq h.tsum_eq

private lemma long_slab_bound {n b M d : ℕ} (hd : 0 < d) (hM : 2 * π * exp 1 * d ≤ M)
    {L r H : ℝ} (g : Fin n → ℝ) (hg : g ∈ longChartGood L 0 d H)
    (hmesh : ∀ i : Fin (b * (M + 1)), |longProfile L g (meshTime i)| ≤ r / 4)
    {t : ℝ} (ht : 0 ≤ t) (htb : t < b) : |longProfile L g t| ≤ 2 * (r / 4 + H) + H := by
  let j := ⌊t⌋₊
  have hj : j < b := (Nat.floor_lt ht).mpr htb
  let c := (j : ℝ) + 1 / 2
  let u := t - c
  have hu : |u| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp [u, c, j]
    constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]
  have rem (v : ℝ) (hv : |v| ≤ 1 / 2) :
      |longProfile L g (c + v) - longPolynomial L c d g v| ≤ H := by simpa [c] using hg j v hv
  let a := fun m => (1 / 2 : ℝ) ^ m * (longTaylorRow n L c m ⬝ᵥ g)
  have he (v : ℝ) : ∑ m ∈ range d, a m * v ^ m = longPolynomial L c d g (v / 2) := by
    apply sum_congr rfl
    intro m _
    dsimp [a]
    simp only [div_pow, one_pow]
    ring
  have hm (i : Fin (M + 1)) : |∑ m ∈ range d, a m * (cos (π * i / M)) ^ m| ≤ r / 4 + H := by
    let v := cos (π * i / M) / 2
    have hv : |v| ≤ 1 / 2 := by
      dsimp [v]
      rw [abs_div]
      norm_num
      linarith [abs_cos_le_one (π * i / M)]
    have hi := hmesh (finProdFinEquiv (⟨j, hj⟩, i))
    simp only [meshTime, Equiv.symm_apply_apply] at hi
    change |longProfile L g (c + v)| ≤ r / 4 at hi
    rw [he]
    linarith [abs_sub_abs_le_abs_sub (longPolynomial L c d g v) (longProfile L g (c + v)),
      (abs_sub_comm (longProfile L g (c + v)) _ ▸ rem v hv)]
  have hnorm := cosine_mesh_norming hd hM a hm (2 * u) (by rw [abs_mul]; norm_num; linarith)
  rw [he, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hnorm
  have hr := rem u hu
  rw [show c + u = t by dsimp [u]; ring] at hr
  linarith [abs_sub_abs_le_abs_sub (longProfile L g t) (longPolynomial L c d g u)]

private lemma long_tail_bound {n : ℕ} {L b H t : ℝ} (g : Fin n → ℝ)
    (hg : g ∈ longChartGood L b 0 H) (ht : b ≤ t) : |longProfile L g t| ≤ H := by
  let j := ⌊t - b⌋₊
  let u := t - (b + j + 1 / 2)
  have hu : |u| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp [u, j]
    constructor <;> linarith [Nat.floor_le (sub_nonneg.mpr ht), Nat.lt_floor_add_one (t - b)]
  simpa [u, longPolynomial] using hg j u hu

private lemma mass_inter {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (gaussianCoeffs n).real A + (gaussianCoeffs n).real B - 1 ≤
      (gaussianCoeffs n).real (A ∩ B) := by
  have h := measureReal_union_add_inter' (μ := gaussianCoeffs n) (t := B) hA
  linarith [measureReal_le_one (μ := gaussianCoeffs n) (s := A ∪ B)]

/-- Joint finite-chart small-ball estimate, with the numerical choices of mesh
and budgets left explicit. Here d and d₀ are the numbers of retained terms. -/
theorem finite_chart_collision_cost {n b M d d₀ : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hM : 2 * π * exp 1 * d ≤ M) {L δ a D : ℝ} (hL : 0 < L) (hδ : 0 < δ) (ha : 0 < a)
    (hcoeff : exp L * a ≤ δ / 2)
    (hshort : (1 / 2 : ℝ) ^ d₀ * (16 * exp (2 * L)) ≤ δ / 4)
    (hlong : (1 / 2 : ℝ) ^ d * (16 * longSeriesConstant) ≤ sqrt L * δ / 16)
    (htail : 16 * (longSeriesConstant * exp (-(b : ℝ) / 2)) ≤ sqrt L * δ / 4)
    (hdet : (1 + (16 / (sqrt L * δ) ^ 2 * L) • finiteGaussCov n
      (fun i : Fin (b * (M + 1)) => L * exp (meshTime i))).det ≤ D) :
    1 ≤ 4 * (3 * sqrt (2 * π * exp 1)) ^ (b * (M + 1) + d₀) * sqrt (D * (1 + a⁻¹ ^ 2) ^ d₀) *
      finiteGaussSmallBall n δ := by
  let r := sqrt L * δ
  have hr : 0 < r := mul_pos (sqrt_pos.mpr hL) hδ
  let ts := fun i : Fin (b * (M + 1)) => L * exp (meshTime i)
  let A := (4 / r * sqrt L) • finiteGaussGrid n ts
  let S : Matrix (Fin d₀) (Fin n) ℝ := fun j => a⁻¹ • shortRow j
  have hA : (1 + A * Aᴴ).det ≤ D := by
    simpa only [A, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, show 4 / r * sqrt L * (4 / r * sqrt L) = 16 / r ^ 2 * L by
        rw [← sq, mul_pow, sq_sqrt hL.le, div_pow]; norm_num, finiteGaussCov] using hdet
  have hS (j : Fin d₀) : 1 + ∑ i, S j i ^ 2 ≤ 1 + a⁻¹ ^ 2 := by
    dsimp only [S, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_pow, ← mul_sum]
    exact add_le_add_right (mul_le_of_le_one_right (sq_nonneg _) (shortRow_energy hn j)) _
  let Hs := (1 / 2 : ℝ) ^ d₀ * (16 * exp (2 * L))
  let Hl := (1 / 2 : ℝ) ^ d * (16 * longSeriesConstant)
  let Ht := 16 * (longSeriesConstant * exp (-(b : ℝ) / 2))
  let Bs := shortChartGood (n := n) L d₀ Hs
  let Bl := longChartGood (n := n) L 0 d Hl
  let Bt := longChartGood (n := n) L b 0 Ht
  have hms : MeasurableSet Bs := measurableSet_shortChartGood ..
  have hml : MeasurableSet Bl := measurableSet_longChartGood ..
  have hmt : MeasurableSet Bt := measurableSet_longChartGood ..
  have hs : 15 / 16 ≤ (gaussianCoeffs n).real Bs := by
    apply le_trans _ (short_remainder_mass hn hL (H := 16 * exp (2 * L)) (by positivity) d₀)
    field_simp; norm_num
  have hl : 15 / 16 ≤ (gaussianCoeffs n).real Bl := by
    have h := longChartGood_mass hn hL (H := 16 * longSeriesConstant)
      (by positivity [longSeriesConstant_pos]) 0 d
    apply le_trans _ h
    simp
    field_simp [longSeriesConstant_pos.ne']
    norm_num
  have ht : 15 / 16 ≤ (gaussianCoeffs n).real Bt := by
    have h := longChartGood_mass hn hL (H := Ht)
      (by dsimp [Ht]; positivity [longSeriesConstant_pos]) (b : ℝ) 0
    simp only [pow_zero, one_mul] at h
    apply le_trans _ h
    dsimp [Ht]
    field_simp [longSeriesConstant_pos.ne']
    norm_num
  apply joint_observation_cost A S hA hS (Bs ∩ Bl ∩ Bt) _ ((hms.inter hml).inter hmt)
  · linarith [mass_inter (B := Bl) hms, mass_inter (B := Bt) (hms.inter hml)]
  intro x hx y hy
  let g := diff x y
  intro _ hAm hSm s hs₀
  change |finiteGaussPoly n g s| ≤ δ
  have h1 : 1 / sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_sqrt.mpr (by norm_num))
  by_cases hsl : s ≤ L
  · have hsg := shortGood_diff hx.1.1 hy.1.1 s ⟨hs₀, hsl⟩
    have hsg' : ∀ j < d₀, |shortRow j ⬝ᵥ g| ≤ a := by
      intro j hj
      have h := (hSm ⟨j, hj⟩).trans h1
      change |(a⁻¹ • shortRow j) ⬝ᵥ g| ≤ 1 at h
      simpa [smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos ha, inv_mul_eq_div, abs_div,
        div_le_iff₀ ha] using h
    have hh := shortPolynomial_le (g := g) ⟨hs₀, hsl⟩ ha.le hsg'
    change |finiteGaussPoly n g s - shortPolynomial d₀ g s| ≤ 2 * Hs at hsg
    linarith [abs_sub_abs_le_abs_sub (finiteGaussPoly n g s) (shortPolynomial d₀ g s)]
  · let t := log (s / L)
    have hpos : 0 < s / L := div_pos (hL.trans (lt_of_not_ge hsl)) hL
    have ht₀ : 0 ≤ t := log_nonneg ((one_le_div hL).mpr (lt_of_not_ge hsl).le)
    have hprof : |longProfile L g t| ≤ r := by
      by_cases hb : t < b
      · have hmesh (i : Fin (b * (M + 1))) : |longProfile L g (meshTime i)| ≤ r / 4 := by
          have h := (hAm i).trans h1
          have he : (A *ᵥ g) i = 4 / r * longProfile L g (meshTime i) := by
            simp only [A, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
              longProfile, finiteGaussPoly, finiteGaussGrid, mul_sum, ts]
            apply sum_congr rfl
            intro k _
            ring
          change |(A *ᵥ g) i| ≤ 1 at h
          rw [he, abs_mul, abs_of_pos (by positivity : 0 < 4 / r), div_mul_eq_mul_div,
            div_le_iff₀ hr] at h
          linarith
        have hh := long_slab_bound hd hM g (longGood_diff hx.1.2 hy.1.2) hmesh ht₀ hb
        change _ ≤ 2 * (r / 4 + 2 * Hl) + 2 * Hl at hh
        change Hl ≤ r / 16 at hlong
        linarith
      · have hh := long_tail_bound g (longGood_diff hx.2 hy.2) (le_of_not_gt hb)
        change _ ≤ 2 * Ht at hh
        change Ht ≤ r / 4 at htail
        linarith
    have he : L * exp t = s := by rw [exp_log hpos]; field_simp
    rw [longProfile, he, abs_mul, abs_of_nonneg (sqrt_nonneg _)] at hprof
    exact le_of_mul_le_mul_left hprof (sqrt_pos.mpr hL)

end Erdos.Problem524
