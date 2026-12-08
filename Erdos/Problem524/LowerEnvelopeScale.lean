module

public import Erdos.Problem524.SmallBallInterface
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdos/Problem524/LowerEnvelopeScale.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Erdos.Problem524

noncomputable def envelopeScale (n : ℕ) : ℝ := (Real.log (Real.log n)) ^ ((1:ℝ)/3)
noncomputable def envelopeCritical : ℝ := (3 * Real.pi^2 / 4) ^ ((1:ℝ)/3)
noncomputable def envelopeThreshold (a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt n * Real.exp (-a * envelopeScale n)
noncomputable def envelopeExponent (a : ℝ) : ℝ := 4*a^3/(3*Real.pi^2)

theorem envelopeCritical_pos : 0 < envelopeCritical := by unfold envelopeCritical; positivity

theorem envelopeExponent_critical : envelopeExponent envelopeCritical = 1 := by
  unfold envelopeExponent envelopeCritical
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp

private theorem log_grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog_grows : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_grows

theorem envelopeScale_grows : Tendsto envelopeScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/3)).comp loglog_grows

theorem envelopeScale_cube {n : ℕ} (hn : 0 ≤ Real.log (Real.log n)) :
    envelopeScale n ^ 3 = Real.log (Real.log n) := by
  unfold envelopeScale
  rw [← Real.rpow_mul_natCast hn]
  norm_num

/-- The degree condition in the upper half of the interface still holds after
halving and rounding the degree, for every fixed multiplicative radius slack. -/
theorem halfDegree_budget (k : ℕ) (a d C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, let L := a * envelopeScale n - d
      C * L^k * Real.exp (4*L) ≤ (↑(n/2) : ℝ) := by
  let K := ((k:ℝ)+4)*(a+1)
  have ratio := (tendsto_exp_div_rpow_atTop K).comp log_grows
  filter_upwards [ratio.eventually_ge_atTop (3*C), log_grows.eventually_gt_atTop 0,
    loglog_grows.eventually_ge_atTop 1, envelopeScale_grows.eventually_ge_atTop (-d),
    (envelopeScale_grows.const_mul_atTop ha).eventually_ge_atTop d,
    eventually_ge_atTop 3] with n hratio hl hll hd hL hn
  dsimp only [Function.comp_apply] at hratio
  rw [Real.exp_log (by exact_mod_cast (by omega : 0 < n))] at hratio
  let L := a * envelopeScale n - d
  have hLp : 0 ≤ L := sub_nonneg.mpr hL
  have hsmall : envelopeScale n ≤ Real.log (Real.log n) := by
    simpa only [envelopeScale, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hll (by norm_num : (1:ℝ)/3 ≤ 1)
  have hLin : L ≤ (a+1)*Real.log (Real.log n) := by
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_left hsmall ha.le]
  have hpow := pow_le_pow_left₀ hLp (Real.add_one_le_exp L |> fun h => by linarith :
    L ≤ Real.exp L) k
  have hdeg : (n:ℝ) ≤ 3*(↑(n/2):ℝ) := by exact_mod_cast (by omega : n ≤ 3*(n/2))
  change C*L^k*Real.exp (4*L) ≤ _
  calc
    _ ≤ C * ((Real.exp L)^k * Real.exp (4*L)) := by
      rw [← mul_assoc]
      gcongr
    _ = C * Real.exp (((k:ℝ)+4)*L) := by rw [← Real.exp_nat_mul, ← Real.exp_add, add_mul]
    _ ≤ C * (Real.log n)^K := by
      rw [Real.rpow_def_of_pos hl]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
      dsimp [K]
      rw [mul_comm (Real.log (Real.log n)), mul_assoc]
      exact mul_le_mul_of_nonneg_left hLin (by positivity)
    _ ≤ _ := by nlinarith [(le_div_iff₀ (Real.rpow_pos_of_pos hl K)).1 hratio]

/-- Squaring the one-endpoint Gaussian probability doubles its cubic exponent.
The bounds include arbitrary fixed positive radius multipliers. -/
theorem finiteGaussSmallBall_sq_log_bounds (hSB : FiniteGaussSmallBallAsymptotic)
    {a c δ : ℝ} (ha : 0 < a) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log n)^(-(envelopeExponent a + δ)) ≤
        finiteGaussSmallBall (n/2) (c * Real.exp (-a * envelopeScale n)) ^ 2 ∧
      finiteGaussSmallBall (n/2) (c * Real.exp (-a * envelopeScale n)) ^ 2 ≤
        (Real.log n)^(-(envelopeExponent a - δ)) := by
  let ε := δ / (4*a^3)
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨U,C,hC,hu⟩ := hSB.upper ε he
  obtain ⟨V,hv⟩ := hSB.lower ε he
  let L := fun n => a*envelopeScale n - Real.log c
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(envelopeScale_grows.const_mul_atTop ha).eventually_ge_atTop
      (b+Real.log c)] with n hn
    dsimp [L]
    linarith
  have hrat : Tendsto (fun n => L n / envelopeScale n) atTop (𝓝 a) := by
    have hz := envelopeScale_grows.inv_tendsto_atTop.const_mul (Real.log c)
    have ht := tendsto_const_nhds (x := a) |>.sub hz
    rw [mul_zero, sub_zero] at ht
    apply ht.congr'
    filter_upwards [envelopeScale_grows.eventually_gt_atTop 0] with n hn
    dsimp [L]
    field_simp
  let B := 2/(3*Real.pi^2)
  have hslack : 2*ε*a^3 = δ/2 := by dsimp [ε]; field_simp; ring
  have hβ : 2*B*a^3 = envelopeExponent a := by unfold B envelopeExponent; ring
  have hu' := ((hrat.pow 3).const_mul (2*(B-ε))).eventually_const_lt
    (show envelopeExponent a - δ < 2*(B-ε)*a^3 by rw [← hβ]; nlinarith)
  have hv' := ((hrat.pow 3).const_mul (2*(B+ε))).eventually_lt_const
    (show 2*(B+ε)*a^3 < envelopeExponent a + δ by rw [← hβ]; nlinarith)
  filter_upwards [hu', hv', hL.eventually_ge_atTop U, hL.eventually_ge_atTop V,
    halfDegree_budget 4 a (Real.log c) C ha hC, eventually_ge_atTop 2,
    loglog_grows.eventually_gt_atTop 0, log_grows.eventually_gt_atTop 0,
    envelopeScale_grows.eventually_gt_atTop 0] with n hup hlo hU hV hdeg hn hll hl hs
  have hrad : c * Real.exp (-a * envelopeScale n) = Real.exp (-(L n)) := by
    rw [← Real.exp_log hc, ← Real.exp_add]
    congr 1
    dsimp [L]
    ring
  rw [hrad]
  have H := hu (n/2) (L n) hU hdeg
  have G := hv (n/2) (by omega) (L n) hV
  have hprob : 0 ≤ finiteGaussSmallBall (n/2) (Real.exp (-L n)) :=
    measureReal_nonneg
  have positive := pow_pos hs 3
  change envelopeExponent a - δ < 2*(B-ε)*(L n / envelopeScale n)^3 at hup
  change 2*(B+ε)*(L n / envelopeScale n)^3 < envelopeExponent a + δ at hlo
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ positive, envelopeScale_cube hll.le] at hup
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ positive, envelopeScale_cube hll.le] at hlo
  constructor
  · apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le G 2)
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hl, Real.exp_le_exp]
    change _ ≤ (2:ℕ)* (-(B+ε)*L n^3)
    push_cast
    linarith
  · apply (pow_le_pow_left₀ hprob H 2).trans
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hl, Real.exp_le_exp]
    change (2:ℕ)* (-(B-ε)*L n^3) ≤ _
    push_cast
    linarith

end Erdos.Problem524
