module

public import Erdos.Problem524.ThetaOneTransfer
public import Erdos.Problem524.SparseBlocks
public import Erdos.Problem524.LowerEnvelopeBorelCantelli

/-!
# Erdos/Problem524/ThetaOneSparse.lean
-/

@[expose] public section

open MeasureTheory Filter Set Erdos.Problem1144
open scoped ENNReal

namespace Erdos.Problem524

/-- The eighth-power gap pays for a prefix of j standard deviations, while
logarithmic degree growth stays within a constant times j log j. -/
private def sparseDegree (j : ℕ) := (j+2)^(8*(j+1))

private lemma sparseDegree_gap (j : ℕ) :
    sparseDegree j*(j+2)^8 ≤ sparseDegree (j+1) := by
  unfold sparseDegree
  rw [← pow_add, show 8*(j+1)+8 = 8*(j+1+1) by omega]
  exact Nat.pow_le_pow_left (by omega) _

private lemma sparseDegree_double (j : ℕ) : 2*sparseDegree j ≤ sparseDegree (j+1) := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (show 2 ≤ (j+2)^8 by
    exact le_trans (by omega : 2 ≤ j+2) (Nat.le_pow (by decide)))).trans (sparseDegree_gap j)

private lemma sparseDegree_pos (j : ℕ) : 0 < sparseDegree j := pow_pos (by omega) _

private lemma sparseDegree_log (j : ℕ) :
    Real.log (sparseDegree j) = (8*((j:ℝ)+1))*Real.log (j+2) := by
  simp [sparseDegree, Real.log_pow]

private lemma sqrt_gap {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * z ^ 8 ≤ y) :
    Real.sqrt x * z ^ 4 ≤ Real.sqrt y := by
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg x) (Even.pow_nonneg (by decide) z))
    (Real.sqrt_nonneg y)).mp
  rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy, ← pow_mul]
  exact h

set_option maxHeartbeats 0 in
-- The two block sums and their real polynomial estimates are elaborated together.
/-- At the sparse degrees the fresh block has harmonic hit probability, and
a prefix allowance of j standard deviations has summable overrun probability. -/
theorem thetaOne_sparse {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (law : ∀ᶠ n : ℕ in atTop,
      (Real.log n)⁻¹ * Real.exp (γ * (envelopeCritical * envelopeScale n) ^ 2) ≤
        mu.real {w | polyMax (coefficients w) n ≤ c * elementaryLowerScale n}) :
    ∀ᵐ w ∂mu, ∃ᶠ n in atTop, polyMax (coefficients w) n ≤
      (1 + c * Real.exp envelopeCritical) * elementaryLowerScale n := by
  let N := sparseDegree
  let D := fun j => N (j+1)-N j
  have hN : StrictMono N := strictMono_nat_of_lt_succ fun j => by
    have := sparseDegree_double j
    have := sparseDegree_pos j
    change sparseDegree j < sparseDegree (j+1); omega
  have hm (j : ℕ) : N j ≤ D j := by dsimp [D,N]; have := sparseDegree_double j; omega
  have hmn (j : ℕ) : D j ≤ N (j+1) := Nat.sub_le ..
  have hdouble (j : ℕ) : N (j+1) ≤ 2*D j := by dsimp [D]; have := hm j; dsimp [D] at this; omega
  have hDt := tendsto_atTop_mono hm hN.tendsto_atTop
  have hNt := hN.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let b := fun j => c*elementaryLowerScale (D j)
  let p := fun j : ℕ => (j:ℝ)*Real.sqrt (N j)
  have growth : ∀ᶠ j : ℕ in atTop,
      (j:ℝ) ≤ Real.log (D j) ∧ Real.log (D j) ≤ 48*j*Real.log j := by
    filter_upwards [hl.eventually_ge_atTop 1, eventually_ge_atTop 3] with j hl₀ hj
    have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
    change 1 ≤ Real.log j at hl₀
    have h₁ := Real.log_le_log (Nat.cast_pos.2 (sparseDegree_pos j)) (Nat.cast_le.2 (hm j))
    have h₂ := Real.log_le_log (Nat.cast_pos.2 ((sparseDegree_pos j).trans_le (hm j)))
      (Nat.cast_le.2 (hmn j))
    change Real.log (sparseDegree j) ≤ _ at h₁
    change _ ≤ Real.log (sparseDegree (j+1)) at h₂
    rw [sparseDegree_log] at h₁ h₂
    push_cast at h₂
    have hl₁ := Real.log_le_log (by linarith : (0:ℝ)<j) (by linarith : (j:ℝ) ≤ j+2)
    have hl₂ := Real.log_le_log (by linarith : 0 < (j:ℝ)+1+2)
      (show (j:ℝ)+1+2 ≤ (j:ℝ)^2 by nlinarith only [hj',sq_nonneg ((j:ℝ)-3)])
    rw [Real.log_pow] at hl₂
    norm_num at hl₂
    constructor
    · apply le_trans _ h₁
      nlinarith only [mul_le_mul_of_nonneg_left (hl₀.trans hl₁)
        (show 0 ≤ 8*((j:ℝ)+1) by positivity),hj']
    · apply h₂.trans
      nlinarith only [mul_le_mul (show 8*((j:ℝ)+1+1) ≤ 24*j by linarith)
        hl₂ (Real.log_nonneg (by linarith)) (by positivity)]
  have hdiv : (∑' j, mu {w | polyMax (coefficients w) (D j) ≤ b j}) = ∞ := by
    by_contra hfin
    have hsum := ENNReal.summable_toReal hfin
    apply Real.not_summable_natCast_inv
    apply hsum.of_norm_bounded_eventually_nat
    let g := γ*envelopeCritical^2
    have hg : 0 < g := mul_pos hγ (sq_pos_of_pos envelopeCritical_pos)
    have hs := envelopeScale_grows.comp hDt
    filter_upwards [growth,hDt.eventually law,hs.eventually_ge_atTop (1/g),
      hs.eventually_gt_atTop 0,
      hs.eventually ((Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop 48),
      eventually_ge_atTop 2] with j hgl hh hgs hpos hex hj
    let s := envelopeScale (D j)
    change 1/g ≤ s at hgs
    change 0 < s at hpos
    have hj' : (1:ℝ) < j := by exact_mod_cast (by omega : 1 < j)
    have hlog := Real.log_le_log (by linarith : (0:ℝ)<j) hgl.1
    rw [← envelopeScale_cube (Real.log_nonneg (hj'.le.trans hgl.1))] at hlog
    have h₁ := (le_div_iff₀ (pow_pos hpos 3)).1 hex
    change 48*s^3 ≤ Real.exp s at h₁
    change Real.log j ≤ s^3 at hlog
    have h₂ : s ≤ γ*(envelopeCritical*s)^2 := by
      have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).1 hgs) hpos.le
      dsimp only [g] at H
      linarith only [H]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply le_trans _ hh
    rw [← div_eq_inv_mul, inv_eq_one_div,
      div_le_div_iff₀ (zero_lt_one.trans hj') ((zero_lt_one.trans hj').trans_le hgl.1)]
    have he : 48*Real.log j ≤ Real.exp (γ*(envelopeCritical*s)^2) :=
      (by linarith only [hlog,h₁] : 48*Real.log j ≤ Real.exp s).trans (Real.exp_le_exp.mpr h₂)
    change _ ≤ Real.exp (γ*(envelopeCritical*s)^2)*_
    linarith only [hgl.2,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg j (α := ℝ))]
  have hsum : (∑' j, mu {w | p j < polyMax (coefficients w) (N j)}) ≠ ∞ := by
    apply tsum_measure_ne_top_of_summable_real
    apply (Real.summable_exp_neg_nat.mul_left 8).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 2] with j hj
    have hpos : (0:ℝ) < N j := Nat.cast_pos.2 (sparseDegree_pos j)
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    apply (prefix_tail (N j) (u := p j) (by dsimp [p]; positivity)).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (by norm_num)
    dsimp only [p]; rw [mul_pow,Real.sq_sqrt hpos.le,div_le_iff₀ (by positivity)]
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.2 hj') (Nat.cast_nonneg j)) hpos.le]
  have prefixBound : ∀ᶠ j : ℕ in atTop, p j ≤ elementaryLowerScale (N (j+1)) := by
    filter_upwards [hNt.eventually (log_power_le_radius envelopeCritical (δ := 1) zero_lt_one),
      (hl.comp hNt).eventually_gt_atTop 0,eventually_ge_atTop 8] with j hr hy hj
    let y : ℝ := N (j+1)
    let x : ℝ := N j
    change 0 < Real.log y at hy
    rw [Real.rpow_neg_one] at hr
    have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
    have hgap : x*((j:ℝ)+2)^8 ≤ y := by
      dsimp only [x,y,N]; exact_mod_cast sparseDegree_gap j
    have hx : 0 < x := Nat.cast_pos.mpr (sparseDegree_pos j)
    have hroot := sqrt_gap hx.le (Nat.cast_nonneg (N (j+1))) hgap
    have hlog : Real.log y ≤ 8*((j:ℝ)+2)^2 := by
      change Real.log (sparseDegree (j+1)) ≤ _
      rw [sparseDegree_log]; push_cast
      have H := Real.log_le_sub_one_of_pos (by positivity : 0 < (j:ℝ)+1+2)
      nlinarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ 8*((j:ℝ)+1+1) by positivity)]
    have hpow : (j:ℝ)*Real.log y ≤ ((j:ℝ)+2)^4 := by
      have H : 8*(j:ℝ) ≤ ((j:ℝ)+2)^2 := by nlinarith only [hj',sq_nonneg ((j:ℝ)-2)]
      nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j),
        mul_le_mul_of_nonneg_right H (sq_nonneg ((j:ℝ)+2))]
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg y))
    change p j ≤ Real.sqrt y*(Real.log y)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ hy]
    change j*Real.sqrt x*Real.log y ≤ Real.sqrt y
    linarith only [mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg x),hroot]
  filter_upwards [ae_frequently_polyMax_le_of_block_sums N hN b p hdiv hsum] with w hw
  apply hNt.frequently
  apply (hw.and_eventually (prefixBound.and ((hl.comp hDt).eventually_ge_atTop 1))).mono
  rintro j ⟨hit,old,large⟩
  have H := threshold_half_le envelopeCritical_pos large (hmn j) (hdouble j)
  have hcancel : Real.exp envelopeCritical*Real.exp (-envelopeCritical) = 1 := by
    rw [← Real.exp_add]; simp
  change polyMax (coefficients w) (N (j+1)) ≤ _
  apply hit.trans
  change p j + c*elementaryLowerScale (D j) ≤ _
  change (Real.exp (-envelopeCritical)/2)*elementaryLowerScale (D j) ≤
    elementaryLowerScale (N (j+1))/2 at H
  have H' := mul_le_mul_of_nonneg_left H (mul_pos hc (Real.exp_pos envelopeCritical)).le
  calc
    _ ≤ elementaryLowerScale (N (j+1)) + c*Real.exp envelopeCritical *
          elementaryLowerScale (N (j+1)) := by
      apply add_le_add old
      calc
        _ = 2*(c*Real.exp envelopeCritical*((Real.exp (-envelopeCritical)/2)*
              elementaryLowerScale (D j))) := by
                linear_combination -c*elementaryLowerScale (D j)*hcancel
        _ ≤ _ := by linarith only [H']
    _ = _ := by simp only [Function.comp_apply]; ring

end Erdos.Problem524
