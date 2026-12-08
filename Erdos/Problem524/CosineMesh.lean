module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

/-!
# Erdos/Problem524/CosineMesh.lean
-/

@[expose] public section

open Complex Finset Set Metric
open scoped Real

namespace Erdos.Problem524

private noncomputable def polySum (d : ℕ) (a : ℕ → ℝ) (x : ℂ) : ℂ :=
  ∑ j ∈ range d, (a j : ℂ) * x ^ j

private theorem cosine_growth (d : ℕ) (a : ℕ → ℝ) {M : ℝ}
    (hM : ∀ x : ℝ, |x| ≤ 1 → ‖polySum d a x‖ ≤ M) (z : ℂ) :
    ‖polySum d a (Complex.cos z)‖ ≤ Real.exp (d * |z.im|) * M := by
  let Q := fun w : ℂ => ∑ j ∈ range d, (a j : ℂ) * w ^ (d - j) * ((w ^ 2 + 1) / 2) ^ j
  have hQ {w : ℂ} (hw : w ≠ 0) :
      Q w = w ^ d * polySum d a ((w + w⁻¹) / 2) := by
    simp only [Q, polySum, mul_sum]
    apply sum_congr rfl
    intro j hj
    have he : (w ^ 2 + 1) / 2 = w * ((w + w⁻¹) / 2) := by field_simp
    rw [he, mul_pow]
    have hpow : w ^ (d - j) * w ^ j = w ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hj).le]
    linear_combination (a j : ℂ) * ((w + w⁻¹) / 2) ^ j * hpow
  have hbound {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Q w‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1)
      (isBounded_ball) ((show Differentiable ℂ Q by dsimp [Q]; fun_prop).diffContOnCl)
    · intro y hy
      have hyn : ‖y‖ = 1 := by simpa [frontier_ball (0 : ℂ) one_ne_zero] using hy
      have hy0 : y ≠ 0 := by intro h; simp [h] at hyn
      rw [hQ hy0, norm_mul, norm_pow, hyn, one_pow, one_mul, Complex.inv_eq_conj hyn,
        Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
      exact hM y.re ((Complex.abs_re_le_norm y).trans hyn.le)
    · simpa [closure_ball (0 : ℂ) one_ne_zero] using hw
  have half (v : ℂ) (hv : 0 ≤ v.im) :
      ‖polySum d a (Complex.cos v)‖ ≤ Real.exp (d * v.im) * M := by
    let w := Complex.exp (v * I)
    have hn : ‖w‖ = Real.exp (-v.im) := by simp [w, Complex.norm_exp]
    have h := hbound (w := w) (hn.trans_le (Real.exp_le_one_iff.mpr (by linarith)))
    have he : (w + w⁻¹) / 2 = Complex.cos v := by simp [w, Complex.cos, neg_mul, Complex.exp_neg]
    rw [hQ (Complex.exp_ne_zero _), he, norm_mul, norm_pow, hn, ← Real.exp_nat_mul] at h
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (d * v.im)).le
    rwa [← mul_assoc, ← Real.exp_add, show d * v.im + d * (-v.im) = 0 by ring, Real.exp_zero,
      one_mul] at hh
  by_cases hz : 0 ≤ z.im
  · simpa [abs_of_nonneg hz] using half z hz
  · simpa [abs_of_neg (lt_of_not_ge hz)] using half (-z) (by simpa using (le_of_not_ge hz))

/-- Cosine sampling of a polynomial with d coefficients. M intervals suffice
when the mesh spacing times the Bernstein derivative bound is at most 1/2. -/
theorem cosine_mesh_norming {d M : ℕ} (hd : 0 < d) (hM : 2 * Real.pi * Real.exp 1 * d ≤ M)
    (a : ℕ → ℝ) {b : ℝ}
    (hs : ∀ i : Fin (M + 1), |∑ j ∈ range d, a j * (Real.cos (Real.pi * i / M)) ^ j| ≤ b)
    (x : ℝ) (hx : |x| ≤ 1) : |∑ j ∈ range d, a j * x ^ j| ≤ 2 * b := by
  let f := fun z : ℂ => polySum d a (Complex.cos z)
  let p := fun x : ℝ => ∑ j ∈ range d, a j * x ^ j
  have hp (y : ℝ) : polySum d a y = (p y : ℂ) := by simp [polySum, p]
  have hf (θ : ℝ) : f θ = (p (Real.cos θ) : ℂ) := by rw [← hp, Complex.ofReal_cos]
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    (f := fun x => |p x|) (by dsimp [p]; fun_prop)
  have hymax (z : ℝ) (hz : |z| ≤ 1) : ‖polySum d a z‖ ≤ |p y| := by
    rw [hp, Complex.norm_real, Real.norm_eq_abs]
    exact hmax (abs_le.mp hz)
  have hfd : Differentiable ℂ f := by dsimp [f, polySum]; fun_prop
  have hD (θ : ℝ) : ‖deriv f (θ : ℂ)‖ ≤ Real.exp 1 * d * |p y| := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := (d : ℝ)⁻¹)
      (inv_pos.mpr hd') hfd.diffContOnCl (C := Real.exp 1 * |p y|) ?_).trans_eq (by
        rw [div_inv_eq_mul]; ring)
    intro z hz
    apply (cosine_growth d a hymax z).trans
    gcongr
    have hi := Complex.abs_im_le_norm (z - (θ : ℂ))
    rw [mem_sphere_iff_norm.mp hz] at hi
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
    simpa [hd'.ne'] using mul_le_mul_of_nonneg_left hi hd'.le
  let θ := Real.arccos y
  have ht : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hm : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  let i := ⌊θ * M / Real.pi⌋₊
  have hi := Nat.floor_le (show 0 ≤ θ * M / Real.pi by positivity [ht.1])
  have hnext := Nat.lt_floor_add_one (θ * M / Real.pi)
  have hiM : i ≤ M := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply hi.trans
    rw [div_le_iff₀ Real.pi_pos, mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_right ht.2 hm.le
  let t := Real.pi * i / M
  have hδ : ‖θ - t‖ ≤ Real.pi / M := by
    dsimp [t]
    change (i : ℝ) ≤ θ * M / Real.pi at hi
    change θ * M / Real.pi < i + 1 at hnext
    rw [le_div_iff₀ Real.pi_pos] at hi
    rw [div_lt_iff₀ Real.pi_pos] at hnext
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm).mpr (by linarith))),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hm]
    linarith
  have hder (x : ℝ) := (hfd x).hasDerivAt.comp_ofReal
  have hdiff := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (fun x _ => (hder x).differentiableAt)
    (fun x _ => (hder x).deriv ▸ hD x) (Set.mem_univ t) (Set.mem_univ θ)
  have hs' : ‖f t‖ ≤ b := by
    rw [hf, Complex.norm_real, Real.norm_eq_abs]
    exact hs ⟨i, by omega⟩
  have hstep : Real.exp 1 * d * (Real.pi / M) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hm]
    linarith only [hM]
  have hn := (norm_sub_norm_le (f θ) (f t)).trans (hdiff.trans
    (mul_le_mul_of_nonneg_left hδ (by positivity)))
  rw [hf θ, Complex.norm_real, Real.norm_eq_abs, show Real.cos θ = y from
    Real.cos_arccos hy.1 hy.2] at hn
  exact (hmax (abs_le.mp hx)).trans (by
    nlinarith [mul_le_mul_of_nonneg_right hstep (abs_nonneg (p y))])

end Erdos.Problem524
