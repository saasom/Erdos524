module

public import Erdos.Problem524.ContinuumComparison
public import Erdos.Problem524.GaussianEndpointPairing
public import Erdos.Problem524.LowerEnvelopeComparison

/-!
# Erdos/Problem524/SingleDegreeTransfer.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Erdos.Problem1144

namespace Erdos.Problem524

/-- Pull the full two-endpoint sign event back to the original coin sequence. -/
theorem measure_jointEndpointBox_sign {n : ℕ} (hn : 0 < n) (r : ℝ) :
    (Measure.pi fun _ : Fin n => candidateRademacherLaw).real (jointEndpointBox n r) =
      mu.real {w | polyMax (coefficients w) n ≤ r * Real.sqrt n} := by
  have hm : MeasurableSet (jointEndpointBox n r) := by
    apply IsClosed.measurableSet
    simp only [jointEndpointBox, setOf_forall]
    iterate 4 apply isClosed_iInter; intro _
    exact isClosed_le (by unfold finiteGaussPoly; fun_prop) continuous_const
  have law := signBlockLaw (n := n) Fin.val Fin.val_injective
  have hp := congrArg ENNReal.toReal (law.measure_preimage hm.nullMeasurableSet)
  rw [← show mu.real ((fun w (i : Fin n) => eps w i.val) ⁻¹' jointEndpointBox n r) =
      (Measure.pi fun _ : Fin n => candidateRademacherLaw).real (jointEndpointBox n r) from hp]
  congr 1
  ext w
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have eqn (σ t : ℝ) :
      finiteGaussPoly n (fun i => σ^(i.val+1)*eps w i.val) t =
        poly (coefficients w) n (σ * Real.exp (-t/n)) / Real.sqrt n := by
    rw [poly_endpoint_div_sqrt]
    simp [coefficients, mul_comm]
  change (∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0, _ ≤ r) ↔ _
  simp_rw [eqn, abs_div, abs_of_pos hs]
  constructor
  · intro h
    apply (div_le_iff₀ hs).1
    rw [polyMax_div_sqrt_eq_max_endpoints _ hn]
    exact max_le (ciSup_le fun t => h 1 (by norm_num) t t.2)
      (ciSup_le fun t => h (-1) (by norm_num) t t.2)
  · intro h σ hσ t ht
    apply (div_le_iff₀ hs).2
    apply (abs_poly_le_polyMax _ _ _).trans h
    apply abs_le.mp
    rw [abs_mul, hσ, one_mul, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (Nat.cast_nonneg _))

private theorem change_one_degree (w : Omega) (k : ℕ) :
    |polyMax (coefficients w) (k+1) - polyMax (coefficients w) k| ≤ 1 := by
  have point (x : ℝ) (hx : x ∈ Icc (-1) 1) :
      |coefficients w (k+1) * x^(k+1)| ≤ 1 := by
    simp only [coefficients, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, abs_mul, abs_eps,
      one_mul, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
  have hi : polyMax (coefficients w) (k+1) ≤ polyMax (coefficients w) k + 1 := by
    apply (polyMax_le_iff ..).2
    intro x hx
    rw [poly_succ]
    exact (abs_add_le ..).trans (add_le_add (abs_poly_le_polyMax _ _ hx) (point x hx))
  have lo : polyMax (coefficients w) k ≤ polyMax (coefficients w) (k+1) + 1 := by
    apply (polyMax_le_iff ..).2
    intro x hx
    have H := abs_sub_le (poly (coefficients w) (k+1) x) 0 (coefficients w (k+1) * x^(k+1))
    simp only [sub_zero, zero_sub, abs_neg] at H
    rw [poly_succ, add_sub_cancel_right] at H
    apply H.trans
    rw [← poly_succ]
    exact add_le_add (abs_poly_le_polyMax _ _ hx) (point x hx)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The normalized radius is eventually between 1/log n and 1 for every fixed
positive coefficient and radius multiplier. -/
private theorem radius_bounds {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, let r := c*Real.exp (-a*envelopeScale n)
      1 ≤ r * Real.log n ∧ r ≤ 1 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hll := Real.tendsto_log_atTop.comp hl
  filter_upwards [envelopeScale_grows.eventually_ge_atTop (a+1),
    envelopeScale_grows.eventually_ge_atTop (-Real.log c),
    (envelopeScale_grows.const_mul_atTop ha).eventually_ge_atTop (Real.log c),
    hl.eventually_gt_atTop 0, hll.eventually_gt_atTop 0] with n hs hd hu ht hll'
  dsimp only [Function.comp_apply] at ht hll'
  have hp : 1 ≤ envelopeScale n := by linarith
  have hcube : envelopeScale n ^ 3 = Real.log (Real.log n) := by
    unfold envelopeScale
    rw [← Real.rpow_mul_natCast hll'.le]
    norm_num
  have hlarge : a*envelopeScale n - Real.log c ≤ Real.log (Real.log n) := by
    rw [← hcube]
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (sq_nonneg (envelopeScale n)),
      mul_nonneg (sub_nonneg.2 hs) (le_trans zero_le_one hp)]
  dsimp only
  nth_rw 1 [← Real.exp_log hc]
  rw [← Real.exp_add, ← Real.exp_log ht, ← Real.exp_add, Real.one_le_exp_iff]
  constructor
  · linarith
  · rw [← Real.exp_log hc, ← Real.exp_add, Real.exp_le_one_iff]
    linarith

private theorem gaussian_ball_mono (m : ℕ) {x y : ℝ} (h : x ≤ y) :
    finiteGaussSmallBall m x ^ 2 ≤ finiteGaussSmallBall m y ^ 2 := by
  unfold finiteGaussSmallBall
  apply pow_le_pow_left₀ measureReal_nonneg _ 2
  exact measureReal_mono (fun _ hg t ht => (hg t ht).trans h) (measure_ne_top _ _)

/-- Numerical error for a regular mesh at time cutoff 4t⁴ with spacing
1/(16t²). At t = log n its test count is at most 2(64t⁶+1). -/
private theorem comparison_error_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ N : ℝ, Real.exp t ≤ 2*N → N ≤ Real.exp t →
      ∀ s b : ℝ, 1 ≤ 2*s*t → s ≤ b →
      let T := 4*t^4
      let d := 1/(16*t^2)
      let M := ⌊T/d⌋₊ + 1
      C * ((2*M:ℝ)/s)^4 / N + 2*(N+1)*(2*Real.exp (-t^2/2) + 2*Real.exp (-b^2*T)) +
        N*Real.exp (-t^2/2) ≤ Real.exp (-(1/2:ℝ)*t) := by
  have growth := (tendsto_exp_mul_div_rpow_atTop 28 (1/2) (by norm_num)).eventually_ge_atTop
    (4*C*260^4)
  filter_upwards [growth, eventually_ge_atTop (128:ℝ)] with t hg ht
  intro N hN hN' s b hst hsb T d M
  have ht1 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  have hp : 0 < N := by linarith [Real.exp_pos t]
  have hs : 0 < s := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h htp.le]
  change 4*C*260^4 ≤ Real.exp (1/2*t) / t^(28:ℝ) at hg
  rw [show (28:ℝ) = (28:ℕ) by norm_num, Real.rpow_natCast, le_div_iff₀ (pow_pos htp _)] at hg
  have hM : (M:ℝ) ≤ 65*t^6 := by
    have hratio : T/d = 64*t^6 := by dsimp [T,d]; rw [div_div_eq_mul_div]; ring
    dsimp [M]
    rw [hratio, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ 64*t^6), one_le_pow₀ ht1 (n := 6)]
  have harr : (2*M:ℝ)/s ≤ 260*t^7 := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_left hst (show 0 ≤ 130*t^6 by positivity)]
  have hpoly : C * ((2*M:ℝ)/s)^4 / N ≤ Real.exp (-(1/2:ℝ)*t)/2 := by
    apply (div_le_iff₀ hp).2
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harr 4) hC
    have he : Real.exp (-(1/2:ℝ)*t) * Real.exp t = Real.exp (1/2*t) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [mul_le_mul_of_nonneg_left hN (Real.exp_pos (-(1/2:ℝ)*t)).le]
  have htail : Real.exp (-b^2*T) ≤ Real.exp (-t^2/2) := by
    apply Real.exp_le_exp.2
    dsimp [T]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsb 2) (pow_nonneg htp.le 4),
      mul_le_mul_of_nonneg_right
      (one_le_pow₀ hst (n := 2)) (sq_nonneg t), sq_nonneg (s*t^2)]
  have htail' : Real.exp (-t^2/2) ≤ Real.exp (-2*t) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg htp.le (show 0 ≤ t-4 by linarith)]
  have he : Real.exp t * Real.exp (-2*t) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hy : 18 * Real.exp (-t) ≤ Real.exp (-(1/2:ℝ)*t)/2 := by
    have eqn : Real.exp (-(1/2:ℝ)*t) = Real.exp (-t)*Real.exp (t/2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [eqn]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/2)) (Real.exp_pos (-t)).le,
      mul_nonneg (Real.exp_pos (-t)).le (show 0 ≤ t/2-36 by linarith)]
  have big : 2*(N+1) ≤ 4*Real.exp t := by linarith [Real.add_one_le_exp t]
  have small : 2*Real.exp (-t^2/2) + 2*Real.exp (-b^2*T) ≤ 4*Real.exp (-2*t) := by linarith
  nlinarith [mul_le_mul big small (by positivity) (by positivity),
    mul_le_mul hN' htail' (by positivity) (by positivity), Real.exp_pos (-t)]

private theorem rounding_bounds {n N t r η : ℝ} (hp : 0 < N) (hn₁ : N ≤ n) (hn₂ : n ≤ N + 1)
    (hhalf : n ≤ 2 * N) (ht1 : 1 ≤ t) (hr : 0 < r) (hr₁ : r ≤ 1) (hη : 0 < η)
    (growth : 512 * t ^ 4 ≤ n) (hsl : 1 ≤ η * r * t) :
    t/Real.sqrt N ≤ η*r ∧ 1 ≤ η*r*Real.sqrt N ∧ Real.sqrt n ≤ (1+η)*Real.sqrt N := by
  have hs := Real.sqrt_pos.2 hp
  have htp : 0 < t := by linarith
  have hroot : 16*t^2 ≤ Real.sqrt N := by
    apply (sq_le_sq₀ (by positivity) hs.le).1
    nlinarith [Real.sq_sqrt hp.le]
  have small : t / Real.sqrt N ≤ η*r := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_left hroot (mul_nonneg hη.le hr.le),
      mul_le_mul_of_nonneg_right hsl htp.le]
  have herr : 1 ≤ η*r * Real.sqrt N :=
    (show 1 ≤ t by linarith).trans ((div_le_iff₀ hs).1 small)
  have hrn : Real.sqrt n ≤ (1+η)*Real.sqrt N := by
    have hbase : Real.sqrt n ≤ Real.sqrt N + 1 := by
      nlinarith [Real.sq_sqrt (hp.trans_le hn₁).le, Real.sq_sqrt hp.le, Real.sqrt_nonneg (n:ℝ)]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη.le hr₁) hs.le
    linarith only [hbase,hmul,herr]
  exact ⟨small,herr,hrn⟩

/-- Two independent half-degree Gaussian profiles control every single degree,
including odd degrees. The additive error is at most n⁻¹ᐟ² eventually. -/
theorem twoEndpointComparison_relative {a c ρ : ℝ} (ha : 0 < a) (hc : 0 < c) (hρ : 0 < ρ)
    (hρ' : ρ < 1) : ∀ᶠ n : ℕ in atTop,
      let r := c * Real.exp (-a * envelopeScale n)
      let P := mu.real {w | polyMax (coefficients w) n ≤ c * envelopeThreshold a n}
      let e := Real.exp (-(1/2:ℝ)*Real.log n)
      finiteGaussSmallBall (n/2) ((1-ρ)*r)^2 - e ≤ P ∧
        P ≤ finiteGaussSmallBall (n/2) ((1+ρ)*r)^2 + e := by
  let η := ρ/8
  have hη : 0 < η := by dsimp [η]; positivity
  have hρη : ρ = 8*η := by dsimp [η]; ring
  have hη' : η < 1/8 := by dsimp [η]; linarith
  obtain ⟨C,hC,mesh⟩ := continuum_endpoint_comparison hη
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (Real.tendsto_exp_div_pow_atTop 4).comp hl
  filter_upwards [radius_bounds ha hc, hl.eventually (comparison_error_budget C hC),
    hg.eventually_ge_atTop 512, hl.eventually_ge_atTop 128, eventually_ge_atTop 128,
    radius_bounds ha (mul_pos hη hc)]
    with n hrad budget growth ht hn hslack
  let m := n/2
  let N := m*2
  let t := Real.log n
  let r := c * Real.exp (-a*envelopeScale n)
  have hnp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hexp : Real.exp t = n := Real.exp_log hnp
  have ht' : 128 ≤ t := ht
  have ht1 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  have hr : 0 < r := mul_pos hc (Real.exp_pos _)
  have hrt : 1 ≤ r*t := hrad.1
  have hNn : N ≤ n := by dsimp [N,m]; omega
  have hnN : n ≤ N+1 := by dsimp [N,m]; omega
  have hN : 0 < N := by omega
  have hn₁ : (N:ℝ) ≤ n := Nat.cast_le.2 hNn
  have hn₂ : (n:ℝ) ≤ N+1 := by exact_mod_cast hnN
  have hp : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hs := Real.sqrt_pos.2 hp
  have hsn : Real.sqrt (N:ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt hn₁
  have hhalf : (n:ℝ) ≤ 2*N := by exact_mod_cast (by omega : n ≤ 2*N)
  change 512 ≤ Real.exp t / t^4 at growth
  rw [hexp, le_div_iff₀ (pow_pos htp _)] at growth
  have hsl : 1 ≤ η*r*t := by simpa only [r,t,mul_assoc] using hslack.1
  obtain ⟨small,herr,hrn⟩ := rounding_bounds hp hn₁ hn₂ hhalf ht1 hr hrad.2 hη growth hsl
  have hdiff (w : Omega) : |polyMax (coefficients w) n - polyMax (coefficients w) N| ≤ 1 := by
    rcases (show n = N ∨ n = N+1 by omega) with h | h
    · simp [h]
    · rw [h]
      exact change_one_degree w N
  let T := 4*t^4
  let d := 1/(16*t^2)
  let M := ⌊T/d⌋₊ + 1
  let b := fun s : ℝ => (1+η)*s
  let E := fun s : ℝ => C*((2*M:ℝ)/s)^4 / N +
    2*(N+1)*(2*Real.exp (-t^2/2) + 2*Real.exp (-(b s)^2*T))
  let R := Measure.pi fun _ : Fin N => candidateRademacherLaw
  let G := Measure.pi fun _ : Fin N => gaussianReal 0 1
  let P := mu.real {w | polyMax (coefficients w) n ≤ c*envelopeThreshold a n}
  have mesh' (s : ℝ) (hp : 0 < s) :
      R.real (jointEndpointBox N s) ≤ G.real (jointEndpointBox N (b s+t*d)) + E s ∧
      G.real (jointEndpointBox N s) ≤ R.real (jointEndpointBox N (b s+t*d)) + E s :=
    mesh hN (T := T) (d := d) (by dsimp [T]; positivity) (by dsimp [d]; positivity) htp.le hp
  have error (s : ℝ) (h : r/2 ≤ s) :
      E s + (N:ℝ)*Real.exp (-t^2/2) ≤ Real.exp (-(1/2:ℝ)*t) :=
    budget N (by rwa [Real.exp_log hnp]) (by rwa [Real.exp_log hnp]) s (b s)
      (by nlinarith [mul_le_mul_of_nonneg_right h htp.le])
      (by dsimp [b]; nlinarith [mul_pos hη (by linarith : 0 < s)])
  have dsmall : t*d ≤ η*r := by
    dsimp [d]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hsl htp.le]
  have target : c * envelopeThreshold a n = r*Real.sqrt n := by
    dsimp [r,envelopeThreshold]; ring
  have H (s : ℝ) := gaussian_two_endpoint_comparison m s htp.le
  have hnrm : Real.sqrt (m*2:ℝ) = Real.sqrt (N:ℝ) := by simp [N]
  have hcount : 2*(m:ℝ) = (N:ℝ) := by simp [N, mul_comm]
  change finiteGaussSmallBall m ((1-ρ)*r)^2 - Real.exp (-(1/2:ℝ)*t) ≤ P ∧
    P ≤ finiteGaussSmallBall m ((1+ρ)*r)^2 + Real.exp (-(1/2:ℝ)*t)
  constructor
  · let s := (1-4*η)*r
    have hs' : 0 < s := mul_pos (by linarith only [hη,hη']) hr
    have hh := (H s).1
    change _ - _ ≤ G.real (jointEndpointBox N s) at hh
    rw [hnrm, hcount] at hh
    have pref : R.real (jointEndpointBox N (b s + t*d)) ≤ P := by
      rw [measure_jointEndpointBox_sign hN]
      apply measureReal_mono _ (measure_ne_top _ _)
      intro w hw
      change polyMax _ _ ≤ _ at hw ⊢
      have lower := (abs_le.1 (hdiff w)).2
      have hsize : b s + t*d ≤ (1-η)*r := by
        dsimp only [b,s]
        linarith only [dsmall,mul_nonneg (sq_nonneg η) hr.le, mul_pos hη hr]
      change polyMax _ _ ≤ c*envelopeThreshold a n
      rw [target]
      have hmul := mul_le_mul_of_nonneg_right hsize hs.le
      have hrr := mul_le_mul_of_nonneg_left hsn hr.le
      linarith only [lower,herr,hmul,hrr,hw]
    have mono := gaussian_ball_mono m (show (1-ρ)*r ≤ s-t/Real.sqrt N by
      rw [hρη]; dsimp only [s]; linarith only [small,mul_pos hη hr])
    have hslo : r/2 ≤ s := by
      dsimp only [s]; linarith only [mul_le_mul_of_nonneg_right hη'.le hr.le]
    linarith only [mono, (mesh' s hs').2, error s hslo, hh, pref]
  · let s := (1+2*η)*r
    have hs' : 0 < s := mul_pos (by linarith only [hη,hη']) hr
    have pref : P ≤ R.real (jointEndpointBox N s) := by
      rw [measure_jointEndpointBox_sign hN]
      apply measureReal_mono _ (measure_ne_top _ _)
      intro w hw
      change polyMax _ _ ≤ c*envelopeThreshold a n at hw
      rw [target] at hw
      change polyMax _ _ ≤ s*Real.sqrt N
      have lower := (abs_le.1 (hdiff w)).1
      have hrr := mul_le_mul_of_nonneg_left hrn hr.le
      dsimp only [s]
      linarith only [lower,herr,hrr,hw]
    have hh := (H (b s+t*d)).2
    change G.real (jointEndpointBox N _) ≤ _ at hh
    rw [hnrm, hcount] at hh
    have mono := gaussian_ball_mono m (show b s+t*d+t/Real.sqrt N ≤ (1+ρ)*r by
      have hx := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hη.le (by linarith : η ≤ 1)) hr.le
      rw [hρη]; dsimp only [b,s]; linarith only [hx,small,dsmall,mul_pos hη hr])
    have hslo : r/2 ≤ s := by dsimp only [s]; linarith only [hr, mul_pos hη hr]
    linarith only [mono, (mesh' s hs').1, error s hslo, hh, pref]

theorem twoEndpointComparison : TwoEndpointComparison := by
  intro a c ha hc
  filter_upwards [twoEndpointComparison_relative ha hc (by norm_num : (0:ℝ) < 1/2)
    (by norm_num)] with n h
  dsimp only at h ⊢
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  refine ⟨h.1, h.2.trans (add_le_add_left (gaussian_ball_mono _ ?_) _)⟩
  have hr := mul_pos hc (Real.exp_pos (-a*envelopeScale n))
  linarith

end Erdos.Problem524
