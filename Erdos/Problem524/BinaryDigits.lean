module

public import Erdos.Problem1144.RademacherConcentration
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.OfDigits

/-!
# Erdos/Problem524/BinaryDigits.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Erdos.Problem1144
open scoped ENNReal BigOperators

namespace Erdos.Problem524

/-- Coordinate zero is the first digit. True encodes the lower half so that
the project's sign convention gives +1 on binary digit zero. -/
noncomputable def binaryCode (x : ℝ) : ℕ → Bool
  | 0 => decide (x < 1/2)
  | k+1 => binaryCode (if x < 1/2 then 2*x else 2*x-1) k
termination_by k => k

/-- The actual digit in base two, using the terminating expansion at dyadics. -/
noncomputable def binaryDigit (x : ℝ) (k : ℕ) : Fin 2 := if binaryCode x k then 0 else 1

theorem eps_binaryCode (x : ℝ) (k : ℕ) :
    eps (binaryCode x) k = (-1 : ℝ) ^ (binaryDigit x k).val := by
  cases h : binaryCode x k <;> simp [binaryDigit, eps, h]

theorem ofDigits_binaryDigit {x : ℝ} (hx : x ∈ Ico 0 1) : Real.ofDigits (binaryDigit x) = x := by
  have bound (n : ℕ) : ∀ y ∈ Ico (0:ℝ) 1,
      |Real.ofDigits (binaryDigit y) - y| ≤ (1/2 : ℝ)^n := by
    induction n with
    | zero =>
      intro y hy
      simpa using abs_sub_le_of_le_of_le (Real.ofDigits_nonneg _) (Real.ofDigits_le_one _)
        hy.1 hy.2.le
    | succ n ih =>
      intro y hy
      let z := if y < 1/2 then 2*y else 2*y-1
      have hz : z ∈ Ico 0 1 := by
        rcases hy with ⟨h1,h2⟩
        dsimp [z]; split <;> constructor <;> linarith
      have tail : (fun k => binaryDigit y (k+1)) = binaryDigit z := by
        funext k; simp [binaryDigit, binaryCode, z]
      rw [Real.ofDigits_eq_sum_add_ofDigits (binaryDigit y) 1, tail]
      simp only [Finset.sum_range_one, Real.ofDigitsTerm, Nat.cast_ofNat, zero_add, pow_one]
      have identity : (↑(binaryDigit y 0) : ℝ) * 2⁻¹ + 2⁻¹ * Real.ofDigits (binaryDigit z) - y =
          (Real.ofDigits (binaryDigit z) - z) * (1/2) := by
        by_cases h : y < 1/2
        · have hb : binaryDigit y 0 = 0 := by
            simp only [binaryDigit, binaryCode, h, decide_true, ite_true]
          rw [hb, show z = 2*y from ite_eq_left h]
          norm_num
          ring
        · have hb : binaryDigit y 0 = 1 := by
            simp only [binaryDigit, binaryCode, h, decide_false, Bool.false_eq_true, ite_false]
          rw [hb, show z = 2*y-1 from ite_eq_right h]
          norm_num
          ring
      rw [identity, abs_mul, pow_succ, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      gcongr
      exact ih z hz
  have hle := ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
    (fun n => bound n x hx)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private theorem measurable_digit (k : ℕ) : Measurable (fun x => binaryCode x k) := by
  induction k with
  | zero =>
    simp only [binaryCode]
    rw [show (fun x : ℝ => decide (x < 1/2)) = (fun x : ℝ => if x < 1/2 then true else false) from
      funext fun x => by simp]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  | succ k ih =>
    simp only [binaryCode]
    exact ih.comp (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) (by fun_prop))

theorem measurable_binaryCode : Measurable binaryCode :=
  Measurable.of_eval measurable_digit

private def prefixEvent (n : ℕ) (u : ℕ → Set Bool) : Set ℝ :=
  {x | x ∈ Ico 0 1 ∧ ∀ k < n, binaryCode x k ∈ u k}

private theorem measurable_prefix (n : ℕ) (u : ℕ → Set Bool) :
    MeasurableSet (prefixEvent n u) := by
  apply measurableSet_Ico.inter
  change MeasurableSet {x | ∀ k < n, binaryCode x k ∈ u k}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_digit i MeasurableSet.of_discrete

private theorem prefix_volume (n : ℕ) (u : ℕ → Set Bool) :
    volume (prefixEvent n u) = ∏ i ∈ Finset.range n, coin (u i) := by
  classical
  induction n generalizing u with
  | zero =>
    rw [show prefixEvent 0 u = Ico 0 1 by ext; simp [prefixEvent], Real.volume_Ico]
    simp
  | succ n ih =>
    let A := prefixEvent n (fun i => u (i+1))
    let L : Set ℝ := (fun x => 2*x) ⁻¹' A
    let R : Set ℝ := (fun x => 2*x-1) ⁻¹' A
    have splitE : prefixEvent (n+1) u =
        (if true ∈ u 0 then L else ∅) ∪ (if false ∈ u 0 then R else ∅) := by
      ext x
      have left (hx : x < 1/2) : x ∉ R := by
        intro h
        have hh := h.1.1
        change 0 ≤ 2*x-1 at hh
        linarith
      have right (hx : ¬x < 1/2) : x ∉ L := by
        intro h
        have hh := h.1.2
        change 2*x < 1 at hh
        linarith
      change (x ∈ Ico 0 1 ∧ ∀ k < n+1, binaryCode x k ∈ u k) ↔ _
      rw [Nat.forall_lt_succ_left]
      simp only [mem_union, mem_ite_empty_right]
      by_cases hx : x < 1/2
      · simp only [left hx, and_false, or_false, L, A, mem_preimage, prefixEvent,
          mem_ofPred_eq, mem_Ico, binaryCode, hx, ite_true, decide_true]
        grind
      · simp only [right hx, and_false, false_or, R, A, mem_preimage, prefixEvent,
          mem_ofPred_eq, mem_Ico, binaryCode, hx, ite_false, decide_false]
        grind
    have dis : Disjoint L R := Set.disjoint_left.mpr fun x hl hr => by
      have h1 := hl.1.2
      have h2 := hr.1.1
      change 2*x < 1 at h1
      change 0 ≤ 2*x-1 at h2
      linarith
    have volL : volume L = (1/2 : ℝ≥0∞) * volume A := by
      rw [show L = (fun x : ℝ => 2*x) ⁻¹' A from rfl, Real.volume_preimage_mul_left (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    have volR : volume R = (1/2 : ℝ≥0∞) * volume A := by
      change volume ((fun x : ℝ => 2*x) ⁻¹' ((fun y : ℝ => y + -1) ⁻¹' A)) = _
      rw [Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hmR : MeasurableSet R := (by fun_prop : Measurable (fun x : ℝ => 2*x-1))
      (measurable_prefix n _)
    rw [splitE, Finset.prod_range_succ', ← ih (fun i => u (i+1))]
    change _ = volume A * coin (u 0)
    by_cases ht : true ∈ u 0 <;> by_cases hf : false ∈ u 0 <;>
      simp [ht, hf, measure_union dis hmR, volL, volR, coin, add_mul, mul_comm]

theorem measurePreserving_binaryCode :
    MeasurePreserving binaryCode (volume.restrict (Ioo 0 1)) mu := by
  classical
  refine ⟨measurable_binaryCode, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  let n := s.sup id + 1
  have hs : s ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (s.le_sup (f := id) hi))
  let u := fun i => if i ∈ s then t i else univ
  have he : (binaryCode ⁻¹' (s : Set ℕ).pi t) ∩ Ico 0 1 = prefixEvent n u := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_pi, Finset.mem_coe, prefixEvent, mem_ofPred_eq]
    constructor
    · rintro ⟨h,hx⟩
      exact ⟨hx, fun i _ => by by_cases hi : i ∈ s <;> simp [u, hi, h i]⟩
    · rintro ⟨hx,h⟩
      exact ⟨fun i hi => by simpa [u, hi] using h i (Finset.mem_range.mp (hs hi)), hx⟩
  rw [restrict_Ioo_eq_restrict_Ico, Measure.map_apply measurable_binaryCode
    (.pi s.countable_toSet fun i _ => ht i), Measure.restrict_apply
      (measurable_binaryCode (.pi s.countable_toSet fun i _ => ht i)), he, prefix_volume]
  exact (Finset.prod_subset_one_on_sdiff hs (fun i hi => by
    simp only [u, ite_eq_right (Finset.mem_sdiff.mp hi).2, measure_univ])
    (fun i hi => by simp [u, hi])).symm

/-- Odd exponents change sign. The coordinate mask may have infinite support. -/
def flipMask (mask : ℕ → Bool) (w : Omega) : Omega := fun i => if mask i then !w i else w i

theorem measurePreserving_flipMask (mask : ℕ → Bool) : MeasurePreserving (flipMask mask) mu mu := by
  let f := fun i (b : Bool) => if mask i then !b else b
  have hm (i : ℕ) : Measurable (f i) := measurable_of_finite _
  refine ⟨Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  change (Measure.infinitePi fun _ : ℕ => coin).map (fun w i => f i (w i)) = _
  rw [Measure.infinitePi_map_pi _ hm]
  unfold mu
  congr 1
  funext i
  cases hi : mask i <;> simp [f, hi, coin_map_not]

/-- Coordinate i carries exponent i+1. -/
theorem eps_alternatingFlip (w : Omega) (i : ℕ) :
    eps (flipMask (fun j => decide (Odd (j+1))) w) i = (-1 : ℝ)^(i+1) * eps w i := by
  rcases Nat.even_or_odd (i+1) with h|h
  · simp [flipMask, eps, h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
  · cases hi : w i <;> simp [flipMask, eps, h, h.neg_one_pow, hi]

end Erdos.Problem524
