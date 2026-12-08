module

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Tactic.Linarith

/-!
# Erdos/Problem524/ReflectionMaximal.lean
-/

@[expose] public section

open MeasureTheory Set
open scoped Function

namespace Erdos.Problem524

/-- First-crossing reflection bound for partial sums. Each reflection preserves
the law and fixes the past through its crossing time. -/
theorem maximal_of_reflections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : ℕ → Ω → ℝ) (hS : ∀ j, Measurable (S j)) (n : ℕ) (u : ℝ)
    (hflip : ∀ k ≤ n, ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧
      (∀ w, ∀ {j}, j ≤ k → S j (f w) = S j w) ∧ (∀ w, S n (f w) + S n w = 2 * S k w)) :
    μ.real {w | ∃ k ≤ n, u ≤ |S k w|} ≤ 2 * μ.real {w | u ≤ |S n w|} := by
  classical
  let H := fun k => {w | u ≤ |S k w|}
  let E := fun k => H k ∩ (⋃ j ∈ Finset.range k, H j)ᶜ
  let F := fun k => E k ∩ H n
  have hm k : MeasurableSet (H k) := measurableSet_le measurable_const
    (hS k).abs
  have hf k : MeasurableSet (F k) := ((hm k).inter
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j).compl).inter (hm n)
  have hfirst {k : ℕ} {w : Ω} : w ∈ E k ↔ w ∈ H k ∧ ∀ j < k, w ∉ H j := by
    simp [E]
  have disj : Pairwise (Disjoint on F) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro w hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hfirst.1 hj.1).2 i h (hfirst.1 hi.1).1
    · exact (hfirst.1 hi.1).2 j h (hfirst.1 hj.1).1
  have refl (k : ℕ) (hk : k ≤ n) : μ.real (E k) ≤ 2 * μ.real (F k) := by
    obtain ⟨f, mp, keep, flip⟩ := hflip k hk
    have sub : E k ⊆ F k ∪ f ⁻¹' F k := by
      intro w hw
      by_cases hw' : w ∈ H n
      · exact Or.inl ⟨hw, hw'⟩
      right
      constructor
      · apply hfirst.2
        obtain ⟨hc, he⟩ := hfirst.1 hw
        refine ⟨?_, fun j hj => ?_⟩
        · change u ≤ |S k (f w)|
          rwa [keep w le_rfl]
        · change ¬ u ≤ |S j (f w)|
          rw [keep w hj.le]
          exact he j hj
      · change u ≤ |S n (f w)|
        have ht := abs_add_le (S n (f w)) (S n w)
        rw [flip, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
        have hc : u ≤ |S k w| := (hfirst.1 hw).1
        change ¬ u ≤ |S n w| at hw'
        linarith
    have mp := mp.measure_preimage
      (hf k).nullMeasurableSet
    have he : μ.real (f ⁻¹' F k) = μ.real (F k) := congrArg ENNReal.toReal mp
    exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (by rw [he, two_mul]))
  let J := Finset.range (n + 1)
  have cover : {w | ∃ k ≤ n, w ∈ H k} ⊆ ⋃ k ∈ J, E k := by
    rintro w ⟨k, hk, hw⟩
    have ex : ∃ j, w ∈ H j := ⟨k, hw⟩
    exact mem_iUnion₂.2 ⟨Nat.find ex, Finset.mem_range.2 (by
      have := Nat.find_min' ex hw
      omega), hfirst.2 ⟨Nat.find_spec ex, fun _ => Nat.find_min ex⟩⟩
  calc
    _ ≤ μ.real (⋃ k ∈ J, E k) := measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ J, μ.real (E k) := measureReal_biUnion_finset_le ..
    _ ≤ ∑ k ∈ J, 2 * μ.real (F k) := Finset.sum_le_sum fun k hk =>
      refl k (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
    _ = 2 * μ.real (⋃ k ∈ J, F k) := by
      rw [← Finset.mul_sum, measureReal_biUnion_finset (fun _ _ _ _ h => disj h)
        (fun k _ => hf k) (fun _ _ => measure_ne_top _ _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right))
      (by norm_num)

end Erdos.Problem524
