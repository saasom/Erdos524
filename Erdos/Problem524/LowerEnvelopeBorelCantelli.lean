module

public import Erdos.Problem524.TwoEndpointTransfer
public import Erdos.Problem520.HarperBlockIndependence
public import Mathlib.Probability.BorelCantelli

/-!
# Erdos/Problem524/LowerEnvelopeBorelCantelli.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Erdos.Problem1144
open scoped ENNReal

namespace Erdos.Problem524

/-- The finite coefficient event used for a fresh polynomial, before multiplication
by its shift monomial. Closedness handles the continuum of test points. -/
def polynomialBox (n : ℕ) (b : ℝ) : Set (Fin n → ℝ) :=
  {v | ∀ x ∈ Icc (-1:ℝ) 1, |∑ i, v i * x^(i.val+1)| ≤ b}

theorem isClosed_polynomialBox (n : ℕ) (b : ℝ) : IsClosed (polynomialBox n b) := by
  simp only [polynomialBox, setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

private def blockCoords (m h : ℕ) (w : Omega) (i : Fin h) := eps w (m+i.val)

private theorem blockLaw (m h : ℕ) : MeasurePreserving (blockCoords m h) mu
    (Measure.pi fun _ : Fin h => candidateRademacherLaw) :=
  signBlockLaw _ fun _ _ hij => Fin.ext (Nat.add_left_cancel hij)

private theorem block_event (m h : ℕ) (b : ℝ) (w : Omega) :
    blockCoords m h w ∈ polynomialBox h b ↔
      polyMax (fun k => coefficients w (m+k)) h ≤ b := by
  rw [polyMax_le_iff]
  unfold polynomialBox blockCoords poly
  simp only [mem_setOf_eq, coefficients, ← Nat.add_assoc,
    Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  simp_rw [← Fin.sum_univ_eq_sum_range]

/-- Remainder blocks and initial segments have exactly the same finite law. -/
theorem measure_block_polyMax (m h : ℕ) (b : ℝ) :
    mu {w | polyMax (fun k => coefficients w (m+k)) h ≤ b} =
      mu {w | polyMax (coefficients w) h ≤ b} := by
  have law (s : ℕ) := (blockLaw s h).measure_preimage
    (isClosed_polynomialBox h b).measurableSet.nullMeasurableSet
  simpa only [preimage, block_event, Nat.zero_add] using (law m).trans (law 0).symm

/-- An increasing sequence of cut points partitions sign coordinates into disjoint
half-open intervals. Divergence can be tested using ordinary unshifted polynomials. -/
theorem ae_frequently_small_fresh_block (N : ℕ → ℕ) (hN : StrictMono N) (b : ℕ → ℝ)
    (hdiv : (∑' j, mu {w | polyMax (coefficients w) (N (j+1) - N j) ≤ b j}) = ∞) :
    ∀ᵐ w ∂mu, ∃ᶠ j in atTop,
      polyMax (fun k => coefficients w (N j + k)) (N (j+1) - N j) ≤ b j := by
  let h := fun j => N (j+1) - N j
  let q : ((j : ℕ) × Fin (h j)) → ℕ := fun p => N p.1 + p.2.val
  have hlt (j : ℕ) (i : Fin (h j)) : q ⟨j,i⟩ < N (j+1) := by
    have hi := i.isLt
    dsimp [h] at hi
    dsimp [q]
    omega
  have hinj : Function.Injective q := by
    rintro ⟨j,i⟩ ⟨k,l⟩ he
    have sep (a c : ℕ) (u : Fin (h a)) (v : Fin (h c)) (hac : a < c) :
        q ⟨a,u⟩ < q ⟨c,v⟩ :=
      (hlt a u).trans_le ((hN.monotone hac).trans (Nat.le_add_right ..))
    rcases lt_trichotomy j k with hj | rfl | hk
    · exact ((sep j k i l hj).ne he).elim
    · exact congrArg (Sigma.mk j) (Fin.ext (Nat.add_left_cancel he))
    · exact ((sep k j l i hk).ne he.symm).elim
  have hind : iIndepFun (fun j => blockCoords (N j) (h j)) mu :=
    Erdos.Problem520.iIndepFun_piCurry_of_iIndepFun
      (fun p w => eps w (q p)) (fun p => measurable_eps _) (iIndepFun_eps.precomp hinj)
  let E := fun j => blockCoords (N j) (h j) ⁻¹' polynomialBox (h j) (b j)
  have hm j : MeasurableSet (E j) :=
    (blockLaw ..).measurable (isClosed_polynomialBox ..).measurableSet
  have hi : iIndepSet E mu := (iIndepSet_iff_meas_biInter hm).2 fun s =>
    hind.meas_biInter fun j _ => ⟨_, (isClosed_polynomialBox ..).measurableSet, rfl⟩
  have he j : mu (E j) = mu {w | polyMax (coefficients w) (h j) ≤ b j} := by
    simpa only [E, preimage, block_event] using measure_block_polyMax (N j) (h j) (b j)
  have htop : (∑' j, mu (E j)) = ∞ := by simpa only [he] using hdiv
  have hits := (mem_ae_iff_prob_eq_one (.measurableSet_limsup hm)).2
    (measure_limsup_eq_one hm hi htop)
  filter_upwards [hits] with w hw
  exact (mem_limsup_iff_frequently_mem.mp hw).mono fun j hj => (block_event ..).1 hj

/-- First Borel–Cantelli for exclusion on full dyadic degree intervals. -/
theorem ae_eventually_polyMax_ge_of_dyadic_sum (b : ℕ → ℝ)
    (hs : (∑' k : ℕ, mu {w | ∃ n : ℕ, 2^k ≤ n ∧ n < 2^(k+1) ∧
      polyMax (coefficients w) n < b n}) ≠ ∞) :
    ∀ᵐ w ∂mu, ∀ᶠ n in atTop, b n ≤ polyMax (coefficients w) n := by
  filter_upwards [ae_eventually_notMem hs] with w hw
  obtain ⟨K,hK⟩ := eventually_atTop.1 hw
  refine eventually_atTop.2 ⟨2^K, fun n hn => le_of_not_gt fun h => ?_⟩
  have hp : 0 < n := (pow_pos (by decide : 0 < 2) K).trans_le hn
  exact hK (Nat.log 2 n) (Nat.le_log_of_pow_le (by decide) hn)
    ⟨n, Nat.pow_log_le_self 2 hp.ne', Nat.lt_pow_succ_log_self (by decide) n, h⟩

/-- Sparse hits survive the old prefix if prefix overruns have summable probability. -/
theorem ae_frequently_polyMax_le_of_block_sums (N : ℕ → ℕ) (hN : StrictMono N)
    (b p : ℕ → ℝ)
    (hdiv : (∑' j, mu {w | polyMax (coefficients w) (N (j+1) - N j) ≤ b j}) = ∞)
    (hs : (∑' j, mu {w | p j < polyMax (coefficients w) (N j)}) ≠ ∞) :
    ∀ᵐ w ∂mu, ∃ᶠ j in atTop, polyMax (coefficients w) (N (j+1)) ≤ p j + b j := by
  filter_upwards [ae_frequently_small_fresh_block N hN b hdiv, ae_eventually_notMem hs]
    with w hf hp
  apply (hf.and_eventually hp).mono
  intro j hj
  have bound := polyMax_add_block_le (coefficients w) (N j) (N (j+1) - N j)
  rw [Nat.add_sub_of_le (hN.monotone (Nat.le_succ j))] at bound
  exact bound.trans (add_le_add (le_of_not_gt hj.2) hj.1)

end Erdos.Problem524
