module

public import SimProgramEq.Law

@[expose] public section

/-!
# No profitable deviation

Against the punisher's program, every deviation that halts almost surely, and against which
the punisher halts almost surely, has expected payoff at most zero in normalized payoffs.
-/

open MeasureTheory Set SimProgramEq
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

lemma lawT_mem {A : Type} [Fintype A] {ψ : Tape → A}
    (hψ : ∀ a, MeasurableSet {r | ψ r = a}) :
    lawT ψ ∈ stdSimplex ℝ A := by
  refine ⟨fun a ↦ ENNReal.toReal_nonneg, ?_⟩
  simp only [lawT]
  rw [← ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _,
    ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr
      fun r (h : ψ r = a) (h' : ψ r = b) ↦ hab (h.symm.trans h')) (fun a _ ↦ hψ a)]
  have : (⋃ a ∈ (Finset.univ : Finset A), {r | ψ r = a}) = univ := by
    ext r; simp
  rw [this, measure_univ, ENNReal.toReal_one]

lemma lawT_samp {A : Type} [Fintype A] [Nonempty A] {w : A → ℝ} (hw : w ∈ stdSimplex ℝ A)
    (i : ℕ) : lawT (fun r ↦ samp w (r i)) = w := by
  funext a
  rw [lawT, μ_samp hw i a, ENNReal.toReal_ofReal (hw.1 a)]

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {π : Plan B A} (hπ : π.Good) {f : Tape → Option A} (hf : ∀ o, MeasurableSet {r | f r = o})
include hπ hf

lemma measurableSet_pout (b : B) : MeasurableSet {r | pout π f r = b} := by
  rw [pout_set_eq hπ]
  exact (MeasurableSet.iUnion fun t ↦ measurable_split ((measurableSet_Hp hπ hf t b).prod
    (measurableSet_firstSet (measurableSet_Mis hπ hf) t))).union (measurableSet_BaseSet hπ hf b)

lemma law_run (h0 : μ {x | f x = none} = 0) :
    law ((π.program hπ).run f) = lawT (pout π f) := by
  funext b
  simp only [law, lawT]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_query hπ h0 (hf none)] with r hr
  rw [run_eq_pout hπ r hr, Option.some_inj]

/-- **Section 4.** No deviation gains against the punisher's program. -/
theorem pay_le_zero (U : A → B → ℝ) {γ : ℝ}
    (hce : pay U (avg π.otail π.obase) (avg π.tail π.base) = 0)
    (hpun : ∀ t, ∀ d ∈ stdSimplex ℝ A,
      pay U (cut π.otail π.obase t d) (cut π.tail π.base (t + 1) (π.pun t)) ≤ -γ * π.otail t)
    (hγ : 0 < γ) (hN : 2 * (∑ a, ∑ b, |U a b|) ≤ π.N * γ) (hfh : Halts f) :
    pay U (law f) (law ((π.program hπ).run f)) ≤ 0 := by
  have h0 : μ {x | f x = none} = 0 := by
    rw [Halts, ae_iff] at hfh; simpa using hfh
  set a := mprob (Mis π f)
  have hM := measurableSet_Mis hπ hf
  have ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1 := mprob_mem hM
  set Λ := π.otail
  set c := π.obase
  set e := avg π.tail π.base
  set y : ℕ → B → ℝ := fun t ↦ cut π.tail π.base (t + 1) (π.pun t)
  set x : ℕ → A → ℝ := fun t ↦ law fun z ↦ f (condAt Λ t z)
  set X := law f
  have hfc : ∀ t (o : Option A), MeasurableSet {z | f (condAt Λ t z) = o} :=
    fun t o ↦ (hf o).preimage (measurable_condAt _ _)
  have hx : ∀ k, x k ∈ stdSimplex ℝ A := fun k ↦
    law_mem (hfc k) (condAt_null hπ.otail k (hf none) h0)
  have hX1 : X ∈ stdSimplex ℝ A := law_mem hf h0
  have hX : ∀ i, HasSum (fun k ↦ (Λ k - Λ (k + 1)) * x k i) (X i) :=
    law_hasSum hπ.otail hf
  have hsampc : ∀ k a, MeasurableSet {z : Tape | samp (c k) (z 1) = a} := fun k a ↦
    (measurableSet_samp_eq (hπ.obase k) a).preimage (measurable_pi_apply 1)
  have hcouple : ∀ k, ∀ y ∈ stdSimplex ℝ B, pay U (x k) y - pay U (c k) y ≤
      (2 * ∑ a, ∑ b, |U a b|) * a k := by
    intro k y hy
    have := pay_sub_le U (hfc k) (hsampc k) hy
    rwa [lawT_samp (hπ.obase k) 1] at this
  have hanti := hπ.tail.anti.antitone
  have hpos : ∀ t, 0 ≤ π.tail t := fun t ↦ (hπ.tail.pos t).le
  have hy : ∀ t, y t ∈ stdSimplex ℝ B := fun t ↦
    cut_mem hπ.tail.zero hanti hpos hπ.base _ (hπ.pun t)
  have he : e ∈ stdSimplex ℝ B := avg_mem hπ.tail.zero hanti hπ.tail.lim hpos hπ.base
  have hR : 0 ≤ 2 * ∑ a, ∑ b, |U a b| := by positivity
  have key := deviation_le U (hasSum_avg hπ.otail.anti.antitone
    (fun t ↦ (hπ.otail.pos t).le) hπ.obase) he hce hπ.otail.zero hπ.otail.anti.antitone
    hπ.otail.pos hx hX1 hX ha hcouple hy hpun hR hγ.le hN
  -- the law of the punisher's output
  set F := firstAt π.N a
  have hF : Summable F := summable_firstAt ha
  have hY : ∀ b, law ((π.program hπ).run f) b =
      ∑' t, F t * y t b + (1 - ∑' t, F t) * e b := by
    intro b
    rw [law_run hπ hf h0, lawT, toReal_μ_pout hπ hf b]
  set W : B → ℝ := fun b ↦ ∑ a, X a * U a b
  have hpayW : ∀ y : B → ℝ, pay U X y = ∑ b, y b * W b := fun y ↦ by
    rw [pay_eq_sum_right]
  have hF0 : ∀ t, 0 ≤ F t := firstAt_nonneg ha
  have hsum : ∀ b, Summable fun t ↦ F t * y t b * W b := by
    intro b
    refine Summable.of_norm_bounded (hF.mul_right |W b|) fun t ↦ ?_
    have h1 : |y t b| ≤ 1 := by
      rw [abs_of_nonneg ((hy t).1 b), ← (hy t).2]
      exact Finset.single_le_sum (fun i _ ↦ (hy t).1 i) (Finset.mem_univ b)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hF0 t)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hF0 t) h1) (abs_nonneg _)
  have hpay : pay U X (law ((π.program hπ).run f)) =
      ∑' t, F t * pay U X (y t) + (1 - ∑' t, F t) * pay U X e := by
    rw [hpayW, hpayW e]
    simp_rw [hY, hpayW, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← tsum_mul_right]
      rw [← Summable.tsum_finsetSum fun b _ ↦ hsum b]
      exact tsum_congr fun t ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hpay]
  exact key

end Simulationist
