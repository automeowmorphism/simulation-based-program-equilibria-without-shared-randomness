module

public import SimProgramEq.Defs

@[expose] public section

open MeasureTheory
open scoped Classical unitInterval

noncomputable section
namespace Uncorrelated

variable {m : ℕ} {A : Player m → Type} [∀ i, Fintype (A i)]

/-- The probabilities of the actions. -/
def lawOf (X : (i : Player m) → Tape → A i) : Rows A :=
  fun i a ↦ tapeLaw.real {r | X i r = a}

/-- Independent tapes give the payoff of the independent action laws. -/
lemma expectedUtility_eq (G : Game A) (X : (i : Player m) → Tape → A i)
    (hX : ∀ i a, MeasurableSet {r | X i r = a}) (i : Player m) :
    expectedUtility G X i = productPay G (lawOf X) i := by
  have hS : ∀ a : Actions A, {r : Player m → Tape | (fun j ↦ X j (r j)) = a} =
      Set.univ.pi fun j ↦ {r | X j r = a j} := by
    intro a; ext r; simp [funext_iff, Set.mem_pi]
  have hm : ∀ a : Actions A, MeasurableSet {r : Player m → Tape | (fun j ↦ X j (r j)) = a} := by
    intro a; rw [hS]; exact MeasurableSet.univ_pi fun j ↦ hX j (a j)
  have h1 : ∀ r : Player m → Tape, G.u (fun j ↦ X j (r j)) i =
      ∑ a : Actions A, {r : Player m → Tape | (fun j ↦ X j (r j)) = a}.indicator
        (fun _ ↦ G.u a i) r := by
    intro r
    rw [Finset.sum_eq_single (fun j ↦ X j (r j))]
    · simp
    · intro a _ ha
      exact Set.indicator_of_notMem (fun h ↦ ha (Eq.symm h)) _
    · simp
  unfold expectedUtility productPay
  simp_rw [h1]
  rw [integral_finsetSum _ fun a _ ↦ (integrable_const _).indicator (hm a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator_const _ (hm a), hS, smul_eq_mul, mul_comm]
  congr 1
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

lemma sum3 (f : (Fin 3 → Bool) → ℝ) : ∑ a, f a =
    f ![true, true, true] + f ![true, true, false] + f ![true, false, true] +
    f ![true, false, false] + f ![false, true, true] + f ![false, true, false] +
    f ![false, false, true] + f ![false, false, false] := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 2 ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 1 ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Matrix.vecCons, Matrix.vecEmpty, Equiv.coe_fn_mk, Fintype.sum_bool,
    Fintype.sum_unique, ← add_assoc]
  congr!

lemma sum2 (f : (Fin 2 → Bool) → ℝ) : ∑ a, f a =
    f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 1 ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Matrix.vecCons, Matrix.vecEmpty, Equiv.coe_fn_mk, Fintype.sum_bool,
    Fintype.sum_unique, ← add_assoc]
  congr!

/-- The payoffs of game B, for rows that sum to one. -/
lemma payB (p : Rows (Binary 3)) (h : ∀ i, p i false = 1 - p i true) :
    productPay gameB p 0 = (2 * p 0 true - 1) * (1 - p 1 true) * (1 - p 2 true) +
      3 * (p 1 true + p 2 true) - 8 * (p 1 true * p 2 true) ∧
    productPay gameB p 1 = 1 - 2 * p 0 true - p 1 true - p 2 true ∧
    productPay gameB p 2 = - p 1 true - p 2 true := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold productPay
    refine (sum3 _).trans ?_
    simp only [show ∀ f : Player 2 → ℝ, ∏ j, f j = f 0 * f 1 * f 2 from Fin.prod_univ_three]
    simp [ gameB, h]
    ring

/-- The payoffs of game C, for rows that sum to one. -/
lemma payC (p : Rows (Binary 2)) (h : ∀ i, p i false = 1 - p i true) :
    productPay gameC p 0 = (2 * p 0 true - 1) * p 1 true ∧
    productPay gameC p 1 = (1 - 2 * p 0 true) * p 1 true - 2 * (1 - p 1 true) := by
  refine ⟨?_, ?_⟩ <;>
  · unfold productPay
    refine (sum2 _).trans ?_
    simp only [show ∀ f : Player 1 → ℝ, ∏ j, f j = f 0 * f 1 from Fin.prod_univ_two]
    simp [ gameC, h]
    ring

end Uncorrelated

end
