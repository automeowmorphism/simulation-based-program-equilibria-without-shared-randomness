module

public import SimProgramEq.Three.Small

@[expose] public section

open MeasureTheory Filter
open scoped Classical unitInterval Topology

noncomputable section
namespace Uncorrelated

/-! ## No equilibrium -/

lemma lawOf_false {n : ℕ} {X : (j : Player n) → Tape → Binary (n + 1) j}
    (hX : ∀ i a, MeasurableSet {r | X i r = a}) (i : Player n) :
    lawOf X i false = 1 - lawOf X i true := by
  have h : {r | X i r = false} = {r | X i r = true}ᶜ := by
    ext r; simp
  change tapeLaw.real _ = 1 - tapeLaw.real _
  rw [h, measureReal_compl (hX i true)]
  simp

lemma lawOf_nonneg {n : ℕ} (X : (j : Player n) → Tape → Binary (n + 1) j) (i : Player n)
    (a : Bool) : 0 ≤ lawOf X i a := measureReal_nonneg

theorem not_supportedB : ¬ Supported gameB 0 := by
  rintro ⟨b, ⟨-, hhalt⟩, ⟨X, hX, hv⟩, heq⟩
  have hu : ∀ i, productPay gameB (lawOf X) i = 0 := fun i ↦ by
    rw [← expectedUtility_eq gameB X (fun i ↦ (hX i).1), hv]; rfl
  obtain ⟨h0, -, h2⟩ := payB _ (lawOf_false fun i ↦ (hX i).1)
  rw [hu] at h0 h2
  have p1 := lawOf_nonneg X 1 true
  have p2 := lawOf_nonneg X 2 true
  have e1 : lawOf X 1 true = 0 := by linarith
  have e2 : lawOf X 2 true = 0 := by linarith
  rw [e1, e2] at h0
  have e0 : lawOf X 0 true = 1 / 2 := by linarith
  choose Y hY hle using fun e ↦ heq 0 e (hhalt 0 e)
  obtain ⟨e, θ, hθ, hmove, hclose⟩ := small_deviation b hX 0 false true (by decide)
    (by rw [lawOf_false fun i ↦ (hX i).1, e0]; norm_num) Y hY (show (0 : ℝ) < 1 / 8 by norm_num)
  have c1 := hclose 1 (by decide) true
  have c2 := hclose 2 (by decide) true
  rw [e1, sub_zero, abs_of_nonneg (lawOf_nonneg _ _ _)] at c1
  rw [e2, sub_zero, abs_of_nonneg (lawOf_nonneg _ _ _)] at c2
  have hl := hle e
  rw [expectedUtility_eq gameB (Y e) (fun i ↦ (hY e i).1),
    (payB _ (lawOf_false fun i ↦ (hY e i).1)).1] at hl
  have hgt := hmove true
  simp only [ite_true, Bool.true_eq_false, ite_false, sub_zero, e0] at hgt
  have q1 := lawOf_nonneg (Y e) 1 true
  have q2 := lawOf_nonneg (Y e) 2 true
  change _ ≤ (0 : ℝ) at hl
  have a1 : 0 < (2 * lawOf (Y e) 0 true - 1) * (1 - lawOf (Y e) 1 true) *
      (1 - lawOf (Y e) 2 true) := by
    refine mul_pos (mul_pos ?_ ?_) ?_ <;> linarith
  nlinarith

theorem not_supportedC : ¬ Supported gameC 0 := by
  rintro ⟨b, ⟨-, hhalt⟩, ⟨X, hX, hv⟩, heq⟩
  have hu : ∀ i, productPay gameC (lawOf X) i = 0 := fun i ↦ by
    rw [← expectedUtility_eq gameC X (fun i ↦ (hX i).1), hv]; rfl
  obtain ⟨h0, h1⟩ := payC _ (lawOf_false fun i ↦ (hX i).1)
  rw [hu] at h0 h1
  have e1 : lawOf X 1 true = 1 := by linarith
  rw [e1] at h0
  have e0 : lawOf X 0 true = 1 / 2 := by linarith
  choose Y hY hle using fun e ↦ heq 0 e (hhalt 0 e)
  obtain ⟨e, θ, hθ, hmove, hclose⟩ := small_deviation b hX 0 false true (by decide)
    (by rw [lawOf_false fun i ↦ (hX i).1, e0]; norm_num) Y hY (show (0 : ℝ) < 1 / 8 by norm_num)
  have c1 := hclose 1 (by decide) true
  rw [e1, abs_le] at c1
  have hl := hle e
  rw [expectedUtility_eq gameC (Y e) (fun i ↦ (hY e i).1),
    (payC _ (lawOf_false fun i ↦ (hY e i).1)).1] at hl
  have hgt := hmove true
  simp only [ite_true, Bool.true_eq_false, ite_false, sub_zero, e0] at hgt
  change _ ≤ (0 : ℝ) at hl
  have a1 : 0 < (2 * lawOf (Y e) 0 true - 1) * lawOf (Y e) 1 true := by
    refine mul_pos ?_ ?_ <;> linarith
  linarith

end Uncorrelated

end
