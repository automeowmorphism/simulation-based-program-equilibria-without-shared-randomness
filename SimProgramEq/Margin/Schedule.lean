module

public import SimProgramEq.NoGain

@[expose] public section

/-!
# Schedules with a margin

A schedule may stop or pause: its tail `M` need not decrease strictly. With a positive margin it
never runs out of mass, and it can be perturbed to one whose tail decreases strictly.
-/

open Finset SimProgramEq
open scoped Classical

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A B : Type} [Fintype A] [Fintype B]

/-- A tail from `1` to `0`, not necessarily strict, with a mixed strategy for each step. -/
structure Sched (M : ℕ → ℝ) (c : ℕ → A → ℝ) : Prop where
  zero : M 0 = 1
  anti : Antitone M
  nonneg : ∀ t, 0 ≤ M t
  lim : Filter.Tendsto M Filter.atTop (nhds 0)
  mem : ∀ t, c t ∈ stdSimplex ℝ A

/-- What the steps from `t` on contribute to the average. -/
def rest (M : ℕ → ℝ) (c : ℕ → A → ℝ) (t : ℕ) (i : A) : ℝ :=
  avg M c i - ∑ k ∈ range t, (M k - M (k + 1)) * c k i

namespace Sched

variable {M : ℕ → ℝ} {c : ℕ → A → ℝ} (h : Sched M c)
include h

lemma weight_nonneg (k : ℕ) : 0 ≤ M k - M (k + 1) := sub_nonneg.mpr (h.anti (Nat.le_succ k))

lemma hasSum (i : A) : HasSum (fun k ↦ (M k - M (k + 1)) * c k i) (avg M c i) :=
  hasSum_avg h.anti h.nonneg h.mem i

lemma avg_mem : avg M c ∈ stdSimplex ℝ A := SimProgramEq.avg_mem h.zero h.anti h.lim h.nonneg h.mem

lemma rest_nonneg (t : ℕ) (i : A) : 0 ≤ rest M c t i :=
  sub_nonneg.mpr (sum_le_hasSum _
    (fun k _ ↦ mul_nonneg (h.weight_nonneg k) ((h.mem k).1 i)) (h.hasSum i))

lemma sum_rest (t : ℕ) : ∑ i, rest M c t i = M t := by
  simp only [rest, sum_sub_distrib, h.avg_mem.2]
  rw [sum_comm]
  simp only [← mul_sum, (h.mem _).2, mul_one]
  rw [sum_range_sub' M t, h.zero]
  ring

omit h in
lemma rest_succ (t : ℕ) (i : A) :
    rest M c t i - rest M c (t + 1) i = (M t - M (t + 1)) * c t i := by
  simp only [rest, sum_range_succ]; ring

/-- The remaining mass as a multiple of a mixed strategy. -/
lemma exists_rest [Nonempty A] (t : ℕ) : ∃ z ∈ stdSimplex ℝ A, ∀ i, rest M c t i = M t * z i := by
  rcases (h.nonneg t).lt_or_eq with hpos | h0
  · refine ⟨fun i ↦ rest M c t i / M t, ⟨fun i ↦ div_nonneg (h.rest_nonneg t i) hpos.le, ?_⟩,
      fun i ↦ (mul_div_cancel₀ _ hpos.ne').symm⟩
    rw [← sum_div, h.sum_rest, div_self hpos.ne']
  · refine ⟨c 0, h.mem 0, fun i ↦ ?_⟩
    have hs := h.sum_rest t
    rw [← h0] at hs ⊢
    rw [(sum_eq_zero_iff_of_nonneg fun i _ ↦ h.rest_nonneg t i).mp hs i (mem_univ i), zero_mul]

omit h in
lemma cut_eq (t : ℕ) (d : A → ℝ) (i : A) :
    cut M c t d i = avg M c i - rest M c t i + M t * d i := by
  simp only [cut, rest]; ring

/-- Playing on as scheduled gives the average. -/
lemma exists_cut_eq_avg [Nonempty A] (t : ℕ) : ∃ z ∈ stdSimplex ℝ A, cut M c t z = avg M c := by
  obtain ⟨z, hz, hr⟩ := h.exists_rest t
  exact ⟨z, hz, funext fun i ↦ by rw [cut_eq, hr]; ring⟩

lemma cut_eq_avg_of_eq_zero [Nonempty A] {t : ℕ} (h0 : M t = 0) (d : A → ℝ) :
    cut M c t d = avg M c := by
  obtain ⟨z, -, hr⟩ := h.exists_rest t
  exact funext fun i ↦ by rw [cut_eq, hr, h0]; ring

end Sched

/-! ## Common punishments -/

lemma sum_mul_sum_mul {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → ℝ) (P : ι → κ → ℝ)
    (w : κ → ℝ) : ∑ i, (∑ a, d a * P a i) * w i = ∑ a, d a * ∑ i, P a i * w i := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma pay_sum_left {ι : Type} [Fintype ι] (U : A → B → ℝ) (d : ι → ℝ) (P : ι → A → ℝ)
    (y : B → ℝ) : pay U (fun i ↦ ∑ a, d a * P a i) y = ∑ a, d a * pay U (P a) y := by
  simp only [pay_eq_sum_left, sum_mul_sum_mul]

lemma pay_sum_right {ι : Type} [Fintype ι] (U : A → B → ℝ) (d : ι → ℝ) (P : ι → B → ℝ)
    (x : A → ℝ) : pay U x (fun i ↦ ∑ b, d b * P b i) = ∑ b, d b * pay U x (P b) := by
  simp only [pay_eq_sum_right, sum_mul_sum_mul]

lemma cut_eq_sum (M : ℕ → ℝ) (c : ℕ → A → ℝ) (t : ℕ) {d : A → ℝ} (hd : d ∈ stdSimplex ℝ A) :
    cut M c t d = fun i ↦ ∑ a, d a * cut M c t (Pi.single a 1) i := by
  funext i
  simp only [cut, mul_add, sum_add_distrib, ← sum_mul, hd.2, one_mul]
  simp [Pi.single_apply, mul_comm]

/-- One punishment for all continuations of the deviator, by the minimax theorem. -/
lemma exists_common [Nonempty B] (U : A → B → ℝ) (M M' : ℕ → ℝ) (c : ℕ → A → ℝ)
    (c' : ℕ → B → ℝ) (t t' : ℕ) (r : ℝ)
    (h : ∀ d ∈ stdSimplex ℝ A, ∃ y ∈ stdSimplex ℝ B, pay U (cut M c t d) (cut M' c' t' y) ≤ r) :
    ∃ y ∈ stdSimplex ℝ B, ∀ d ∈ stdSimplex ℝ A, pay U (cut M c t d) (cut M' c' t' y) ≤ r := by
  set P : A → B → ℝ := fun a b ↦
    pay U (cut M c t (Pi.single a 1)) (cut M' c' t' (Pi.single b 1))
  have hP : ∀ d ∈ stdSimplex ℝ A, ∀ y ∈ stdSimplex ℝ B,
      pay U (cut M c t d) (cut M' c' t' y) = ∑ a, d a * ∑ b, y b * P a b := by
    intro d hd y hy
    rw [cut_eq_sum M c t hd, pay_sum_left]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [cut_eq_sum M' c' t' hy, pay_sum_right]
  obtain ⟨y, hy, hle⟩ := exists_mixed_le_of_forall P r fun d hd ↦ by
    obtain ⟨y, hy, hle⟩ := h d hd
    refine ⟨y, hy, le_of_eq_of_le ?_ ((hP d hd y hy).symm.trans_le hle)⟩
    exact sum_congr rfl fun a _ ↦ by rw [mul_sum]; exact sum_congr rfl fun b _ ↦ by ring
  refine ⟨y, hy, fun d hd ↦ ?_⟩
  rw [hP d hd y hy]
  calc ∑ a, d a * ∑ b, y b * P a b ≤ ∑ a, d a * r :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle a) (hd.1 a)
    _ = r := by rw [← sum_mul, hd.2, one_mul]

/-! ## The perturbation -/

/-- The factors by which the tails are lowered: from `1` strictly down towards `1 - e`. -/
def factor (e : ℝ) (t : ℕ) : ℝ := 1 - e + e * (1 / 2) ^ t

section Factor

variable {e : ℝ} (he0 : 0 < e) (he1 : e < 1)
include he0

lemma factor_anti : StrictAnti (factor e) := fun s t hst ↦ by
  have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hst
  simp only [factor]; nlinarith

lemma factor_ge (t : ℕ) : 1 - e ≤ factor e t := by
  have : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  simp only [factor]; nlinarith

lemma factor_le_one (t : ℕ) : factor e t ≤ 1 := by
  have : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp only [factor]; nlinarith

end Factor

lemma factor_zero (e : ℝ) : factor e 0 = 1 := by simp [factor]

/-- The perturbed schedule: same average, a strictly decreasing tail, and every cut is a mixture
of the old cut and the average. -/
lemma Sched.exists_strict [Nonempty A] {M : ℕ → ℝ} {c : ℕ → A → ℝ} (h : Sched M c)
    (hpos : ∀ t, 0 < M t) {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    ∃ c' : ℕ → A → ℝ, Tail (fun t ↦ factor e t * M t) ∧ (∀ t, c' t ∈ stdSimplex ℝ A) ∧
      avg (fun t ↦ factor e t * M t) c' = avg M c ∧
      ∀ t d, cut (fun t ↦ factor e t * M t) c' t d =
        mix (factor e t) (avg M c) (cut M c t d) := by
  set f := factor e
  set M' : ℕ → ℝ := fun t ↦ f t * M t
  have hf : ∀ t, 0 < f t := fun t ↦ (by linarith : 0 < 1 - e).trans_le (factor_ge he0 t)
  have hf1 : ∀ t, f t ≤ 1 := factor_le_one he0
  have hδf : ∀ t, 0 < f t - f (t + 1) := fun t ↦
    sub_pos.mpr (factor_anti he0 (Nat.lt_succ_self t))
  have hδ : ∀ t, 0 < M' t - M' (t + 1) := fun t ↦ by
    have h1 := mul_pos (hδf t) (hpos (t + 1))
    have h2 := mul_nonneg (hf t).le (h.weight_nonneg t)
    simp only [M']; nlinarith
  set c' : ℕ → A → ℝ := fun t i ↦
    (f t * rest M c t i - f (t + 1) * rest M c (t + 1) i) / (M' t - M' (t + 1))
  have hmul : ∀ t i, (M' t - M' (t + 1)) * c' t i =
      f t * rest M c t i - f (t + 1) * rest M c (t + 1) i := fun t i ↦
    mul_div_cancel₀ _ (hδ t).ne'
  have hc' : ∀ t, c' t ∈ stdSimplex ℝ A := by
    refine fun t ↦ ⟨fun i ↦ div_nonneg ?_ (hδ t).le, ?_⟩
    · have h1 := mul_nonneg (hf t).le
        (mul_nonneg (h.weight_nonneg t) ((h.mem t).1 i))
      have h2 := mul_nonneg (hδf t).le (h.rest_nonneg (t + 1) i)
      rw [← Sched.rest_succ] at h1
      nlinarith
    · simp only [c', ← sum_div, sum_sub_distrib, ← mul_sum, h.sum_rest]
      exact div_self (hδ t).ne'
  have hsum : ∀ t i, ∑ k ∈ range t, (M' k - M' (k + 1)) * c' k i =
      avg M c i - f t * rest M c t i := by
    intro t i
    simp only [hmul]
    rw [sum_range_sub' (fun k ↦ f k * rest M c k i) t]
    simp [f, factor_zero, rest]
  have hlim : Filter.Tendsto M' Filter.atTop (nhds 0) :=
    squeeze_zero (fun t ↦ mul_nonneg (hf t).le (h.nonneg t))
      (fun t ↦ mul_le_of_le_one_left (h.nonneg t) (hf1 t)) h.lim
  have hT : Tail M' := ⟨by simp [M', f, factor_zero, h.zero],
    strictAnti_nat_of_succ_lt fun t ↦ sub_pos.mp (hδ t), fun t ↦ mul_pos (hf t) (hpos t), hlim⟩
  refine ⟨c', hT, hc', funext fun i ↦ ?_, fun t d ↦ funext fun i ↦ ?_⟩
  · refine tendsto_nhds_unique
      (hasSum_avg hT.anti.antitone (fun t ↦ (hT.pos t).le) hc' i).tendsto_sum_nat ?_
    simp only [hsum]
    have h0 : Filter.Tendsto (fun t ↦ f t * rest M c t i) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun t ↦ mul_nonneg (hf t).le (h.rest_nonneg t i)) (fun t ↦ ?_) h.lim
      calc f t * rest M c t i ≤ rest M c t i :=
            mul_le_of_le_one_left (h.rest_nonneg t i) (hf1 t)
        _ ≤ ∑ j, rest M c t j :=
            single_le_sum (fun j _ ↦ h.rest_nonneg t j) (mem_univ i)
        _ = M t := h.sum_rest t
    simpa using h0.const_sub (avg M c i)
  · rw [show cut M' c' t d i = avg M c i - f t * rest M c t i + M' t * d i by rw [cut, hsum],
      mix, Sched.cut_eq]
    simp only [M']; ring

end Simulationist
