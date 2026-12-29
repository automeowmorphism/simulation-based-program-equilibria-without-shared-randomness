module

public import SimProgramEq.Punish

@[expose] public section

noncomputable section

namespace SimProgramEq

open Finset

set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Section 4 without probability

The deviator's first detected mismatch is at step `t` with probability `π t`, where the
`N` samples at each step mismatch independently with probability `a t`. This file proves the
resulting payoff bound as an inequality between real numbers.
-/

/-- Probability that no sample at steps `< n` mismatches. -/
def surv (N : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, (1 - a k) ^ N

/-- Probability that the first mismatch is at step `t`. -/
def firstAt (N : ℕ) (a : ℕ → ℝ) (t : ℕ) : ℝ := surv N a t - surv N a (t + 1)

variable {N : ℕ} {a : ℕ → ℝ}

lemma surv_succ (n : ℕ) : surv N a (n + 1) = surv N a n * (1 - a n) ^ N := by
  simp [surv, prod_range_succ]

lemma surv_nonneg (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (n : ℕ) : 0 ≤ surv N a n :=
  prod_nonneg fun k _ ↦ pow_nonneg (by linarith [(ha k).2]) N

lemma surv_le_one (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (n : ℕ) : surv N a n ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ pow_nonneg (by linarith [(ha k).2]) N)
    fun k _ ↦ pow_le_one₀ (by linarith [(ha k).2]) (by linarith [(ha k).1])

lemma firstAt_eq (t : ℕ) : firstAt N a t = surv N a t * (1 - (1 - a t) ^ N) := by
  rw [firstAt, surv_succ]; ring

lemma firstAt_nonneg (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (t : ℕ) : 0 ≤ firstAt N a t := by
  rw [firstAt_eq]
  refine mul_nonneg (surv_nonneg ha t) (sub_nonneg.mpr ?_)
  exact pow_le_one₀ (by linarith [(ha t).2]) (by linarith [(ha t).1])

lemma sum_firstAt (n : ℕ) : ∑ t ∈ range n, firstAt N a t = 1 - surv N a n := by
  rw [show (1 : ℝ) = surv N a 0 by simp [surv]]
  exact sum_range_sub' (surv N a) n

/-- `N a (1 - a)^N ≤ 1 - (1 - a)^N`. -/
lemma mul_pow_le (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    N * x * (1 - x) ^ N ≤ 1 - (1 - x) ^ N := by
  have h : 1 - (1 - x) ^ N = x * ∑ l ∈ range N, (1 - x) ^ l := by
    have := mul_neg_geom_sum (1 - x) N
    simp only [sub_sub_cancel] at this
    linarith
  rw [h, mul_comm (N : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hx0
  calc (N : ℝ) * (1 - x) ^ N = ∑ _l ∈ range N, (1 - x) ^ N := by simp
    _ ≤ ∑ l ∈ range N, (1 - x) ^ l := sum_le_sum fun l hl ↦
        pow_le_pow_of_le_one (by linarith) (by linarith) (mem_range.mp hl).le

/-- The undetected mass after step `t` is controlled by the detection probability at `t`. -/
lemma mul_surv_succ_le (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) {R γ : ℝ} (hγ : 0 ≤ γ)
    (hN : R ≤ N * γ) (t : ℕ) : R * (a t * surv N a (t + 1)) ≤ γ * firstAt N a t := by
  rw [surv_succ, firstAt_eq]
  have h := mul_pow_le N (ha t).1 (ha t).2
  have hP := surv_nonneg (N := N) ha t
  have hq : 0 ≤ (1 - a t) ^ N := pow_nonneg (by linarith [(ha t).2]) N
  have ha0 := (ha t).1
  calc R * (a t * (surv N a t * (1 - a t) ^ N))
      ≤ (N * γ) * (a t * (surv N a t * (1 - a t) ^ N)) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = surv N a t * (γ * (N * a t * (1 - a t) ^ N)) := by ring
    _ ≤ surv N a t * (γ * (1 - (1 - a t) ^ N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hγ) hP
    _ = γ * (surv N a t * (1 - (1 - a t) ^ N)) := by ring

/-- Abel summation for the undetected mass. -/
lemma abel (δ : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, firstAt N a t * ∑ k ∈ range t, δ k * a k +
      surv N a n * ∑ k ∈ range n, δ k * a k =
    ∑ t ∈ range n, surv N a (t + 1) * (δ t * a t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun k ↦ δ k * a k), sum_range_succ, ← ih, firstAt]
    ring

section Bound

variable {A B : Type*} [Fintype A] [Fintype B] (U : A → B → ℝ)

lemma abs_pay_le {x : A → ℝ} {y : B → ℝ} (hx : x ∈ stdSimplex ℝ A) (hy : y ∈ stdSimplex ℝ B) :
    |pay U x y| ≤ ∑ a, ∑ b, |U a b| := by
  unfold pay
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hx.1 a), abs_of_nonneg (hy.1 b)]
  have hxa : x a ≤ 1 := by
    have := single_le_sum (fun i _ ↦ hx.1 i) (mem_univ a); rw [hx.2] at this; exact this
  have hyb : y b ≤ 1 := by
    have := single_le_sum (fun i _ ↦ hy.1 i) (mem_univ b); rw [hy.2] at this; exact this
  have : x a * y b ≤ 1 := mul_le_one₀ hxa (hy.1 b) hyb
  nlinarith [abs_nonneg (U a b), mul_nonneg (hx.1 a) (hy.1 b)]

/-- The steps before `t` play their own strategies `c k`; the remaining mass plays `d`. -/
def cut (Λ : ℕ → ℝ) (c : ℕ → A → ℝ) (t : ℕ) (d : A → ℝ) : A → ℝ :=
  fun i ↦ ∑ k ∈ range t, (Λ k - Λ (k + 1)) * c k i + Λ t * d i

/-- The average of the strategies `c k`, with weights `Λ k - Λ (k + 1)`. -/
def avg (Λ : ℕ → ℝ) (c : ℕ → A → ℝ) : A → ℝ := fun i ↦ ∑' k, (Λ k - Λ (k + 1)) * c k i

lemma cut_const {Λ : ℕ → ℝ} (hΛ0 : Λ 0 = 1) (c : A → ℝ) (t : ℕ) (d : A → ℝ) :
    cut Λ (fun _ ↦ c) t d = mix (Λ t) c d := by
  funext i
  simp only [cut, mix, ← sum_mul]
  rw [sum_range_sub' Λ t, hΛ0]

lemma cut_mem {Λ : ℕ → ℝ} (hΛ0 : Λ 0 = 1) (hanti : Antitone Λ) (hpos : ∀ t, 0 ≤ Λ t)
    {c : ℕ → A → ℝ} (hc : ∀ k, c k ∈ stdSimplex ℝ A) (t : ℕ) {d : A → ℝ}
    (hd : d ∈ stdSimplex ℝ A) : cut Λ c t d ∈ stdSimplex ℝ A := by
  refine ⟨fun i ↦ add_nonneg (sum_nonneg fun k _ ↦ mul_nonneg
    (sub_nonneg.mpr (hanti (Nat.le_succ k))) ((hc k).1 i)) (mul_nonneg (hpos t) (hd.1 i)), ?_⟩
  simp only [cut, sum_add_distrib, ← mul_sum, hd.2]
  rw [sum_comm]
  simp only [← mul_sum, (hc _).2, mul_one]
  rw [sum_range_sub' Λ t, hΛ0]
  ring

lemma hasSum_avg {Λ : ℕ → ℝ} (hanti : Antitone Λ) (hpos : ∀ t, 0 ≤ Λ t)
    {c : ℕ → A → ℝ} (hc : ∀ k, c k ∈ stdSimplex ℝ A) (i : A) :
    HasSum (fun k ↦ (Λ k - Λ (k + 1)) * c k i) (avg Λ c i) := by
  have hδ : ∀ k, 0 ≤ Λ k - Λ (k + 1) := fun k ↦ sub_nonneg.mpr (hanti (Nat.le_succ k))
  refine (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hδ k) ((hc k).1 i))
    (fun k ↦ mul_le_of_le_one_right (hδ k) ?_)
    (summable_of_sum_range_le (c := Λ 0) hδ fun n ↦ ?_)).hasSum
  · have := single_le_sum (fun j _ ↦ (hc k).1 j) (mem_univ i)
    rwa [(hc k).2] at this
  · rw [sum_range_sub' Λ n]; linarith [hpos n]

lemma hasSum_weights {Λ : ℕ → ℝ} (hΛ0 : Λ 0 = 1) (hanti : Antitone Λ)
    (hlim : Filter.Tendsto Λ Filter.atTop (nhds 0)) :
    HasSum (fun k ↦ Λ k - Λ (k + 1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ sub_nonneg.mpr (hanti (Nat.le_succ k))]
  simp only [sum_range_sub', hΛ0]
  simpa using hlim.const_sub 1

lemma avg_mem {Λ : ℕ → ℝ} (hΛ0 : Λ 0 = 1) (hanti : Antitone Λ)
    (hlim : Filter.Tendsto Λ Filter.atTop (nhds 0)) (hpos : ∀ t, 0 ≤ Λ t)
    {c : ℕ → A → ℝ} (hc : ∀ k, c k ∈ stdSimplex ℝ A) : avg Λ c ∈ stdSimplex ℝ A := by
  refine ⟨fun i ↦ tsum_nonneg fun k ↦ mul_nonneg
    (sub_nonneg.mpr (hanti (Nat.le_succ k))) ((hc k).1 i), ?_⟩
  have h := hasSum_sum (s := univ) fun i _ ↦ hasSum_avg hanti hpos hc i
  simp only [← mul_sum, (hc _).2, mul_one] at h
  exact h.unique (hasSum_weights hΛ0 hanti hlim)

lemma avg_const {Λ : ℕ → ℝ} (hΛ0 : Λ 0 = 1) (hanti : Antitone Λ)
    (hlim : Filter.Tendsto Λ Filter.atTop (nhds 0)) (c : A → ℝ) : avg Λ (fun _ ↦ c) = c := by
  funext i
  simpa [avg] using ((hasSum_weights hΛ0 hanti hlim).mul_right (c i)).tsum_eq

variable {c : ℕ → A → ℝ} {C : A → ℝ} {Λ : ℕ → ℝ} {x : ℕ → A → ℝ} {X : A → ℝ} {R γ : ℝ}

/-- Undoing the deviation at the steps before `t` leaves a strategy that agrees with the
baseline there; the cost of the undone steps is at most `R` times their mismatch mass. -/
lemma pay_le_of_steps (hΛ0 : Λ 0 = 1) (hanti : Antitone Λ)
    (hpos : ∀ t, 0 < Λ t) (hx : ∀ k, x k ∈ stdSimplex ℝ A) (hX1 : X ∈ stdSimplex ℝ A)
    (hX : ∀ i, HasSum (fun k ↦ (Λ k - Λ (k + 1)) * x k i) (X i))
    (hcouple : ∀ k, ∀ y ∈ stdSimplex ℝ B, pay U (x k) y - pay U (c k) y ≤ R * a k)
    (t : ℕ) {y : B → ℝ} (hy : y ∈ stdSimplex ℝ B)
    (hpun : ∀ d ∈ stdSimplex ℝ A, pay U (cut Λ c t d) y ≤ -γ * Λ t) :
    pay U X y ≤ -γ * Λ t + R * ∑ k ∈ range t, (Λ k - Λ (k + 1)) * a k := by
  set δ := fun k ↦ Λ k - Λ (k + 1)
  have hδ : ∀ k, 0 ≤ δ k := fun k ↦ sub_nonneg.mpr (hanti (Nat.le_succ k))
  set S : A → ℝ := fun i ↦ ∑ k ∈ range t, δ k * x k i
  set z : A → ℝ := fun i ↦ (X i - S i) / Λ t
  have hsumδ : ∑ k ∈ range t, δ k = 1 - Λ t := by
    rw [← hΛ0]; exact sum_range_sub' Λ t
  have hz : z ∈ stdSimplex ℝ A := by
    refine ⟨fun i ↦ div_nonneg (sub_nonneg.mpr ?_) (hpos t).le, ?_⟩
    · exact sum_le_hasSum (range t) (fun k _ ↦ mul_nonneg (hδ k) ((hx k).1 i)) (hX i)
    · simp only [z, ← sum_div, sum_sub_distrib, hX1.2, S]
      rw [sum_comm]
      simp only [← mul_sum, (hx _).2, mul_one, hsumδ]
      field_simp [(hpos t).ne']
      ring
  have hdec : ∀ i, X i = cut Λ c t z i + ∑ k ∈ range t, δ k * (x k i - c k i) := by
    intro i
    have hzi : Λ t * z i = X i - S i := mul_div_cancel₀ _ (hpos t).ne'
    simp only [cut, hzi, mul_sub, sum_sub_distrib, S, δ]
    ring
  set w : A → ℝ := fun i ↦ ∑ b, y b * U i b
  have hpay : pay U X y = pay U (cut Λ c t z) y +
      ∑ k ∈ range t, δ k * (pay U (x k) y - pay U (c k) y) := by
    simp only [pay_eq_sum_left U _ y]
    calc ∑ i, X i * w i = ∑ i, (cut Λ c t z i + ∑ k ∈ range t, δ k * (x k i - c k i)) * w i :=
          sum_congr rfl fun i _ ↦ by rw [hdec i]
      _ = ∑ i, cut Λ c t z i * w i +
            ∑ k ∈ range t, δ k * (∑ i, x k i * w i - ∑ i, c k i * w i) := by
          simp only [add_mul, sum_add_distrib, sum_mul]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ ↦ by ring
  rw [hpay]
  have h1 := hpun z hz
  have h2 : ∑ k ∈ range t, δ k * (pay U (x k) y - pay U (c k) y) ≤
      ∑ k ∈ range t, δ k * (R * a k) :=
    sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcouple k y hy) (hδ k)
  have h3 : ∑ k ∈ range t, δ k * (R * a k) = R * ∑ k ∈ range t, δ k * a k := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Section 4, as an inequality.** Suppose the deviator's action law is `X`, mixing the
laws `x k` of its steps with weights `Λ k - Λ (k + 1)`, and its step-`k` action differs from
the baseline `c k` with probability `a k`. Suppose the first mismatch among `N` samples per
step is at `t` with probability `firstAt N a t`, and is then answered by `y t`. If every answer
satisfies the margin `γ` and `R ≤ N γ`, the deviation gains nothing. -/
theorem deviation_le {e : B → ℝ} {y : ℕ → B → ℝ} {N : ℕ} {a : ℕ → ℝ}
    (hC : ∀ i, HasSum (fun k ↦ (Λ k - Λ (k + 1)) * c k i) (C i))
    (he : e ∈ stdSimplex ℝ B) (hce : pay U C e = 0)
    (hΛ0 : Λ 0 = 1) (hanti : Antitone Λ) (hpos : ∀ t, 0 < Λ t)
    (hx : ∀ k, x k ∈ stdSimplex ℝ A) (hX1 : X ∈ stdSimplex ℝ A)
    (hX : ∀ i, HasSum (fun k ↦ (Λ k - Λ (k + 1)) * x k i) (X i))
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1)
    (hcouple : ∀ k, ∀ y ∈ stdSimplex ℝ B, pay U (x k) y - pay U (c k) y ≤ R * a k)
    (hy : ∀ t, y t ∈ stdSimplex ℝ B)
    (hpun : ∀ t, ∀ d ∈ stdSimplex ℝ A, pay U (cut Λ c t d) (y t) ≤ -γ * Λ t)
    (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hN : R ≤ N * γ) :
    ∑' t, firstAt N a t * pay U X (y t) +
      (1 - ∑' t, firstAt N a t) * pay U X e ≤ 0 := by
  set δ := fun k ↦ Λ k - Λ (k + 1)
  have hδ : ∀ k, 0 ≤ δ k := fun k ↦ sub_nonneg.mpr (hanti (Nat.le_succ k))
  have hδΛ : ∀ k, δ k ≤ Λ k := fun k ↦ by simp only [δ]; linarith [hpos (k + 1)]
  have hsumδ : ∀ n, ∑ k ∈ range n, δ k = 1 - Λ n := fun n ↦ by
    rw [← hΛ0]; exact sum_range_sub' Λ n
  set π := firstAt N a
  set P := surv N a
  have hπ0 : ∀ t, 0 ≤ π t := firstAt_nonneg ha
  have hP0 : ∀ n, 0 ≤ P n := surv_nonneg ha
  have hP1 : ∀ n, P n ≤ 1 := surv_le_one ha
  have hπsum : ∀ n, ∑ t ∈ range n, π t = 1 - P n := sum_firstAt
  -- summability
  have hπS : Summable π := summable_of_sum_range_le (c := 1) hπ0 fun n ↦ by
    rw [hπsum]; linarith [hP0 n]
  set M := ∑ i, ∑ j, |U i j|
  have hfS : Summable fun t ↦ π t * pay U X (y t) := by
    refine Summable.of_norm_bounded (hπS.mul_right M) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 t)]
    exact mul_le_mul_of_nonneg_left (abs_pay_le U hX1 (hy t)) (hπ0 t)
  have hWS : Summable fun k ↦ δ k * a k := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hδ k) (ha k).1)
      (fun k ↦ mul_le_of_le_one_right (hδ k) (ha k).2) ?_
    exact summable_of_sum_range_le (c := 1) hδ fun n ↦ by rw [hsumδ]; linarith [hpos n]
  set W := fun n ↦ ∑ k ∈ range n, δ k * a k
  set W' := ∑' k, δ k * a k
  have hWle : ∀ n, W n ≤ W' := fun n ↦
    hWS.sum_le_tsum (range n) (fun k _ ↦ mul_nonneg (hδ k) (ha k).1)
  -- the payoff against the baseline
  have hXe : pay U X e ≤ R * W' := by
    have hlin : ∀ {z : ℕ → A → ℝ} {Z : A → ℝ}, (∀ i, HasSum (fun k ↦ δ k * z k i) (Z i)) →
        HasSum (fun k ↦ δ k * pay U (z k) e) (pay U Z e) := by
      intro z Z hZ
      rw [pay_eq_sum_left]
      have := hasSum_sum (s := univ) fun i _ ↦ (hZ i).mul_right (∑ j, e j * U i j)
      convert this using 1
      funext k
      rw [pay_eq_sum_left, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    have h := hasSum_le (fun k ↦ ?_) ((hlin hX).sub (hlin hC)) (hWS.hasSum.mul_left R)
    · rwa [hce, sub_zero] at h
    · have := hcouple k e he
      nlinarith [hδ k]
  -- finite bound
  have hbound : ∀ n, ∑ t ∈ range n, π t * pay U X (y t) +
      (1 - ∑ t ∈ range n, π t) * pay U X e ≤ R * (W' - W n) := by
    intro n
    rw [hπsum, sub_sub_cancel]
    have hstep : ∀ t, π t * pay U X (y t) ≤ π t * (-γ * Λ t + R * W t) := fun t ↦
      mul_le_mul_of_nonneg_left (pay_le_of_steps U hΛ0 hanti hpos hx hX1 hX hcouple t
        (hy t) (hpun t)) (hπ0 t)
    have habel := abel (N := N) (a := a) δ n
    have hkey : ∀ t, R * (P (t + 1) * (δ t * a t)) ≤ γ * (π t * Λ t) := by
      intro t
      have := mul_surv_succ_le (N := N) ha hγ hN t
      calc R * (P (t + 1) * (δ t * a t)) = δ t * (R * (a t * P (t + 1))) := by ring
        _ ≤ δ t * (γ * π t) := mul_le_mul_of_nonneg_left this (hδ t)
        _ ≤ Λ t * (γ * π t) := mul_le_mul_of_nonneg_right (hδΛ t)
            (mul_nonneg hγ (hπ0 t))
        _ = γ * (π t * Λ t) := by ring
    have hsum1 := sum_le_sum fun t (_ : t ∈ range n) ↦ hstep t
    have hsum2 := sum_le_sum fun t (_ : t ∈ range n) ↦ hkey t
    have hPe : P n * pay U X e ≤ P n * (R * W') := mul_le_mul_of_nonneg_left hXe (hP0 n)
    simp only [mul_add, sum_add_distrib] at hsum1
    rw [← mul_sum, ← mul_sum] at hsum2
    have e1 : ∑ t ∈ range n, π t * (-γ * Λ t) = -(γ * ∑ t ∈ range n, π t * Λ t) := by
      rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    have e2 : ∑ t ∈ range n, π t * (R * W t) = R * ∑ t ∈ range n, π t * W t := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [e1, e2] at hsum1
    have hW0 : 0 ≤ W' - W n := sub_nonneg.mpr (hWle n)
    have : R * (P n * (W' - W n)) ≤ R * (W' - W n) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hW0 (hP1 n)) hR
    simp only [π, P, W] at *
    nlinarith
  -- pass to the limit
  have hlimE : Filter.Tendsto (fun n ↦ ∑ t ∈ range n, π t * pay U X (y t) +
      (1 - ∑ t ∈ range n, π t) * pay U X e) Filter.atTop
      (nhds (∑' t, π t * pay U X (y t) + (1 - ∑' t, π t) * pay U X e)) :=
    hfS.hasSum.tendsto_sum_nat.add
      ((tendsto_const_nhds.sub hπS.hasSum.tendsto_sum_nat).mul tendsto_const_nhds)
  have hlimW : Filter.Tendsto (fun n ↦ R * (W' - W n)) Filter.atTop (nhds 0) := by
    have := ((tendsto_const_nhds (x := W')).sub hWS.hasSum.tendsto_sum_nat).const_mul R
    convert this using 2
    simp [W']
  exact le_of_tendsto_of_tendsto' hlimE hlimW hbound

end Bound

end SimProgramEq
