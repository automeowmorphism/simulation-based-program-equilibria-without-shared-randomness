module

public import SimProgramEq.Payoff

@[expose] public section

/-!
# The inequality behind the 2x2 rule

A step `t` has weight `w t`, and `b t` is the weight of the steps from `t` on. The deviator changes
step `t` at rate `a t`, and each step is tested `N` times. If the first mismatch at `t` is answered
with `f (b t)`, then the average answer is at least `f m`, where `m = ∑ w t * a t`.
-/

open Finset

noncomputable section
namespace SimProgramEq

section Term

variable {f : ℝ → ℝ} {L₁ L₂ q s x y : ℝ} {N : ℕ}

/-- `1 - s ^ N` is at least `N q ^ (N - 1) (1 - s)` for `q ≤ s ≤ 1`. -/
lemma mul_one_sub_le (hq : 0 ≤ q) (hqs : q ≤ s) (hs : s ≤ 1) :
    N * q ^ (N - 1) * (1 - s) ≤ 1 - s ^ N := by
  have h1 : 1 - s ^ N = (∑ j ∈ range N, s ^ j) * (1 - s) := by
    have := geom_sum_mul s N; linarith
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  calc (N : ℝ) * q ^ (N - 1) = ∑ _j ∈ range N, q ^ (N - 1) := by simp
    _ ≤ ∑ j ∈ range N, s ^ j := sum_le_sum fun j hj ↦ by
        have : j ≤ N - 1 := by have := mem_range.mp hj; omega
        exact (pow_le_pow_left₀ hq hqs _).trans (pow_le_pow_of_le_one (hq.trans hqs) hs this)

lemma term_up (hL₁ : 0 ≤ L₁) (hxy : x ≤ y) (hf : L₁ * (y - x) ≤ f y - f x) (hq : 0 ≤ q)
    (hqs : q ≤ s) (hs : s ≤ 1) :
    L₁ * N * q ^ (N - 1) * ((y - x) * (1 - s)) ≤ (f y - f x) * (1 - s ^ N) := by
  calc L₁ * N * q ^ (N - 1) * ((y - x) * (1 - s))
      = L₁ * (y - x) * (N * q ^ (N - 1) * (1 - s)) := by ring
    _ ≤ L₁ * (y - x) * (1 - s ^ N) := mul_le_mul_of_nonneg_left (mul_one_sub_le hq hqs hs)
        (mul_nonneg hL₁ (by linarith))
    _ ≤ (f y - f x) * (1 - s ^ N) := mul_le_mul_of_nonneg_right hf
        (sub_nonneg.mpr (pow_le_one₀ (hq.trans hqs) hs))

lemma term_down (hL₁ : 0 ≤ L₁) (hN : 1 ≤ N) (hNL : L₂ ≤ N * L₁) (hxy : x ≤ y)
    (hf : f y - f x ≤ L₂ * (y - x)) (hs : 0 ≤ s) (hsq : s ≤ q) :
    (f y - f x) * s ^ N ≤ L₁ * N * q ^ (N - 1) * ((y - x) * s) := by
  have h1 : f y - f x ≤ N * L₁ * (y - x) :=
    hf.trans (mul_le_mul_of_nonneg_right hNL (by linarith))
  have h4 : s ^ N ≤ q ^ (N - 1) * s := by
    conv_lhs => rw [show N = N - 1 + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsq _) hs
  calc (f y - f x) * s ^ N ≤ N * L₁ * (y - x) * s ^ N :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hs N)
    _ ≤ N * L₁ * (y - x) * (q ^ (N - 1) * s) := mul_le_mul_of_nonneg_left h4
        (mul_nonneg (by positivity) (by linarith))
    _ = _ := by ring

end Term

lemma surv_eq_pow (N : ℕ) (a : ℕ → ℝ) (t : ℕ) : surv N a t = (∏ k ∈ range t, (1 - a k)) ^ N := by
  rw [surv, prod_pow]

/-- Summation by parts for the first mismatch. -/
lemma sum_firstAt_mul (N : ℕ) (a F : ℕ → ℝ) (n : ℕ) : ∑ t ∈ range n, firstAt N a t * F t =
    ∑ t ∈ range n, (F t - F (t + 1)) * (1 - surv N a (t + 1)) + F n * (1 - surv N a n) := by
  induction n with
  | zero => simp [surv]
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih, firstAt]; ring

/-- **The main inequality.** -/
theorem le_of_firstAt {w a b : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1)
    (hb : ∀ t, b t - b (t + 1) = w t) (hlim : Filter.Tendsto b Filter.atTop (nhds 0))
    {f : ℝ → ℝ} {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hf0 : f 0 = 0)
    (hf : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b 0 →
      L₁ * (y - x) ≤ f y - f x ∧ f y - f x ≤ L₂ * (y - x))
    {N : ℕ} (hN : 1 ≤ N) (hNL : L₂ ≤ N * L₁) {m z : ℝ}
    (hm : HasSum (fun t ↦ w t * a t) m) (hz : HasSum (fun t ↦ firstAt N a t * f (b t)) z) :
    f m ≤ z := by
  have hanti : Antitone b := antitone_nat_of_succ_le fun t ↦ by linarith [hb t, hw t]
  have hb0 : ∀ t, 0 ≤ b t := fun t ↦ hanti.le_of_tendsto hlim t
  have hbt : ∀ t, b t ≤ b 0 := fun t ↦ hanti (Nat.zero_le t)
  have hfb : ∀ x, 0 ≤ x → x ≤ b 0 → 0 ≤ f x := fun x h0 h1 ↦ by
    have := (hf 0 x le_rfl h0 h1).1
    rw [hf0] at this
    nlinarith
  have hm0 : 0 ≤ m := hm.nonneg fun t ↦ mul_nonneg (hw t) (ha t).1
  rcases hm0.eq_or_lt with rfl | hmpos
  · rw [hf0]
    exact hz.nonneg fun t ↦ mul_nonneg (firstAt_nonneg ha t) (hfb _ (hb0 t) (hbt t))
  have hws : HasSum w (b 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hw]
    simp only [← hb, sum_range_sub' b]
    simpa using hlim.const_sub (b 0)
  have hmb : m ≤ b 0 := hasSum_le (fun t ↦ mul_le_of_le_one_right (hw t) (ha t).2) hm hws
  -- one test of each step
  set s : ℕ → ℝ := fun t ↦ ∏ k ∈ range t, (1 - a k)
  have hs0 : ∀ t, 0 ≤ s t := fun t ↦ prod_nonneg fun k _ ↦ by linarith [(ha k).2]
  have hs_succ : ∀ t, s (t + 1) = s t * (1 - a t) := fun t ↦ prod_range_succ _ _
  have hsanti : Antitone s := antitone_nat_of_succ_le fun t ↦ by
    rw [hs_succ]; nlinarith [hs0 t, (ha t).1]
  have hs1 : ∀ t, s t ≤ 1 := fun t ↦ by simpa [s] using hsanti (Nat.zero_le t)
  have hsa : ∀ t, s (t + 1) ≤ 1 - a t := fun t ↦ by
    rw [hs_succ]; exact mul_le_of_le_one_left (by linarith [(ha t).2]) (hs1 t)
  -- the step at which the remaining weight falls below `m`
  obtain ⟨T, hT1, hT2⟩ : ∃ T, b (T + 1) < m ∧ m ≤ b T := by
    have hex : ∃ t, b t < m := (hlim.eventually (gt_mem_nhds hmpos)).exists
    have hne : Nat.find hex ≠ 0 := fun h ↦ by
      have := Nat.find_spec hex; rw [h] at this; linarith
    refine ⟨Nat.find hex - 1, ?_, not_lt.mp (Nat.find_min hex (by omega))⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hex
  set q := s (T + 1)
  set lam := L₁ * N * q ^ (N - 1)
  have hlam : 0 ≤ lam := by have := hs0 (T + 1); positivity
  have hterm : ∀ t, (f (min (b t) m) - f (min (b (t + 1)) m)) +
      lam * (w t * a t - (min (b t) m - min (b (t + 1)) m)) ≤
        (f (b t) - f (b (t + 1))) * (1 - surv N a (t + 1)) := by
    intro t
    rw [surv_eq_pow]
    change _ ≤ _ * (1 - s (t + 1) ^ N)
    have h1 : lam * (w t * a t - (min (b t) m - min (b (t + 1)) m)) ≤
        lam * ((b t - b (t + 1)) * (1 - s (t + 1)) - (min (b t) m - min (b (t + 1)) m)) := by
      refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hlam
      rw [hb]
      exact mul_le_mul_of_nonneg_left (by linarith [hsa t]) (hw t)
    refine (add_le_add_right h1 _).trans ?_
    have hle := hanti (Nat.le_succ t)
    rcases lt_trichotomy t T with h | rfl | h
    · have hm1 : m ≤ b (t + 1) := hT2.trans (hanti h)
      rw [min_eq_right (hm1.trans hle), min_eq_right hm1, sub_self, sub_self, zero_add, sub_zero]
      exact term_up hL₁ hle (hf _ _ (hb0 _) hle (hbt _)).1 (hs0 _)
        (hsanti (by omega)) (hs1 _)
    · rw [min_eq_right hT2, min_eq_left hT1.le]
      have u := term_up (N := N) hL₁ hT2 (hf _ _ hm0 hT2 (hbt _)).1 (hs0 _) (le_refl q) (hs1 _)
      have d := term_down hL₁ hN hNL hT1.le (hf _ _ (hb0 _) hT1.le hmb).2 (hs0 _) (le_refl q)
      simp only [lam, q] at u d ⊢
      linarith
    · have hm1 : b t ≤ m := (hanti h).trans hT1.le
      rw [min_eq_left hm1, min_eq_left (hle.trans hm1)]
      have d := term_down (q := q) hL₁ hN hNL hle (hf _ _ (hb0 _) hle (hbt _)).2 (hs0 (t + 1))
        (hsanti (by omega))
      simp only [lam] at d ⊢
      linarith
  -- sum and pass to the limit
  have hfin : ∀ n, f m - f (min (b n) m) +
      lam * (∑ t ∈ range n, w t * a t - (m - min (b n) m)) ≤
        ∑ t ∈ range n, firstAt N a t * f (b t) := by
    intro n
    have h1 := sum_le_sum fun t (_ : t ∈ range n) ↦ hterm t
    rw [sum_add_distrib, ← mul_sum, sum_range_sub' (fun t ↦ f (min (b t) m)) n,
      sum_sub_distrib, sum_range_sub' (fun t ↦ min (b t) m) n,
      min_eq_right hmb] at h1
    rw [sum_firstAt_mul]
    have h2 : 0 ≤ f (b n) * (1 - surv N a n) :=
      mul_nonneg (hfb _ (hb0 n) (hbt n)) (sub_nonneg.mpr (surv_le_one ha n))
    linarith
  have hmin : Filter.Tendsto (fun n ↦ min (b n) m) Filter.atTop (nhds 0) := by
    simpa [hm0] using hlim.min (tendsto_const_nhds (x := m))
  have hfmin : Filter.Tendsto (fun n ↦ f (min (b n) m)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ hfb _ (le_min (hb0 n) hm0) ((min_le_left _ _).trans (hbt n)))
      (fun n ↦ ?_) (by simpa using hmin.const_mul L₂)
    have := (hf 0 _ le_rfl (le_min (hb0 n) hm0) ((min_le_left _ _).trans (hbt n))).2
    rwa [hf0, sub_zero, sub_zero] at this
  have hl := (hfmin.const_sub (f m)).add
    ((hm.tendsto_sum_nat.sub (hmin.const_sub m)).const_mul lam)
  simp only [sub_zero, sub_self, mul_zero, add_zero] at hl
  exact le_of_tendsto_of_tendsto' hl hz.tendsto_sum_nat hfin

end SimProgramEq
