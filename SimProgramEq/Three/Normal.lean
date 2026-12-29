module

public import SimProgramEq.Three.Pay

@[expose] public section

open MeasureTheory
open scoped Classical unitInterval

noncomputable section
namespace Uncorrelated

/-! ## The normal-form claims -/

section General

variable {m : ℕ} {A : Player m → Type} [∀ i, Fintype (A i)]

/-- Payoffs are bounded when all weights lie in [0, 1]. -/
lemma productPay_bound (G : Game A) (p : Rows A) (i : Player m)
    (hp : ∀ j a, p j a ∈ Set.Icc (0 : ℝ) 1) : -∑ a : Actions A, |G.u a i| ≤ productPay G p i := by
  unfold productPay
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h0 : 0 ≤ ∏ j, p j (a j) := Finset.prod_nonneg fun j _ ↦ (hp j _).1
  have h1 : ∏ j, p j (a j) ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ (hp j _).1) fun j _ ↦ (hp j _).2
  have := neg_abs_le (G.u a i)
  nlinarith [abs_nonneg (G.u a i)]

lemma pmf_mem {X : Type} (p : PMF X) (a : X) : (p a).toReal ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one a)⟩

/-- An upper bound for the minimax value from one punishment. -/
lemma minimax_lt [∀ i, Nonempty (A i)] (G : Game A) (i : Player m) (v : ℝ) (s : Profile A)
    (h : ∀ a, payoff G (Function.update s i (PMF.pure a)) i < v) : minimax G i < v := by
  have hb : BddBelow (Set.range fun s : Profile A ↦
      ⨆ a : A i, payoff G (Function.update s i (PMF.pure a)) i) := by
    refine ⟨-∑ a : Actions A, |G.u a i|, ?_⟩
    rintro _ ⟨s, rfl⟩
    refine le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary (A i)) ?_
    exact productPay_bound G _ i fun j a ↦ pmf_mem _ a
  refine (ciInf_le hb s).trans_lt ?_
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite
    (f := fun a : A i ↦ payoff G (Function.update s i (PMF.pure a)) i)
  rw [← ha]
  exact h a

/-- The schedule with the given weights that plays c at every stage. -/
def constSchedule (c : Profile A) (w : Player m → ℕ → ℝ) (h0 : ∀ i, w i 0 = 0)
    (hn : ∀ i t, 0 ≤ w i t) (hs : ∀ i, HasSum (w i) 1) : Schedule c where
  weight := w
  stage i _ := c i
  zero := h0
  bounds i t := ⟨hn i t, le_hasSum (hs i) t fun j _ ↦ hn i j⟩
  total := hs
  average i a := by simpa using (hs i).mul_right (c i a).toReal

omit [∀ i, Fintype (A i)] in
lemma tailMass_eq {c : Profile A} (D : Schedule c) (i : Player m) (t : ℕ) :
    tailMass D i t = 1 - ∑ k ∈ Finset.range t, D.weight i k := by
  have h := (D.total i).summable.sum_add_tsum_nat_add t
  rw [(D.total i).tsum_eq] at h
  unfold tailMass
  simp_rw [add_comm t]
  linarith

omit [∀ i, Fintype (A i)] in
lemma cutRow_const (c : Profile A) (w : Player m → ℕ → ℝ) (h0 hn hs) (i : Player m) (t : ℕ)
    (d : PMF (A i)) (a : A i) :
    cutRow (constSchedule c w h0 hn hs) i t d a =
      (1 - tailMass (constSchedule c w h0 hn hs) i t) * (c i a).toReal +
        tailMass (constSchedule c w h0 hn hs) i t * (d a).toReal := by
  unfold cutRow
  rw [tailMass_eq]
  simp only [constSchedule, ← Finset.sum_mul]
  ring

omit [∀ i, Fintype (A i)] in
lemma cutRow_mem {c : Profile A} (D : Schedule c) (i : Player m) (t : ℕ) (d : PMF (A i))
    (a : A i) : cutRow D i t d a ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := tailMass_eq D i t
  have h2 : 0 ≤ tailMass D i t := tsum_nonneg fun k ↦ (D.bounds i _).1
  have h3 : ∑ k ∈ Finset.range t, D.weight i k * (D.stage i k a).toReal ≤
      ∑ k ∈ Finset.range t, D.weight i k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (D.bounds i k).1 (pmf_mem _ a).2
  have h4 : 0 ≤ ∑ k ∈ Finset.range t, D.weight i k * (D.stage i k a).toReal :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (D.bounds i k).1 (pmf_mem _ a).1
  have h5 := pmf_mem d a
  unfold cutRow
  constructor <;> nlinarith [h5.1, h5.2]

/-- One punishment suffices to bound the infimum in Theorem 12. -/
lemma cut_le {c : Profile A} (D : Schedule c) (G : Game A) (i : Player m) (t : ℕ)
    (d : PMF (A i)) (s : Profile A) (v : ℝ) (h : productPay G (cutRows D i t d s) i ≤ v) :
    (⨅ s : Profile A, productPay G (cutRows D i t d s) i) ≤ v := by
  refine (ciInf_le ⟨-∑ a : Actions A, |G.u a i|, ?_⟩ s).trans h
  rintro _ ⟨s, rfl⟩
  refine productPay_bound G _ i fun j a ↦ ?_
  unfold cutRows
  by_cases hj : j = i
  · subst hj; simpa using cutRow_mem D j t d a
  · simpa [hj] using cutRow_mem D j (t + 1) (s j) a

end General

lemma pmf_false (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
  have h := p.tsum_coe
  rw [tsum_bool] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h'
  linarith

lemma pmf_ext {p q : PMF Bool} (h : (p true).toReal = (q true).toReal) : p = q := by
  ext a
  rw [← ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _) (q.apply_ne_top _)]
  cases a
  · rw [pmf_false, pmf_false, h]
  · exact h

/-- The fair coin. -/
def half : PMF Bool := PMF.ofFintype (fun _ ↦ 2⁻¹) (by
  simpa using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)

lemma half_true : (half true).toReal = 1 / 2 := by simp [half]

/-- All mass at time one. -/
def w1 (t : ℕ) : ℝ := if t = 1 then 1 else 0
/-- Masses 1/2, 1/4, ... from time two on. -/
def w2 (t : ℕ) : ℝ := if 2 ≤ t then (1 / 2) ^ (t - 1) else 0

lemma w1_nonneg (t : ℕ) : 0 ≤ w1 t := by unfold w1; split_ifs <;> norm_num
lemma w2_nonneg (t : ℕ) : 0 ≤ w2 t := by unfold w2; split_ifs <;> positivity
lemma w1_sum : HasSum w1 1 := hasSum_ite_eq 1 1
lemma w2_sum : HasSum w2 1 := by
  rw [← hasSum_nat_add_iff' 2]
  have h : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2) ^ n) 1 := by
    have := (hasSum_geometric_two).mul_left (1 / 2 : ℝ)
    simpa using this
  convert h using 1
  · funext n; simp [w2, pow_succ, mul_comm]
  · simp [Finset.sum_range_succ, w2]
lemma w1_part (t : ℕ) : ∑ k ∈ Finset.range (t + 2), w1 k = 1 := by
  simp [w1]
lemma w2_part (t : ℕ) : ∑ k ∈ Finset.range (t + 2), w2 k = 1 - (1 / 2) ^ t := by
  induction t with
  | zero => simp [Finset.sum_range_succ, w2]
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by ring, Finset.sum_range_succ, ih]
    simp [w2, pow_succ]; ring

/-! ### Game B -/

def cB : Profile (Binary 3) := ![half, PMF.pure false, PMF.pure false]
def wB : Fin 3 → ℕ → ℝ := ![w1, w2, w2]

lemma payoffB (s : Profile (Binary 3)) :
    payoff gameB s 0 = (2 * (s 0 true).toReal - 1) * (1 - (s 1 true).toReal) *
      (1 - (s 2 true).toReal) + 3 * ((s 1 true).toReal + (s 2 true).toReal) -
      8 * ((s 1 true).toReal * (s 2 true).toReal) ∧
    payoff gameB s 1 =
      1 - 2 * (s 0 true).toReal - (s 1 true).toReal - (s 2 true).toReal ∧
    payoff gameB s 2 = - (s 1 true).toReal - (s 2 true).toReal :=
  payB _ fun i ↦ pmf_false (s i)

lemma cB0 : (cB 0 true).toReal = 1 / 2 := half_true
lemma cB1 : (cB 1 true).toReal = 0 := by simp [cB]
lemma cB2 : (cB 2 true).toReal = 0 := by simp [cB]

lemma payoff_cB : payoff gameB cB = 0 := by
  obtain ⟨h0, h1, h2⟩ := payoffB cB
  rw [cB0, cB1, cB2] at *
  funext i
  fin_cases i
  · exact h0.trans (by norm_num)
  · exact h1.trans (by norm_num)
  · exact h2.trans (by norm_num)

lemma eq_cB {s : Profile (Binary 3)} (h0 : (s 0 true).toReal = 1 / 2)
    (h1 : (s 1 true).toReal = 0) (h2 : (s 2 true).toReal = 0) : s = cB := by
  funext i
  fin_cases i
  · exact pmf_ext (h0.trans cB0.symm)
  · exact pmf_ext (h1.trans cB1.symm)
  · exact pmf_ext (h2.trans cB2.symm)

lemma paretoB : StrictPareto gameB cB := by
  intro s hs
  by_contra hcon
  push Not at hcon
  rw [payoff_cB] at hcon
  obtain ⟨h0, h1, h2⟩ := payoffB s
  have k0 := hcon 0
  have k1 := hcon 1
  have k2 := hcon 2
  rw [h0] at k0
  rw [h1] at k1
  rw [h2] at k2
  change (0 : ℝ) ≤ _ at k0 k1 k2
  have p1 := (pmf_mem (s 1) true).1
  have p2 := (pmf_mem (s 2) true).1
  have e1 : (s 1 true).toReal = 0 := by linarith
  have e2 : (s 2 true).toReal = 0 := by linarith
  rw [e1, e2] at k0 k1
  exact hs (eq_cB (by linarith) e1 e2)

lemma limitB : StrictInLimit gameB cB := by
  intro s hs
  by_contra hcon
  push Not at hcon
  rw [payoff_cB] at hcon
  have key : ∀ j, 0 ≤ payoff gameB (Function.update cB 0 (s 0)) j +
      payoff gameB (Function.update cB 1 (s 1)) j +
      payoff gameB (Function.update cB 2 (s 2)) j := by
    intro j
    have := hcon j
    rw [show ∀ f : Player 2 → ℝ, ∑ j, f j = f 0 + f 1 + f 2 from Fin.sum_univ_three] at this
    simpa using this
  have a := payoffB (Function.update cB 0 (s 0))
  have b := payoffB (Function.update cB 1 (s 1))
  have c := payoffB (Function.update cB 2 (s 2))
  have n01 : (0 : Player 2) ≠ 1 := by decide
  have n02 : (0 : Player 2) ≠ 2 := by decide
  have n12 : (1 : Player 2) ≠ 2 := by decide
  simp only [Function.update_self, Function.update_of_ne n01, Function.update_of_ne n02,
    Function.update_of_ne n12, Function.update_of_ne n01.symm, Function.update_of_ne n02.symm,
    Function.update_of_ne n12.symm, cB0, cB1, cB2] at a b c
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  rw [a.1, b.1, c.1] at k0
  rw [a.2.1, b.2.1, c.2.1] at k1
  rw [a.2.2, b.2.2, c.2.2] at k2
  have p1 := (pmf_mem (s 1) true).1
  have p2 := (pmf_mem (s 2) true).1
  have e1 : (s 1 true).toReal = 0 := by linarith
  have e2 : (s 2 true).toReal = 0 := by linarith
  rw [e1, e2] at k0 k1
  exact hs (eq_cB (by linarith) e1 e2)

lemma irB : StrictIR gameB 0 := by
  intro i
  fin_cases i
  · refine minimax_lt gameB 0 0 (fun _ ↦ PMF.pure true) fun a ↦ ?_
    rw [(payoffB _).1]
    norm_num [Function.update_of_ne (show (1 : Player 2) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Player 2) ≠ 0 by decide)]
  · refine minimax_lt gameB 1 0 (fun _ ↦ PMF.pure true) fun a ↦ ?_
    rw [(payoffB _).2.1]
    have := (pmf_mem (PMF.pure a : PMF Bool) true).1
    simp only [Function.update_self, Function.update_of_ne (show (0 : Player 2) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Player 2) ≠ 1 by decide)]
    have e : ((PMF.pure true : PMF Bool) true).toReal = 1 := by simp
    rw [e]; linarith
  · refine minimax_lt gameB 2 0 (fun _ ↦ PMF.pure true) fun a ↦ ?_
    rw [(payoffB _).2.2]
    have := (pmf_mem (PMF.pure a : PMF Bool) true).1
    simp only [Function.update_self, Function.update_of_ne (show (1 : Player 2) ≠ 2 by decide)]
    have e : ((PMF.pure true : PMF Bool) true).toReal = 1 := by simp
    rw [e]; linarith

lemma test12B : Test12 gameB cB (1 / 2) := by
  let D : Schedule cB := constSchedule cB wB
    (by intro i; fin_cases i <;> simp [wB, w1, w2])
    (by intro i t; fin_cases i <;> [exact w1_nonneg t; exact w2_nonneg t; exact w2_nonneg t])
    (by intro i; fin_cases i <;> [exact w1_sum; exact w2_sum; exact w2_sum])
  have hcut : ∀ i t d, cutRow D i t d true = (1 - tailMass D i t) * (cB i true).toReal +
      tailMass D i t * (d true).toReal := fun i t d ↦ cutRow_const _ _ _ _ _ i t d true
  have T0 : tailMass D 0 1 = 1 := by
    rw [tailMass_eq]; change 1 - ∑ k ∈ Finset.range 1, w1 k = 1; simp [w1]
  have T0' : ∀ t, tailMass D 0 (t + 2) = 0 := fun t ↦ by
    rw [tailMass_eq]; change 1 - ∑ k ∈ Finset.range (t + 2), w1 k = 0; rw [w1_part, sub_self]
  have T1 : tailMass D 1 1 = 1 := by
    rw [tailMass_eq]; change 1 - ∑ k ∈ Finset.range 1, w2 k = 1; simp [w2]
  have T1' : ∀ t, tailMass D 1 (t + 2) = (1 / 2) ^ t := fun t ↦ by
    rw [tailMass_eq]; change 1 - ∑ k ∈ Finset.range (t + 2), w2 k = _; rw [w2_part]; ring
  have T2 : ∀ t, tailMass D 2 t = tailMass D 1 t := fun t ↦ by
    rw [tailMass_eq, tailMass_eq]; rfl
  have hhalf : ∀ t, tailMass D 1 (t + 1) ≤ 2 * tailMass D 1 (t + 2) := by
    intro t
    cases t with
    | zero => rw [T1, T1']; norm_num
    | succ t => rw [T1' t, T1' (t + 1), pow_succ]; linarith
  have hsum : ∀ (i t d s j), cutRows D i t d s j false = 1 - cutRows D i t d s j true := by
    intro i t d s j
    have : ∀ j t d, cutRow D j t d false = 1 - cutRow D j t d true := by
      intro j t d
      rw [hcut]
      refine (cutRow_const _ _ _ _ _ j t d false).trans ?_
      rw [pmf_false, pmf_false]
      ring
    unfold cutRows
    by_cases hj : j = i
    · subst hj; simpa using this j t d
    · simpa [hj] using this j (t + 1) (s j)
  have n01 : (0 : Player 2) ≠ 1 := by decide
  have n02 : (0 : Player 2) ≠ 2 := by decide
  have n12 : (1 : Player 2) ≠ 2 := by decide
  have ht : ((PMF.pure true : PMF Bool) true).toReal = 1 := by simp
  refine ⟨D, fun i t ht1 d ↦ ?_⟩
  obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hd := (pmf_mem d true).1
  rw [payoff_cB]
  change _ ≤ (0 : ℝ) - 1 / 2 * _
  fin_cases i
  · cases t with
    | zero =>
      refine cut_le D gameB 0 1 d (fun _ ↦ PMF.pure true) _ ?_
      rw [(payB _ (hsum 0 1 d _)).1]
      simp only [cutRows, Function.update_self, Function.update_of_ne n01.symm,
        Function.update_of_ne n02.symm, hcut, T2, T0, T1' 0, ht]
      change _ ≤ (0 : ℝ) - 1 / 2 * tailMass D 0 1
      rw [T0]
      norm_num
    | succ t =>
      refine cut_le D gameB 0 (t + 2) d cB _ ?_
      rw [(payB _ (hsum 0 (t + 2) d _)).1]
      simp only [cutRows, Function.update_self, Function.update_of_ne n01.symm,
        Function.update_of_ne n02.symm, hcut, T0', cB0, cB1, cB2]
      change _ ≤ (0 : ℝ) - 1 / 2 * tailMass D 0 (t + 2)
      rw [T0']
      norm_num
  · refine cut_le D gameB 1 (t + 1) d (fun _ ↦ PMF.pure true) _ ?_
    rw [(payB _ (hsum 1 (t + 1) d _)).2.1]
    simp only [cutRows, Function.update_self, Function.update_of_ne n01,
      Function.update_of_ne n12.symm, hcut, T0', T2, cB0, cB1, cB2, ht]
    change _ ≤ (0 : ℝ) - 1 / 2 * tailMass D 1 (t + 1)
    have h1 := hhalf t
    have h2 : 0 ≤ tailMass D 1 (t + 1) := tsum_nonneg fun k ↦ (D.bounds 1 _).1
    nlinarith [mul_nonneg h2 hd]
  · refine cut_le D gameB 2 (t + 1) d (fun _ ↦ PMF.pure true) _ ?_
    rw [(payB _ (hsum 2 (t + 1) d _)).2.2]
    simp only [cutRows, Function.update_self, Function.update_of_ne n12, hcut, T2, cB1, cB2, ht]
    change _ ≤ (0 : ℝ) - 1 / 2 * tailMass D 2 (t + 1)
    rw [T2]
    have h1 := hhalf t
    have h2 : 0 ≤ tailMass D 1 (t + 1) := tsum_nonneg fun k ↦ (D.bounds 1 _).1
    nlinarith [mul_nonneg h2 hd]

/-! ### Game C -/

def cC : Profile (Binary 2) := ![half, PMF.pure true]
/-- All mass at time two. -/
def w3 (t : ℕ) : ℝ := if t = 2 then 1 else 0
lemma w3_nonneg (t : ℕ) : 0 ≤ w3 t := by unfold w3; split_ifs <;> norm_num
def wC : Fin 2 → ℕ → ℝ := ![w1, w3]

lemma cC0 : (cC 0 true).toReal = 1 / 2 := half_true
lemma cC1 : (cC 1 true).toReal = 1 := by simp [cC]

lemma payoff_cC : payoff gameC cC = 0 := by
  obtain ⟨h0, h1⟩ := payC (fun j a ↦ (cC j a).toReal) fun i ↦ pmf_false (cC i)
  simp only [cC0, cC1] at h0 h1
  funext i
  fin_cases i
  · exact h0.trans (by norm_num)
  · exact h1.trans (by norm_num)

lemma test12C : Test12 gameC cC 0 := by
  let D : Schedule cC := constSchedule cC wC
    (by intro i; fin_cases i <;> simp [wC, w1, w3])
    (by intro i t; fin_cases i <;> [exact w1_nonneg t; exact w3_nonneg t])
    (by intro i; fin_cases i <;> [exact w1_sum; exact hasSum_ite_eq 2 1])
  have hcut : ∀ i t d, cutRow D i t d true = (1 - tailMass D i t) * (cC i true).toReal +
      tailMass D i t * (d true).toReal := fun i t d ↦ cutRow_const _ _ _ _ _ i t d true
  have T0' : ∀ t, tailMass D 0 (t + 2) = 0 := fun t ↦ by
    rw [tailMass_eq]; change 1 - ∑ k ∈ Finset.range (t + 2), w1 k = 0; rw [w1_part, sub_self]
  have T1 : tailMass D 1 2 = 1 := by
    rw [tailMass_eq]; change 1 - ∑ k ∈ Finset.range 2, w3 k = 1
    simp [w3]
  have hsum : ∀ (i t d s j), cutRows D i t d s j false = 1 - cutRows D i t d s j true := by
    intro i t d s j
    have : ∀ j t d, cutRow D j t d false = 1 - cutRow D j t d true := by
      intro j t d
      rw [hcut]
      refine (cutRow_const _ _ _ _ _ j t d false).trans ?_
      rw [pmf_false, pmf_false]
      ring
    unfold cutRows
    by_cases hj : j = i
    · subst hj; simpa using this j t d
    · simpa [hj] using this j (t + 1) (s j)
  have n01 : (0 : Player 1) ≠ 1 := by decide
  have hf : ((PMF.pure false : PMF Bool) true).toReal = 0 := by simp
  refine ⟨D, fun i t ht1 d ↦ ?_⟩
  obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [payoff_cC]
  change _ ≤ (0 : ℝ) - 0 * _
  rw [zero_mul, sub_zero]
  fin_cases i
  · cases t with
    | zero =>
      refine cut_le D gameC 0 1 d (fun _ ↦ PMF.pure false) _ ?_
      rw [(payC _ (hsum 0 1 d _)).1]
      simp only [cutRows, Function.update_of_ne n01.symm, hcut, T1, hf]
      norm_num
    | succ t =>
      refine cut_le D gameC 0 (t + 2) d cC _ ?_
      rw [(payC _ (hsum 0 (t + 2) d _)).1]
      simp only [cutRows, Function.update_self, hcut, T0', cC0]
      norm_num
  · refine cut_le D gameC 1 (t + 1) d cC _ ?_
    rw [(payC _ (hsum 1 (t + 1) d _)).2]
    have h1 := (cutRow_mem D 1 (t + 1) d true).2
    simp only [cutRows, Function.update_self, Function.update_of_ne n01]
    rw [hcut 0, T0', cC0]
    linarith

end Uncorrelated

end
