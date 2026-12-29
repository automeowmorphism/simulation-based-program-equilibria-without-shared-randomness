module

public import SimProgramEq.Minimax

@[expose] public section

noncomputable section

namespace SimProgramEq

open Finset

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Expected payoff of mixed strategies `x`, `y` (as weight vectors) for the payoff matrix
`U`, whose rows are the player's own actions. -/
def pay (U : A → B → ℝ) (x : A → ℝ) (y : B → ℝ) : ℝ := ∑ a, ∑ b, x a * y b * U a b

/-- The mixture `(1 - p) c + p d`. -/
def mix {ι : Type*} (p : ℝ) (c d : ι → ℝ) : ι → ℝ := fun i ↦ (1 - p) * c i + p * d i

section Algebra

variable (U : A → B → ℝ)

lemma pay_mix_left (p : ℝ) (c d : A → ℝ) (y : B → ℝ) :
    pay U (mix p c d) y = (1 - p) * pay U c y + p * pay U d y := by
  simp only [pay, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma pay_mix_right (q : ℝ) (x : A → ℝ) (e y : B → ℝ) :
    pay U x (mix q e y) = (1 - q) * pay U x e + q * pay U x y := by
  simp only [pay, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma pay_eq_sum_left (x : A → ℝ) (y : B → ℝ) :
    pay U x y = ∑ a, x a * ∑ b, y b * U a b := by
  simp only [pay, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma pay_eq_sum_right (x : A → ℝ) (y : B → ℝ) :
    pay U x y = ∑ b, y b * ∑ a, x a * U a b := by
  simp only [pay, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma pay_single_left [DecidableEq A] (a : A) (y : B → ℝ) :
    pay U (Pi.single a 1) y = ∑ b, y b * U a b := by
  rw [pay_eq_sum_left]
  simp [Pi.single_apply]

lemma pay_single_right [DecidableEq B] (x : A → ℝ) (b : B) :
    pay U x (Pi.single b 1) = ∑ a, x a * U a b := by
  rw [pay_eq_sum_right]
  simp [Pi.single_apply]

lemma mix_mem {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c d : ι → ℝ}
    (hc : c ∈ stdSimplex ℝ ι) (hd : d ∈ stdSimplex ℝ ι) : mix p c d ∈ stdSimplex ℝ ι := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hc.1 i)) (mul_nonneg hp0 (hd.1 i))
  · simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hc.2, hd.2]
    ring

end Algebra

section OneSide

variable [Nonempty B] (U : A → B → ℝ) (c : A → ℝ) (e : B → ℝ)

/-- The most a punisher can take from `x` with a pure action: `-min_b pay U x b`. -/
def ell (x : A → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun b ↦ -∑ a, x a * U a b

/-- The least punishment probability that makes `x` unprofitable, given the opponent's target
`e`: `g₊ / (g₊ + ell)` with `g = pay U x e`. The floor `m > 0` on `ell` changes nothing on
mixed strategies when `m` is the individual-rationality margin, and makes this continuous. -/
def threshold (m : ℝ) (x : A → ℝ) : ℝ :=
  max (pay U x e) 0 / (max (pay U x e) 0 + max (ell U x) m)

/-- The punishment threshold at deviation mass `p`: the largest threshold of the strategies
`(1 - p) c + p d`. -/
def Q (m p : ℝ) : ℝ := sSup ((fun d ↦ threshold U e m (mix p c d)) '' stdSimplex ℝ A)

lemma neg_ell_le_pay {x : A → ℝ} {y : B → ℝ} (hy : y ∈ stdSimplex ℝ B) :
    -ell U x ≤ pay U x y := by
  rw [pay_eq_sum_right]
  have h : ∀ b, -ell U x ≤ ∑ a, x a * U a b := fun b ↦ by
    have := Finset.le_sup' (fun b ↦ -∑ a, x a * U a b) (Finset.mem_univ b)
    simp only [ell] at this ⊢
    linarith
  calc -ell U x = ∑ b, y b * -ell U x := by rw [← Finset.sum_mul, hy.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h b) (hy.1 b)

variable {U} in
/-- Strict individual rationality, as a punishment `s` holding every pure action below `-m`,
bounds `ell` from below by `m`. -/
lemma le_ell {s : B → ℝ} (hs : s ∈ stdSimplex ℝ B) {m : ℝ} (hm : ∀ a, ∑ b, s b * U a b ≤ -m)
    {x : A → ℝ} (hx : x ∈ stdSimplex ℝ A) : m ≤ ell U x := by
  have h1 := neg_ell_le_pay U (x := x) hs
  have h2 : pay U x s ≤ -m := by
    rw [pay_eq_sum_left]
    calc ∑ a, x a * ∑ b, s b * U a b ≤ ∑ a, x a * -m :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hm a) (hx.1 a)
      _ = -m := by rw [← Finset.sum_mul, hx.2, one_mul]
  linarith

end OneSide

section Threshold

variable [Nonempty B] (U : A → B → ℝ) (c : A → ℝ) (e : B → ℝ) {m : ℝ}

lemma continuous_pay_left (y : B → ℝ) : Continuous fun x : A → ℝ ↦ pay U x y := by
  unfold pay; fun_prop

lemma continuous_ell : Continuous fun x : A → ℝ ↦ ell U x := by
  unfold ell
  exact Continuous.finset_sup'_apply _ fun b _ ↦ by fun_prop

lemma continuous_threshold (hm : 0 < m) : Continuous fun x : A → ℝ ↦ threshold U e m x := by
  unfold threshold
  refine Continuous.div ((continuous_pay_left U e).max continuous_const) ?_ fun x ↦ ?_
  · exact ((continuous_pay_left U e).max continuous_const).add
      ((continuous_ell U).max continuous_const)
  · have := le_max_right (ell U x) m
    have := le_max_right (pay U x e) 0
    positivity

lemma threshold_nonneg (hm : 0 < m) (x : A → ℝ) : 0 ≤ threshold U e m x := by
  unfold threshold
  have := le_max_right (ell U x) m
  exact div_nonneg (le_max_right _ _) (by positivity)

lemma threshold_lt_one (hm : 0 < m) (x : A → ℝ) : threshold U e m x < 1 := by
  unfold threshold
  have := le_max_right (ell U x) m
  have := le_max_right (pay U x e) 0
  rw [div_lt_one (by positivity)]
  linarith

lemma continuous_mix : Continuous fun pd : ℝ × (A → ℝ) ↦ mix pd.1 c pd.2 := by
  unfold mix; fun_prop

lemma continuous_threshold_mix (hm : 0 < m) :
    Continuous fun pd : ℝ × (A → ℝ) ↦ threshold U e m (mix pd.1 c pd.2) :=
  (continuous_threshold U e hm).comp (continuous_mix c)

variable [Nonempty A]

lemma stdSimplex_nonempty' : (stdSimplex ℝ A).Nonempty := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨_, single_mem_stdSimplex ℝ a⟩

lemma Q_attained (hm : 0 < m) (p : ℝ) :
    ∃ d ∈ stdSimplex ℝ A, threshold U e m (mix p c d) = Q U c e m p := by
  have hcont : Continuous fun d ↦ threshold U e m (mix p c d) :=
    Continuous.comp (g := threshold U e m) (f := fun d ↦ mix p c d)
      (continuous_threshold U e hm) (by unfold mix; fun_prop)
  obtain ⟨d, hd, hmax⟩ := (isCompact_stdSimplex ℝ A).exists_isMaxOn stdSimplex_nonempty'
    hcont.continuousOn
  have hG : IsGreatest ((fun d ↦ threshold U e m (mix p c d)) '' stdSimplex ℝ A)
      (threshold U e m (mix p c d)) := by
    refine ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨d', hd', rfl⟩
    exact hmax hd'
  refine ⟨d, hd, ?_⟩
  rw [Q, hG.csSup_eq]

lemma threshold_le_Q (hm : 0 < m) (p : ℝ) {d : A → ℝ} (hd : d ∈ stdSimplex ℝ A) :
    threshold U e m (mix p c d) ≤ Q U c e m p := by
  refine le_csSup ⟨1, ?_⟩ ⟨d, hd, rfl⟩
  rintro _ ⟨d', -, rfl⟩
  exact (threshold_lt_one U e hm _).le

lemma Q_nonneg (hm : 0 < m) (p : ℝ) : 0 ≤ Q U c e m p := by
  obtain ⟨d, -, hd⟩ := Q_attained U c e hm p
  rw [← hd]
  exact threshold_nonneg U e hm _

lemma Q_lt_one (hm : 0 < m) (p : ℝ) : Q U c e m p < 1 := by
  obtain ⟨d, -, hd⟩ := Q_attained U c e hm p
  rw [← hd]
  exact threshold_lt_one U e hm _

lemma continuous_Q (hm : 0 < m) : Continuous fun p ↦ Q U c e m p :=
  (isCompact_stdSimplex ℝ A).continuous_sSup (f := fun p d ↦ threshold U e m (mix p c d))
    (continuous_threshold_mix U c e hm)

lemma Q_mono (hm : 0 < m) (hc : c ∈ stdSimplex ℝ A) {p p' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p') :
    Q U c e m p ≤ Q U c e m p' := by
  obtain ⟨d, hd, hdQ⟩ := Q_attained U c e hm p
  rcases hp.eq_or_lt with rfl | hp0
  · have h0 : mix 0 c d = mix p' c c := by ext; simp only [mix]; ring
    rw [← hdQ, h0]
    exact threshold_le_Q U c e hm p' hc
  have hp'0 : 0 < p' := hp0.trans_le hpp
  have h : mix p c d = mix p' c (mix (p / p') c d) := by
    ext i; simp only [mix]; field_simp; ring
  rw [← hdQ, h]
  refine threshold_le_Q U c e hm p' (mix_mem (div_nonneg hp hp'0.le) ?_ hc hd)
  exact (div_le_one hp'0).mpr hpp

end Threshold

section Common

variable [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
  (U : A → B → ℝ) (c : A → ℝ) (e : B → ℝ) {m : ℝ}

lemma sum_mul_pay_mix_single_left {p : ℝ} {d : A → ℝ} (hd : d ∈ stdSimplex ℝ A) (z : B → ℝ) :
    ∑ a, d a * pay U (mix p c (Pi.single a 1)) z = pay U (mix p c d) z := by
  simp only [pay_mix_left, pay_single_left, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hd.2, one_mul, pay_eq_sum_left U d z]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma sum_mul_pay_mix_single_right {q : ℝ} {y : B → ℝ} (hy : y ∈ stdSimplex ℝ B)
    (x : A → ℝ) : ∑ b, y b * pay U x (mix q e (Pi.single b 1)) = pay U x (mix q e y) := by
  simp only [pay_mix_right, pay_single_right, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hy.2, one_mul, pay_eq_sum_right U x y]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Common punishment.** Above the threshold `Q p`, one punishment `y` (played with
probability `q`) makes every strategy `(1 - p) c + p d` lose at least `m (q - Q p)`. -/
lemma exists_common_punishment (hm : 0 < m) {s : B → ℝ} (hs : s ∈ stdSimplex ℝ B)
    (hsm : ∀ a, ∑ b, s b * U a b ≤ -m) (hc : c ∈ stdSimplex ℝ A) {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq : Q U c e m p ≤ q) (hq1 : q ≤ 1) :
    ∃ y ∈ stdSimplex ℝ B, ∀ d ∈ stdSimplex ℝ A,
      pay U (mix p c d) (mix q e y) ≤ -m * (q - Q U c e m p) := by
  set M : A → B → ℝ := fun a b ↦ pay U (mix p c (Pi.single a 1)) (mix q e (Pi.single b 1))
  have key : ∀ d ∈ stdSimplex ℝ A, ∀ y ∈ stdSimplex ℝ B,
      ∑ a, ∑ b, d a * y b * M a b = pay U (mix p c d) (mix q e y) := by
    intro d hd y hy
    rw [← sum_mul_pay_mix_single_left U c hd]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← sum_mul_pay_mix_single_right U e hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨y, hy, hle⟩ := exists_mixed_le_of_forall M (-m * (q - Q U c e m p)) fun d hd ↦ by
    set x := mix p c d
    have hx : x ∈ stdSimplex ℝ A := mix_mem hp0 hp1 hc hd
    obtain ⟨b0, -, hb0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun b ↦ -∑ a, x a * U a b)
    have hell : ell U x = -∑ a, x a * U a b0 := hb0
    have hmℓ : m ≤ ell U x := le_ell hs hsm hx
    refine ⟨Pi.single b0 1, single_mem_stdSimplex ℝ b0, ?_⟩
    rw [key d hd _ (single_mem_stdSimplex ℝ b0), pay_mix_right, pay_single_right]
    rw [← neg_neg (∑ a, x a * U a b0), ← hell]
    have hH := threshold_le_Q U c e hm p hd
    have hQ0 := Q_nonneg U c e hm p
    set g := pay U x e
    set ℓ := ell U x
    have hmax : max ℓ m = ℓ := max_eq_left hmℓ
    have hthr : threshold U e m x = max g 0 / (max g 0 + ℓ) := by
      simp only [threshold, hmax, g, ℓ]
    rcases le_or_gt 0 g with hg | hg
    · rw [hthr, max_eq_left hg] at hH
      have hpos : 0 < g + ℓ := by linarith
      rw [div_le_iff₀ hpos] at hH
      nlinarith
    · nlinarith
  refine ⟨y, hy, fun d hd ↦ ?_⟩
  rw [← key d hd y hy]
  calc ∑ a, ∑ b, d a * y b * M a b = ∑ a, d a * ∑ b, y b * M a b := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ a, d a * (-m * (q - Q U c e m p)) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle a) (hd.1 a)
    _ = _ := by rw [← Finset.sum_mul, hd.2, one_mul]

end Common

section Small

variable [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
  (U : A → B → ℝ) (c : A → ℝ) (e : B → ℝ) {m : ℝ}

/-- The best pure gain against `e`. -/
def gain : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a ↦ pay U (Pi.single a 1) e

/-- The largest payoff entry. -/
def top : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ab : A × B ↦ U ab.1 ab.2

lemma pay_le_gain {d : A → ℝ} (hd : d ∈ stdSimplex ℝ A) : pay U d e ≤ gain U e := by
  have h : ∀ a, pay U (Pi.single a 1) e ≤ gain U e := fun a ↦
    Finset.le_sup' (fun a ↦ pay U (Pi.single a 1) e) (Finset.mem_univ a)
  calc pay U d e = ∑ a, d a * pay U (Pi.single a 1) e := by
        rw [pay_eq_sum_left]; simp only [pay_single_left]
    _ ≤ ∑ a, d a * gain U e := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (hd.1 a)
    _ = gain U e := by rw [← Finset.sum_mul, hd.2, one_mul]

lemma gain_nonneg (hc : c ∈ stdSimplex ℝ A) (h0 : pay U c e = 0) : 0 ≤ gain U e :=
  h0 ▸ pay_le_gain U e hc

/-- Near zero the threshold grows at most like `p · gain / ell c`. -/
lemma Q_mul_le (hm : 0 < m) (hc : c ∈ stdSimplex ℝ A) (h0 : pay U c e = 0) {p : ℝ}
    (hp0 : 0 ≤ p) :
    Q U c e m p * (ell U c - p * (ell U c + top U)) ≤ p * gain U e := by
  obtain ⟨d, hd, hdQ⟩ := Q_attained U c e hm p
  rw [← hdQ]
  set x := mix p c d
  obtain ⟨b0, -, hb0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b ↦ -∑ a, c a * U a b)
  have hL : ell U c = -∑ a, c a * U a b0 := hb0
  have hcol : ∑ a, d a * U a b0 ≤ top U := by
    calc ∑ a, d a * U a b0 ≤ ∑ a, d a * top U := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun ab : A × B ↦ U ab.1 ab.2)
            (Finset.mem_univ (a, b0))) (hd.1 a)
      _ = top U := by rw [← Finset.sum_mul, hd.2, one_mul]
  have hellx : ell U c - p * (ell U c + top U) ≤ ell U x := by
    have h1 : -∑ a, x a * U a b0 ≤ ell U x :=
      Finset.le_sup' (fun b ↦ -∑ a, x a * U a b) (Finset.mem_univ b0)
    have h2 : ∑ a, x a * U a b0 = (1 - p) * ∑ a, c a * U a b0 + p * ∑ a, d a * U a b0 := by
      simp only [x, mix, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2] at h1
    nlinarith
  have hg : pay U x e ≤ p * gain U e := by
    rw [pay_mix_left, h0]
    nlinarith [pay_le_gain U e hd]
  have hG := gain_nonneg U c e hc h0
  set g := pay U x e
  set M := max (ell U x) m
  have hM : ell U x ≤ M := le_max_left _ _
  have hMm : m ≤ M := le_max_right _ _
  have hT : threshold U e m x * (max g 0 + M) = max g 0 := by
    unfold threshold
    have := le_max_right g 0
    field_simp
    simp only [g, M]
    ring
  have hT0 := threshold_nonneg U e hm x
  have hgp : max g 0 ≤ p * gain U e := max_le hg (mul_nonneg hp0 hG)
  have := le_max_right g 0
  nlinarith

end Small

section Pareto

variable [Nonempty A] [Nonempty B] (U : A → B → ℝ) (c : A → ℝ) (e : B → ℝ) {m : ℝ}

lemma threshold_eq_zero {x : A → ℝ} (h : pay U x e ≤ 0) :
    threshold U e m x = 0 := by
  simp [threshold, max_eq_right h]

lemma Q_zero (hm : 0 < m) (h0 : pay U c e = 0) : Q U c e m 0 = 0 := by
  have hmix : ∀ d : A → ℝ, mix 0 c d = c := fun d ↦ by ext; simp [mix]
  apply le_antisymm _ (by
    have : (stdSimplex ℝ A).Nonempty := by
      classical
      obtain ⟨b⟩ := (inferInstance : Nonempty A)
      exact ⟨_, single_mem_stdSimplex ℝ b⟩
    obtain ⟨d, hd⟩ := this
    have := threshold_le_Q U c e hm 0 hd
    rw [hmix, threshold_eq_zero U e h0.le] at this
    exact this)
  apply csSup_le
  · classical
    obtain ⟨b⟩ := (inferInstance : Nonempty A)
    exact ⟨_, _, single_mem_stdSimplex ℝ b, rfl⟩
  rintro _ ⟨d, -, rfl⟩
  show threshold U e m (mix 0 c d) ≤ 0
  rw [hmix, threshold_eq_zero U e h0.le]

/-- A strategy with positive threshold `T` is not deterred by any punishment played with
probability at most `T`. -/
lemma pay_mix_nonneg (hm : 0 < m) {x : A → ℝ} (hℓ : m ≤ ell U x)
    (hT : 0 < threshold U e m x) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ threshold U e m x) {z : B → ℝ} (hz : z ∈ stdSimplex ℝ B) :
    0 ≤ pay U x (mix r e z) := by
  have hg : 0 < pay U x e := by
    by_contra h
    push Not at h
    rw [threshold_eq_zero U e h] at hT
    exact lt_irrefl _ hT
  set g := pay U x e
  set ℓ := ell U x
  have hT' : threshold U e m x = g / (g + ℓ) := by
    simp only [threshold, max_eq_left hg.le, max_eq_left hℓ, g, ℓ]
  have hpos : 0 < g + ℓ := by linarith
  rw [hT', le_div_iff₀ hpos] at hr
  rw [pay_mix_right]
  have := neg_ell_le_pay U (x := x) hz
  nlinarith

end Pareto

end SimProgramEq
