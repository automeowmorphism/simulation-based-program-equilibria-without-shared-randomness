module

public import SimProgramEq.NoGain
public import SimProgramEq.Geometric

@[expose] public section

/-!
# The equilibrium in the measurable model

Mixed strategies as real vectors, the normalized game, and the two programs built from the
tails of `exists_tails_geom`.
-/

open MeasureTheory Set SimProgramEq
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A B : Type} [Fintype A] [Fintype B]

/-- A mixed strategy as a real vector. -/
def vec (p : PMF A) (a : A) : ℝ := (p a).toReal

lemma vec_mem (p : PMF A) : vec p ∈ stdSimplex ℝ A := by
  refine ⟨fun a ↦ ENNReal.toReal_nonneg, ?_⟩
  simp only [vec]
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]

lemma payoff_eq (u : A → B → ℝ) (x : PMF A) (y : PMF B) :
    payoff u x y = pay u (vec x) (vec y) := by
  simp only [payoff, pay, vec, ENNReal.toReal_mul]

lemma payoff_pure_left (u : A → B → ℝ) (a : A) (y : PMF B) :
    payoff u (PMF.pure a) y = ∑ b, vec y b * u a b := by
  simp only [payoff, PMF.pure_apply, vec, ENNReal.toReal_mul]
  rw [Finset.sum_eq_single a (fun a' _ h ↦ by simp [h]) (by simp)]
  simp

lemma payoff_pure_right (u : A → B → ℝ) (x : PMF A) (b : B) :
    payoff u x (PMF.pure b) = ∑ a, vec x a * u a b := by
  simp only [payoff, PMF.pure_apply, vec, ENNReal.toReal_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single b (fun b' _ h ↦ by simp [h]) (by simp)]
  simp

/-- A real probability vector as a mixed strategy. -/
def toPMF {x : A → ℝ} (hx : x ∈ stdSimplex ℝ A) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (x a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hx.1 a, hx.2, ENNReal.ofReal_one])

lemma vec_toPMF {x : A → ℝ} (hx : x ∈ stdSimplex ℝ A) : vec (toPMF hx) = x :=
  funext fun a ↦ by simp [vec, toPMF, ENNReal.toReal_ofReal (hx.1 a)]

lemma pay_sub_const (U : A → B → ℝ) (v : ℝ) {x : A → ℝ} {y : B → ℝ}
    (hx : x ∈ stdSimplex ℝ A) (hy : y ∈ stdSimplex ℝ B) :
    pay (fun a b ↦ U a b - v) x y = pay U x y - v := by
  have h1 : ∑ a, ∑ b, x a * y b = 1 := by
    rw [← Finset.sum_mul_sum, hx.2, hy.2, one_mul]
  simp only [pay, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]

lemma pay_flip (U : A → B → ℝ) (x : A → ℝ) (y : B → ℝ) :
    pay (fun b a ↦ U a b) y x = pay U x y := by
  simp only [pay]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The game with the target payoffs subtracted is normalized in the sense of Section 5. -/
lemma normalized (u : Fin 2 → A → B → ℝ) (c : PMF A) (d : PMF B) (hir : StrictIR u c d)
    (hp : StrictParetoLimit u c d) :
    Normalized (fun a b ↦ u 0 a b - payoff (u 0) c d) (fun b a ↦ u 1 a b - payoff (u 1) c d)
      (vec c) (vec d) where
  mem₁ := vec_mem c
  mem₂ := vec_mem d
  zero₁ := by rw [pay_sub_const _ _ (vec_mem c) (vec_mem d), ← payoff_eq, sub_self]
  zero₂ := by
    rw [pay_flip (fun a b ↦ u 1 a b - payoff (u 1) c d), pay_sub_const _ _ (vec_mem c)
      (vec_mem d), ← payoff_eq, sub_self]
  ir₁ := by
    obtain ⟨y, hy⟩ := hir.1
    refine ⟨vec y, vec_mem y, fun a ↦ ?_⟩
    have := hy a
    rw [payoff_pure_left] at this
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (vec_mem y).2, one_mul]
    linarith
  ir₂ := by
    obtain ⟨x, hx⟩ := hir.2
    refine ⟨vec x, vec_mem x, fun b ↦ ?_⟩
    have := hx b
    rw [payoff_pure_right] at this
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (vec_mem x).2, one_mul]
    linarith
  po := by
    intro x hx y hy hne
    have hne' : (toPMF hx, toPMF hy) ≠ (c, d) := by
      intro h
      simp only [Prod.mk.injEq] at h
      apply hne
      rw [← vec_toPMF hx, ← vec_toPMF hy, h.1, h.2]
    obtain ⟨⟨i, hi⟩, -⟩ := hp _ _ hne'
    rw [payoff_eq (u i) (toPMF hx), vec_toPMF, vec_toPMF] at hi
    rw [pay_flip (fun a b ↦ u 1 a b - payoff (u 1) c d), pay_sub_const _ _ hx hy,
      pay_sub_const _ _ hx hy]
    fin_cases i
    · left; simpa using hi
    · right; simpa using hi
  spo := by
    intro x hx y hy hne
    have hne' : (toPMF hx, toPMF hy) ≠ (c, d) := by
      intro h
      simp only [Prod.mk.injEq] at h
      apply hne
      rw [← vec_toPMF hx, ← vec_toPMF hy, h.1, h.2]
    obtain ⟨-, ⟨i, hi⟩⟩ := hp _ _ hne'
    rw [payoff_eq (u i) (toPMF hx), payoff_eq (u i) c (toPMF hy), vec_toPMF, vec_toPMF] at hi
    rw [pay_flip (fun a b ↦ u 1 a b - payoff (u 1) c d),
      pay_flip (fun a b ↦ u 1 a b - payoff (u 1) c d), pay_sub_const _ _ hx (vec_mem d),
      pay_sub_const _ _ (vec_mem c) hy, pay_sub_const _ _ hx (vec_mem d),
      pay_sub_const _ _ (vec_mem c) hy]
    fin_cases i
    · left; simpa using hi
    · right; have : (⟨1, by norm_num⟩ : Fin 2) = 1 := rfl
      rw [this] at hi; linarith

/-- Expected utility of runs is the payoff of their laws. -/
lemma programPayoff_eq (u : A → B → ℝ) (f : Tape → Option A) (g : Tape → Option B) :
    programPayoff u f g = pay u (law f) (law g) := by
  simp only [programPayoff, pay, law]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show {r : Tape × Tape | f r.1 = some a ∧ g r.2 = some b} =
    {r | f r = some a} ×ˢ {r | g r = some b} from rfl, Measure.prod_prod, ENNReal.toReal_mul]


lemma Plan.Good.avg_mem {A B : Type} [Fintype A] [Fintype B] {π : Plan A B} (h : π.Good) :
    avg π.tail π.base ∈ stdSimplex ℝ A :=
  SimProgramEq.avg_mem h.tail.zero h.tail.anti.antitone h.tail.lim
    (fun t ↦ (h.tail.pos t).le) h.base

section Plans

variable [Nonempty A] [Nonempty B] {π₁ : Plan A B} {π₂ : Plan B A} (hm : Matched π₁ π₂)
  (h₁ : π₁.Good) (h₂ : π₂.Good)
include hm

lemma law_play₁ : law (play (π₁.program h₁) (π₂.program h₂)) = avg π₁.tail π₁.base := by
  funext a
  simp only [law, play_eq₁ hm h₁ h₂, Option.some_inj]
  exact μ_baseline h₁ a

lemma law_play₂ : law (play (π₂.program h₂) (π₁.program h₁)) = avg π₂.tail π₂.base := by
  funext a
  simp only [law, play_eq₂ hm h₁ h₂, Option.some_inj]
  exact μ_baseline h₂ a

omit hm in
lemma hasLaw_of_law {A : Type} [Fintype A] {f : Tape → Option A} {p : PMF A}
    (h : law f = vec p) : HasLaw f p := fun a ↦
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (p.apply_ne_top a)).mp (congrFun h a)

lemma halts_play₁ : Halts (play (π₁.program h₁) (π₂.program h₂)) :=
  Filter.Eventually.of_forall fun r ↦ by simp [play_eq₁ hm h₁ h₂]

lemma halts_play₂ : Halts (play (π₂.program h₂) (π₁.program h₁)) :=
  Filter.Eventually.of_forall fun r ↦ by simp [play_eq₂ hm h₁ h₂]

omit hm in
/-- The deviator's outcome against a plan, in reals: the punisher's output has a law. -/
lemma law_run_mem {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {π : Plan B A} (hπ : π.Good) (D : Deviation A B) (hD : Halts (D.run (π.program hπ))) :
    law (D.run (π.program hπ)) ∈ stdSimplex ℝ A ∧
      law ((π.program hπ).run (D.run (π.program hπ))) ∈ stdSimplex ℝ B := by
  have h0 : μ {x | D.run (π.program hπ) x = none} = 0 := by
    rw [Halts, ae_iff] at hD; simpa using hD
  refine ⟨law_mem (D.measurable _) h0, ?_⟩
  rw [law_run hπ (D.measurable _) h0]
  exact lawT_mem (measurableSet_pout hπ (D.measurable _))

/-- Two matched plans whose punishments meet Section 4's hypotheses form an equilibrium. -/
theorem equilibrium_of_plans (u : Fin 2 → A → B → ℝ) {v₁ v₂ γ₁ γ₂ : ℝ}
    (hv₁ : pay (u 0) (avg π₁.tail π₁.base) (avg π₂.tail π₂.base) = v₁)
    (hv₂ : pay (u 1) (avg π₁.tail π₁.base) (avg π₂.tail π₂.base) = v₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hpun₁ : ∀ t, ∀ e ∈ stdSimplex ℝ A,
      pay (fun a b ↦ u 0 a b - v₁) (cut π₂.otail π₂.obase t e)
        (cut π₂.tail π₂.base (t + 1) (π₂.pun t)) ≤ -γ₁ * π₂.otail t)
    (hpun₂ : ∀ t, ∀ e ∈ stdSimplex ℝ B,
      pay (fun b a ↦ u 1 a b - v₂) (cut π₁.otail π₁.obase t e)
        (cut π₁.tail π₁.base (t + 1) (π₁.pun t)) ≤ -γ₂ * π₁.otail t)
    (hN₁ : 2 * (∑ a, ∑ b, |u 0 a b - v₁|) ≤ π₂.N * γ₁)
    (hN₂ : 2 * (∑ b, ∑ a, |u 1 a b - v₂|) ≤ π₁.N * γ₂) :
    HaltsOutputIndependently (π₁.program h₁) (π₂.program h₂) ∧
      ProgramEquilibrium u (π₁.program h₁) (π₂.program h₂) := by
  refine ⟨⟨halts_play₁ hm h₁ h₂, halts_play₂ hm h₁ h₂, Plan.robust h₁, Plan.robust h₂⟩, ?_, ?_⟩
  · intro D hD _
    rw [programPayoff_eq, programPayoff_eq, law_play₁ hm h₁ h₂, law_play₂ hm h₁ h₂, hv₁]
    have hce : pay (fun a b ↦ u 0 a b - v₁) (avg π₂.otail π₂.obase) (avg π₂.tail π₂.base) = 0 := by
      rw [hm.base₂, hm.tail₂, pay_sub_const _ _ h₁.avg_mem h₂.avg_mem, hv₁, sub_self]
    have key := pay_le_zero h₂ (D.measurable _) _ hce hpun₁ hγ₁ hN₁ hD
    obtain ⟨hX, hY⟩ := law_run_mem h₂ D hD
    rw [pay_sub_const _ _ hX hY] at key
    linarith
  · intro D hD _
    rw [programPayoff_eq, programPayoff_eq, law_play₁ hm h₁ h₂, law_play₂ hm h₁ h₂,
      pay_flip (u 1) (avg π₁.tail _), hv₂]
    have hce : pay (fun b a ↦ u 1 a b - v₂) (avg π₁.otail π₁.obase) (avg π₁.tail π₁.base) = 0 := by
      rw [hm.base₁, hm.tail₁, pay_sub_const (fun b a ↦ u 1 a b) _ h₂.avg_mem h₁.avg_mem,
        pay_flip (u 1), hv₂, sub_self]
    have key := pay_le_zero h₁ (D.measurable _) _ hce hpun₂ hγ₂ hN₂ hD
    obtain ⟨hX, hY⟩ := law_run_mem h₁ D hD
    rw [pay_sub_const (fun b a ↦ u 1 a b) _ hX hY] at key
    linarith

end Plans

/-- Constant baselines: the hypotheses of `equilibrium_of_plans` in terms of mixtures. -/
lemma pay_cut_const (U : A → B → ℝ) {Λ Λ' : ℕ → ℝ} (h : Λ 0 = 1) (h' : Λ' 0 = 1) (c : A → ℝ)
    (e : B → ℝ) (t : ℕ) (d : A → ℝ) (b : B → ℝ) :
    pay U (cut Λ (fun _ ↦ c) t d) (cut Λ' (fun _ ↦ e) (t + 1) b) =
      pay U (mix (Λ t) c d) (mix (Λ' (t + 1)) e b) := by
  rw [cut_const h, cut_const h']

lemma le_ceil_mul {M γ : ℝ} (hγ : 0 < γ) : M ≤ (⌈M / γ⌉₊ : ℝ) * γ :=
  (div_le_iff₀ hγ).mp (Nat.le_ceil _)

/-- **Theorem**, in the measurable model: simulationist programs attain every strictly
individually rational profile that is strictly Pareto optimal in the limit. -/
theorem exists_equilibrium_measurable (u : Fin 2 → A → B → ℝ) (c : PMF A) (d : PMF B)
    (hir : StrictIR u c d) (hp : StrictParetoLimit u c d) :
    ∃ (P : Program A B) (Q : Program B A),
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium u P Q ∧
      HasLaw (play P Q) c ∧ HasLaw (play Q P) d := by
  have : Nonempty A := ⟨c.support_nonempty.some⟩
  have : Nonempty B := ⟨d.support_nonempty.some⟩
  obtain ⟨Λ₁, Λ₂, B₁, B₂, γ₁, γ₂, hγ₁, hγ₂, h10, h20, ha1, ha2, hp1, hp2, hl1, hl2, hB₁, hB₂,
    hpun₁, hpun₂, -⟩ := exists_tails_geom (normalized u c d hir hp)
  set v₁ := payoff (u 0) c d
  set v₂ := payoff (u 1) c d
  let π₁ : Plan A B := ⟨Λ₁, Λ₂, fun _ ↦ vec c, fun _ ↦ vec d, B₁,
    ⌈2 * (∑ b, ∑ a, |u 1 a b - v₂|) / γ₂⌉₊⟩
  let π₂ : Plan B A := ⟨Λ₂, Λ₁, fun _ ↦ vec d, fun _ ↦ vec c, B₂,
    ⌈2 * (∑ a, ∑ b, |u 0 a b - v₁|) / γ₁⌉₊⟩
  have hm : Matched π₁ π₂ := ⟨rfl, rfl, rfl, rfl⟩
  have h₁ : π₁.Good := ⟨⟨h10, ha1, hp1, hl1⟩, ⟨h20, ha2, hp2, hl2⟩,
    fun _ ↦ vec_mem c, fun _ ↦ vec_mem d, hB₁⟩
  have h₂ : π₂.Good := ⟨⟨h20, ha2, hp2, hl2⟩, ⟨h10, ha1, hp1, hl1⟩,
    fun _ ↦ vec_mem d, fun _ ↦ vec_mem c, hB₂⟩
  have e₁ : avg π₁.tail π₁.base = vec c := avg_const h10 ha1.antitone hl1 _
  have e₂ : avg π₂.tail π₂.base = vec d := avg_const h20 ha2.antitone hl2 _
  obtain ⟨hh, he⟩ := equilibrium_of_plans hm h₁ h₂ u (v₁ := v₁) (v₂ := v₂)
    (by rw [e₁, e₂]; exact (payoff_eq _ c d).symm)
    (by rw [e₁, e₂]; exact (payoff_eq _ c d).symm) hγ₁ hγ₂
    (fun t e h ↦ (pay_cut_const _ h10 h20 _ _ t e _).trans_le (hpun₁ t e h))
    (fun t e h ↦ (pay_cut_const _ h20 h10 _ _ t e _).trans_le (hpun₂ t e h))
    (le_ceil_mul hγ₁) (le_ceil_mul hγ₂)
  refine ⟨π₁.program h₁, π₂.program h₂, hh, he,
    hasLaw_of_law ((law_play₁ hm h₁ h₂).trans e₁), hasLaw_of_law ((law_play₂ hm h₁ h₂).trans e₂)⟩

end Simulationist
