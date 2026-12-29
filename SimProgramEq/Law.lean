module

public import SimProgramEq.Programs
public import SimProgramEq.Payoff

@[expose] public section

/-!
# The law of the punisher's output

Against a deviator `f`, the punisher's samples mismatch independently, with probability
`a s` at step `s`. The first mismatch is at step `t` with probability `firstAt N a t`, and the
punisher's output is the punishment for that step if its own time exceeds `t`, and its
baseline otherwise.
-/

open MeasureTheory Set SimProgramEq
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-- The law of the blocks. -/
abbrev ν : Measure (ℕ × ℕ → Tape) := Measure.infinitePi fun _ ↦ μ

/-- The law of the first three entries. -/
abbrev νh : Measure (Fin 3 → I) := Measure.infinitePi fun _ ↦ (volume : Measure I)

section Blocks

variable (M : ℕ → Tape → Prop) (N : ℕ)

/-- No mismatch among the samples at steps `< n`. -/
def survSet (n : ℕ) : Set (ℕ × ℕ → Tape) := {ω | ∀ s < n, ∀ k < N, ¬ M s (ω (s, k))}

/-- The first mismatch is at step `t`. -/
def firstSet (t : ℕ) : Set (ℕ × ℕ → Tape) := survSet M N t \ survSet M N (t + 1)

/-- The probability that one sample at step `s` mismatches. -/
def mprob (s : ℕ) : ℝ := (μ {z | M s z}).toReal

variable {M N} (hM : ∀ s, MeasurableSet {z | M s z})
include hM

lemma mprob_mem (s : ℕ) : 0 ≤ mprob M s ∧ mprob M s ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩

lemma survSet_eq_pi (n : ℕ) :
    survSet M N n = Set.pi ↑(Finset.range n ×ˢ Finset.range N) (fun p ↦ {z | ¬ M p.1 z}) := by
  ext ω
  simp only [survSet, mem_ofPred_eq, Set.mem_pi, Finset.coe_product, Finset.coe_range,
    Set.mem_prod, Set.mem_Iio, and_imp, Prod.forall]
  exact ⟨fun h s k hs hk ↦ h s hs k hk, fun h s hs k hk ↦ h s k hs hk⟩

lemma measurableSet_survSet (n : ℕ) : MeasurableSet (survSet M N n) := by
  rw [survSet_eq_pi hM]
  exact .pi (Finset.countable_toSet _) fun p _ ↦ (hM p.1).compl

lemma ν_survSet (n : ℕ) : ν (survSet M N n) = ENNReal.ofReal (surv N (mprob M) n) := by
  rw [survSet_eq_pi hM, Measure.infinitePi_pi _ (fun p _ ↦ (hM p.1).compl),
    Finset.prod_product]
  have h1 : ∀ s, μ {z | ¬ M s z} = ENNReal.ofReal (1 - mprob M s) := by
    intro s
    rw [show {z | ¬ M s z} = {z | M s z}ᶜ from rfl, measure_compl (hM s) (measure_ne_top _ _),
      measure_univ, mprob, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [h1, Finset.prod_const, Finset.card_range]
  rw [surv, ENNReal.ofReal_prod_of_nonneg fun s _ ↦ pow_nonneg (by linarith [(mprob_mem hM s).2]) N]
  exact Finset.prod_congr rfl fun s _ ↦
    (ENNReal.ofReal_pow (by linarith [(mprob_mem hM s).2]) N).symm

lemma survSet_succ_subset (n : ℕ) : survSet M N (n + 1) ⊆ survSet M N n :=
  fun _ h s hs ↦ h s (by omega)

lemma ν_firstSet (t : ℕ) : ν (firstSet M N t) = ENNReal.ofReal (firstAt N (mprob M) t) := by
  rw [firstSet, measure_sdiff (survSet_succ_subset hM t)
    (measurableSet_survSet hM _).nullMeasurableSet (measure_ne_top _ _), ν_survSet hM,
    ν_survSet hM, firstAt, ENNReal.ofReal_sub _ (surv_nonneg (mprob_mem hM) _)]

lemma measurableSet_firstSet (t : ℕ) : MeasurableSet (firstSet M N t) :=
  (measurableSet_survSet hM t).diff (measurableSet_survSet hM (t + 1))

omit hM in
lemma mem_firstSet {t : ℕ} {ω : ℕ × ℕ → Tape} :
    ω ∈ firstSet M N t ↔ (∃ k < N, M t (ω (t, k))) ∧ ∀ s < t, ∀ k < N, ¬ M s (ω (s, k)) := by
  simp only [firstSet, survSet, Set.mem_sdiff, mem_ofPred_eq, not_forall, not_not]
  constructor
  · rintro ⟨h, s, hs, k, hk, hm⟩
    have : s = t := by
      by_contra hne
      exact h s (by omega) k hk hm
    subst this
    exact ⟨⟨k, hk, hm⟩, h⟩
  · rintro ⟨⟨k, hk, hm⟩, h⟩
    exact ⟨h, t, by omega, k, hk, hm⟩

end Blocks

section Head

lemma νh_pair {i j : Fin 3} (hij : i ≠ j) {S S' : Set I} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') : νh {h | h i ∈ S ∧ h j ∈ S'} = volume S * volume S' := by
  have : {h : Fin 3 → I | h i ∈ S ∧ h j ∈ S'} =
      Set.pi ↑({i, j} : Finset (Fin 3)) (fun l ↦ if l = i then S else S') := by
    ext h
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, if_neg hij.symm,
      if_true]
  rw [this, Measure.infinitePi_pi]
  · rw [Finset.prod_pair hij, if_pos rfl, if_neg hij.symm]
  · intro l _
    split_ifs
    · exact hS
    · exact hS'

lemma volume_le_timeOf {Λ : ℕ → ℝ} (hΛ : Tail Λ) (t : ℕ) :
    volume {u : I | t ≤ timeOf Λ u} = ENNReal.ofReal (Λ t) := by
  rw [← μ_le_timeOf hΛ t]
  exact (μ_preimage_zero ((measurableSet_le measurable_const (measurable_timeOf hΛ)))).symm

lemma volume_timeOf_eq {Λ : ℕ → ℝ} (hΛ : Tail Λ) (t : ℕ) :
    volume {u : I | timeOf Λ u = t} = ENNReal.ofReal (Λ t - Λ (t + 1)) := by
  rw [← μ_timeOf_eq hΛ t]
  exact (μ_preimage_zero (measurableSet_timeOf_eq hΛ t)).symm

end Head

section Punisher

lemma summable_firstAt {N : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) :
    Summable (firstAt N a) :=
  summable_of_sum_range_le (c := 1) (firstAt_nonneg ha) fun n ↦ by
    rw [sum_firstAt]; linarith [surv_nonneg (N := N) ha n]

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (π : Plan B A) (f : Tape → Option A)

/-- One sample at step `s` on the block `z` mismatches. -/
def Mis (s : ℕ) (z : Tape) : Prop := f (condAt π.otail s z) ≠ some (samp (π.obase s) (z 1))

/-- Some sample at step `s` mismatches. -/
def mstep (r : Tape) (s : ℕ) : Prop := ∃ k < π.N, Mis π f s (block r (s, k))

/-- The punisher's output when every query is answered. -/
def pout (r : Tape) : B :=
  if h : ∃ t, t < π.time r ∧ mstep π f r t then samp (π.pun (Nat.find h)) (r 2)
  else samp (π.base (π.time r)) (r 1)

/-- The punisher's time exceeds `t` and its punishment for step `t` is `b`. -/
def Hp (t : ℕ) (b : B) : Set (Fin 3 → I) :=
  {h | h 0 ∈ {u | t + 1 ≤ timeOf π.tail u} ∧ h 2 ∈ {u | samp (π.pun t) u = b}}

/-- The punisher's time is `n` and its baseline action is `b`. -/
def Hn (n : ℕ) (b : B) : Set (Fin 3 → I) :=
  {h | h 0 ∈ {u | timeOf π.tail u = n} ∧ h 1 ∈ {u | samp (π.base n) u = b}}

/-- The punisher's time is at least `m` and its baseline action is `b`. -/
def Hb (m : ℕ) (b : B) : Set (Fin 3 → I) :=
  {h | m ≤ timeOf π.tail (h 0) ∧ samp (π.base (timeOf π.tail (h 0))) (h 1) = b}

/-- No mismatch before the punisher's time, and baseline action `b`. -/
def BaseSet (b : B) : Set Tape :=
  {r | (∀ s < π.time r, ¬ mstep π f r s) ∧ samp (π.base (π.time r)) (r 1) = b}

variable {π f} (hπ : π.Good)

lemma run_eq_pout (r : Tape) (hr : ∀ t k, f (π.query r t k) ≠ none) :
    (π.program hπ).run f r = some (pout π f r) := by
  set g : Tape → A := fun x ↦ (f x).getD (Classical.arbitrary A)
  have hg : ∀ x ∈ π.queries r, f x = some (g x) := by
    intro x hx
    obtain ⟨t, -, k, -, rfl⟩ := π.mem_queries hx
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hr t k)
    simp [g, ha]
  rw [Plan.program_run hπ, mapM_eq_some hg, Option.map_some]
  congr 1
  have hmis : ∀ t, (t < π.time r ∧ π.mism r ((π.queries r).map g) t) ↔
      (t < π.time r ∧ mstep π f r t) := by
    intro t
    refine and_congr_right fun ht ↦ ?_
    simp only [Plan.mism, mstep, Mis]
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    have hi : t * π.N + k < (π.queries r).length := by
      rw [Plan.length_queries]; nlinarith
    have hq := hg _ (List.getElem_mem hi)
    rw [Plan.getElem_queries π r hk (by rwa [Plan.length_queries] at hi)] at hq
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Plan.getElem_queries π r hk (by rwa [Plan.length_queries] at hi), Plan.expected, ← hq]
    rfl
  simp only [Plan.out, pout, hmis]

lemma pout_eq_iff (r : Tape) (b : B) :
    pout π f r = b ↔
      (∃ t, t < π.time r ∧ (mstep π f r t ∧ ∀ s < t, ¬ mstep π f r s) ∧
        samp (π.pun t) (r 2) = b) ∨
      ((∀ s < π.time r, ¬ mstep π f r s) ∧ samp (π.base (π.time r)) (r 1) = b) := by
  unfold pout
  split_ifs with h
  · constructor
    · intro ha
      exact .inl ⟨_, (Nat.find_spec h).1, ⟨(Nat.find_spec h).2,
        fun s hs hm ↦ Nat.find_min h hs ⟨hs.trans (Nat.find_spec h).1, hm⟩⟩, ha⟩
    · rintro (⟨t₀, ht₀, ⟨hm, hmin⟩, ha⟩ | ⟨hno, -⟩)
      · have : Nat.find h = t₀ := by
          rw [Nat.find_eq_iff]
          exact ⟨⟨ht₀, hm⟩, fun s hs ⟨_, hms⟩ ↦ hmin s hs hms⟩
        rw [this]; exact ha
      · exact absurd (Nat.find_spec h).2 (hno _ (Nat.find_spec h).1)
  · constructor
    · intro ha
      exact .inr ⟨fun s hs hm ↦ h ⟨s, hs, hm⟩, ha⟩
    · rintro (⟨t₀, ht₀, ⟨hm, -⟩, -⟩ | ⟨-, ha⟩)
      · exact absurd ⟨t₀, ht₀, hm⟩ h
      · exact ha

omit hπ in
lemma mem_firstSet_split {r : Tape} {t : ℕ} :
    (split r).2 ∈ firstSet (Mis π f) π.N t ↔ mstep π f r t ∧ ∀ s < t, ¬ mstep π f r s := by
  rw [mem_firstSet]
  simp only [mstep, not_exists, not_and]
  rfl

include hπ in
lemma measurableSet_Hn (n : ℕ) (b : B) : MeasurableSet (Hn π n b) :=
  ((measurableSet_timeOf_eq hπ.tail n).preimage
    (measurable_pi_apply _ : Measurable fun h : Fin 3 → I ↦ h 0)).inter
    ((measurableSet_samp_eq (hπ.base n) b).preimage
      (measurable_pi_apply _ : Measurable fun h : Fin 3 → I ↦ h 1))

omit hπ in
lemma Hb_eq (m : ℕ) (b : B) : Hb π m b = ⋃ n, Hn π (n + m) b := by
  ext h
  simp only [Hb, Hn, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨timeOf π.tail (h 0) - m, by omega, by rw [Nat.sub_add_cancel h1]; exact h2⟩
  · rintro ⟨n, h1, h2⟩
    rw [h1]
    exact ⟨by omega, h2⟩

include hπ in
lemma measurableSet_Hb (m : ℕ) (b : B) : MeasurableSet (Hb π m b) := by
  rw [Hb_eq]
  exact .iUnion fun n ↦ measurableSet_Hn hπ _ b

include hπ in
/-- The mass of the baseline action `b` at the times from `m` on. -/
lemma νh_Hb (m : ℕ) (b : B) : (νh (Hb π m b)).toReal = avg π.tail π.base b -
    ∑ k ∈ Finset.range m, (π.tail k - π.tail (k + 1)) * π.base k b := by
  have hs := hasSum_avg hπ.tail.anti.antitone (fun t ↦ (hπ.tail.pos t).le) hπ.base b
  have hδ : ∀ k, 0 ≤ π.tail k - π.tail (k + 1) :=
    fun k ↦ sub_nonneg.mpr (hπ.tail.anti (Nat.lt_succ_self k)).le
  have hdis : Pairwise (Function.onFun Disjoint fun n ↦ Hn π (n + m) b) := by
    intro n n' hne
    refine Set.disjoint_left.mpr fun h h1 h2 ↦ hne ?_
    have e1 : timeOf π.tail (h 0) = n + m := h1.1
    have e2 : timeOf π.tail (h 0) = n' + m := h2.1
    omega
  rw [Hb_eq, measure_iUnion hdis fun n ↦ measurableSet_Hn hπ _ b,
    ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, ← hs.tsum_eq,
    ← hs.summable.sum_add_tsum_nat_add m, add_sub_cancel_left]
  refine tsum_congr fun n ↦ ?_
  rw [Hn, νh_pair (by decide) (measurableSet_timeOf_eq hπ.tail _)
    (measurableSet_samp_eq (hπ.base _) b), volume_timeOf_eq hπ.tail, volume_samp (hπ.base _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hδ _), ENNReal.toReal_ofReal ((hπ.base _).1 b)]

omit hπ in
lemma baseline_eq (b : B) :
    {r : Tape | samp (π.base (π.time r)) (r 1) = b} = split ⁻¹' (Hb π 0 b ×ˢ univ) := by
  ext r
  simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, and_true, Hb, Nat.zero_le,
    true_and]
  rfl

include hπ in
lemma measurableSet_baseline (b : B) :
    MeasurableSet {r : Tape | samp (π.base (π.time r)) (r 1) = b} := by
  rw [baseline_eq]
  exact measurable_split ((measurableSet_Hb hπ 0 b).prod .univ)

include hπ in
/-- The baseline action has the average law. -/
lemma μ_baseline (b : B) :
    (μ {r : Tape | samp (π.base (π.time r)) (r 1) = b}).toReal = avg π.tail π.base b := by
  rw [baseline_eq, measurePreserving_split.measure_preimage
    ((measurableSet_Hb hπ 0 b).prod .univ).nullMeasurableSet, Measure.prod_prod, measure_univ,
    mul_one, νh_Hb hπ]
  simp

variable (hf : ∀ o, MeasurableSet {r | f r = o})
include hπ hf

lemma measurableSet_Mis (s : ℕ) : MeasurableSet {z | Mis π f s z} := by
  have : {z | Mis π f s z} = ⋃ a, ({z | f (condAt π.otail s z) = some a} ∩
      {z | samp (π.obase s) (z 1) = a})ᶜ ∩ {z | samp (π.obase s) (z 1) = a} := by
    ext z
    simp only [Mis, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, not_and]
    constructor
    · intro h; exact ⟨_, fun h' _ ↦ h h', rfl⟩
    · rintro ⟨a, h, rfl⟩ h'; exact h h' rfl
  rw [this]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.inter (MeasurableSet.compl ?_) ?_
  · exact ((hf _).preimage (measurable_condAt _ _)).inter
      ((measurableSet_samp_eq (hπ.obase s) a).preimage (measurable_pi_apply 1))
  · exact (measurableSet_samp_eq (hπ.obase s) a).preimage (measurable_pi_apply 1)

lemma measurable_mstep (s : ℕ) : Measurable fun r ↦ mstep π f r s :=
  Measurable.exists fun k ↦ Measurable.and measurable_const
    (measurableSet_setOfPred.mp ((measurableSet_Mis hπ hf s).preimage (measurable_block (s, k))))

lemma measurableSet_BaseSet (b : B) : MeasurableSet (BaseSet π f b) := by
  refine measurableSet_setOfPred.mpr (Measurable.and ?_ ?_)
  · refine Measurable.forall fun s ↦ Measurable.imp ?_ (measurable_mstep hπ hf s).not
    exact measurableSet_setOfPred.mp
      ((Plan.measurable_time hπ) (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | s < n}))
  · exact measurableSet_setOfPred.mp (measurableSet_baseline hπ b)

lemma measurableSet_Hp (t : ℕ) (b : B) : MeasurableSet (Hp π t b) :=
  ((measurableSet_le measurable_const (measurable_timeOf hπ.tail)).preimage
    (measurable_pi_apply _ : Measurable fun h : Fin 3 → I ↦ h 0)).inter
    ((measurableSet_samp_eq (hπ.pun t) b).preimage
      (measurable_pi_apply _ : Measurable fun h : Fin 3 → I ↦ h 2))

omit hf in
lemma νh_Hp (t : ℕ) (b : B) :
    νh (Hp π t b) = ENNReal.ofReal (π.tail (t + 1)) * ENNReal.ofReal (π.pun t b) := by
  rw [Hp, νh_pair (by decide) (measurableSet_le measurable_const (measurable_timeOf hπ.tail))
    (measurableSet_samp_eq (hπ.pun t) b), volume_le_timeOf hπ.tail, volume_samp (hπ.pun t)]

lemma μ_split_prod {H : Set (Fin 3 → I)} {E : Set (ℕ × ℕ → Tape)} (hH : MeasurableSet H)
    (hE : MeasurableSet E) : μ (split ⁻¹' (H ×ˢ E)) = νh H * ν E := by
  rw [measurePreserving_split.measure_preimage (hH.prod hE).nullMeasurableSet,
    Measure.prod_prod]

omit hπ hf in
lemma eq_of_mem_firstSet {M : ℕ → Tape → Prop} {N t t' : ℕ} {ω : ℕ × ℕ → Tape}
    (h : ω ∈ firstSet M N t) (h' : ω ∈ firstSet M N t') : t = t' := by
  rw [mem_firstSet] at h h'
  obtain ⟨⟨k, hk, hm⟩, h1⟩ := h
  obtain ⟨⟨k', hk', hm'⟩, h1'⟩ := h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h1' t hlt k hk hm
  · exact h1 t' hlt k' hk' hm'

omit hπ hf in
lemma disjoint_split_firstSet (H : ℕ → Set (Fin 3 → I)) :
    Pairwise (Function.onFun Disjoint fun t ↦
      split ⁻¹' (H t ×ˢ firstSet (Mis π f) π.N t)) := by
  intro t t' hne
  refine Set.disjoint_left.mpr fun r h h' ↦ hne ?_
  exact eq_of_mem_firstSet (M := Mis π f) (N := π.N) h.2 h'.2

omit hf in
lemma pout_set_eq (b : B) : {r | pout π f r = b} =
    (⋃ t, split ⁻¹' (Hp π t b ×ˢ firstSet (Mis π f) π.N t)) ∪ BaseSet π f b := by
  ext r
  simp only [mem_ofPred_eq, pout_eq_iff, mem_union, mem_iUnion, mem_preimage, mem_prod,
    mem_firstSet_split, BaseSet]
  constructor
  · rintro (⟨t, ht, hm, hb⟩ | h)
    · exact .inl ⟨t, ⟨Nat.lt_iff_add_one_le.mp ht, hb⟩, hm⟩
    · exact .inr h
  · rintro (⟨t, ⟨ht, hb⟩, hm⟩ | h)
    · exact .inl ⟨t, Nat.lt_iff_add_one_le.mpr ht, hm, hb⟩
    · exact .inr h

omit hf in
lemma base_set_eq (b : B) : {r : Tape | samp (π.base (π.time r)) (r 1) = b} =
    BaseSet π f b ∪ ⋃ t, split ⁻¹' (Hb π (t + 1) b ×ˢ firstSet (Mis π f) π.N t) := by
  ext r
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_preimage, mem_prod,
    mem_firstSet_split, BaseSet]
  constructor
  · intro hb
    by_cases h : ∃ t, t < π.time r ∧ mstep π f r t
    · refine .inr ⟨Nat.find h, ⟨Nat.lt_iff_add_one_le.mp (Nat.find_spec h).1, hb⟩,
        (Nat.find_spec h).2, fun s hs hm ↦ Nat.find_min h hs ⟨hs.trans (Nat.find_spec h).1, hm⟩⟩
    · exact .inl ⟨fun s hs hm ↦ h ⟨s, hs, hm⟩, hb⟩
  · rintro (⟨-, hb⟩ | ⟨t, ⟨-, hb⟩, -⟩)
    · exact hb
    · exact hb

omit hπ hf in
lemma disjoint_BaseSet (b : B) (t : ℕ) (H : Set (Fin 3 → I))
    (hH : ∀ h ∈ H, t + 1 ≤ timeOf π.tail (h 0)) :
    Disjoint (BaseSet π f b) (split ⁻¹' (H ×ˢ firstSet (Mis π f) π.N t)) := by
  refine Set.disjoint_left.mpr fun r hr hr' ↦ ?_
  obtain ⟨h1, h2⟩ := hr'
  rw [mem_firstSet_split] at h2
  exact hr.1 t (Nat.lt_iff_add_one_le.mpr (hH _ h1)) h2.1

/-- The two identities behind the law of the punisher's output. -/
lemma μ_pout (b : B) : μ {r | pout π f r = b} =
    (∑' t, νh (Hp π t b) * ν (firstSet (Mis π f) π.N t)) + μ (BaseSet π f b) := by
  have hM := measurableSet_Mis hπ hf
  rw [pout_set_eq hπ, measure_union _ (measurableSet_BaseSet hπ hf b),
    measure_iUnion (disjoint_split_firstSet _) fun t ↦
      measurable_split ((measurableSet_Hp hπ hf t b).prod (measurableSet_firstSet hM t))]
  · simp only [μ_split_prod hπ hf (measurableSet_Hp hπ hf _ b) (measurableSet_firstSet hM _)]
  · rw [Set.disjoint_iUnion_left]
    exact fun t ↦ (disjoint_BaseSet b t (Hp π t b) fun h hh ↦ hh.1).symm

lemma μ_base (b : B) : μ {r : Tape | samp (π.base (π.time r)) (r 1) = b} =
    μ (BaseSet π f b) + ∑' t, νh (Hb π (t + 1) b) * ν (firstSet (Mis π f) π.N t) := by
  have hM := measurableSet_Mis hπ hf
  rw [base_set_eq hπ, measure_union _
    (MeasurableSet.iUnion fun t ↦
      measurable_split ((measurableSet_Hb hπ (t + 1) b).prod (measurableSet_firstSet hM t))),
    measure_iUnion (disjoint_split_firstSet _) fun t ↦
      measurable_split ((measurableSet_Hb hπ (t + 1) b).prod (measurableSet_firstSet hM t))]
  · simp only [μ_split_prod hπ hf (measurableSet_Hb hπ _ b) (measurableSet_firstSet hM _)]
  · rw [Set.disjoint_iUnion_right]
    exact fun t ↦ disjoint_BaseSet b t (Hb π (t + 1) b) fun h hh ↦ hh.1

lemma toReal_term (t : ℕ) (H : Set (Fin 3 → I)) :
    (νh H * ν (firstSet (Mis π f) π.N t)).toReal =
      firstAt π.N (mprob (Mis π f)) t * (νh H).toReal := by
  rw [ν_firstSet (measurableSet_Mis hπ hf), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (firstAt_nonneg (mprob_mem (measurableSet_Mis hπ hf)) t), mul_comm]

/-- The law of the punisher's output, in real numbers. After a first mismatch at `t` the total
law keeps the baseline up to step `t` and gives the remaining mass to the punishment. -/
lemma toReal_μ_pout (b : B) : (μ {r | pout π f r = b}).toReal =
    ∑' t, firstAt π.N (mprob (Mis π f)) t * cut π.tail π.base (t + 1) (π.pun t) b +
      (1 - ∑' t, firstAt π.N (mprob (Mis π f)) t) * avg π.tail π.base b := by
  have e1 := μ_pout hπ hf b
  have e2 := μ_base hπ hf b
  set F := firstAt π.N (mprob (Mis π f))
  have hF : Summable F := summable_firstAt (mprob_mem (measurableSet_Mis hπ hf))
  set Sp := ∑' t, νh (Hp π t b) * ν (firstSet (Mis π f) π.N t)
  set Sb := ∑' t, νh (Hb π (t + 1) b) * ν (firstSet (Mis π f) π.N t)
  set Bs := μ (BaseSet π f b)
  have hSp : Sp ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ {r | pout π f r = b})
    (e1 ▸ le_self_add)
  have hBs : Bs ≠ ⊤ := measure_ne_top _ _
  have hSb : Sb ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ _) (e2 ▸ le_add_self)
  have r1 : (μ {r | pout π f r = b}).toReal = Sp.toReal + Bs.toReal := by
    rw [e1, ENNReal.toReal_add hSp hBs]
  have r2 : avg π.tail π.base b = Bs.toReal + Sb.toReal := by
    rw [← μ_baseline hπ b, e2, ENNReal.toReal_add hBs hSb]
  have r3 : HasSum (fun t ↦ F t * (π.tail (t + 1) * π.pun t b)) Sp.toReal := by
    convert ENNReal.hasSum_toReal hSp using 2 with t
    · rw [toReal_term hπ hf t, νh_Hp hπ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hπ.tail.pos _).le, ENNReal.toReal_ofReal ((hπ.pun t).1 b)]
    · exact ENNReal.tsum_toReal_eq fun _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have r4 : HasSum (fun t ↦ F t * (avg π.tail π.base b -
      ∑ k ∈ Finset.range (t + 1), (π.tail k - π.tail (k + 1)) * π.base k b)) Sb.toReal := by
    convert ENNReal.hasSum_toReal hSb using 2 with t
    · rw [toReal_term hπ hf t, νh_Hb hπ]
    · exact ENNReal.tsum_toReal_eq fun _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have r5 := ((r3.sub r4).add (hF.hasSum.mul_right (avg π.tail π.base b))).tsum_eq
  have r6 : ∑' t, F t * cut π.tail π.base (t + 1) (π.pun t) b =
      Sp.toReal - Sb.toReal + (∑' t, F t) * avg π.tail π.base b := by
    rw [← r5]
    exact tsum_congr fun t ↦ by simp only [cut]; ring
  rw [r1, r6]
  linarith

omit hf in
lemma ae_query (h0 : μ {x | f x = none} = 0) (hE : MeasurableSet {x | f x = none}) :
    ∀ᵐ r ∂μ, ∀ t k, f (π.query r t k) ≠ none := by
  have hq : ∀ t k, ∀ᵐ r ∂μ, f (π.query r t k) ≠ none := by
    intro t k
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have hpre : {r | f (π.query r t k) = none} =
        (fun r ↦ block r (t, k)) ⁻¹' (condAt π.otail t ⁻¹' {x | f x = none}) := rfl
    rw [hpre, (measurePreserving_block (t, k)).measure_preimage
      ((measurable_condAt _ _) hE).nullMeasurableSet]
    exact condAt_null hπ.otail t hE h0
  rw [ae_all_iff]; intro t; rw [ae_all_iff]; exact hq t

end Punisher

section Laws

variable {A : Type} [Fintype A]

/-- The law of a run, as a vector. -/
def law (φ : Tape → Option A) (a : A) : ℝ := (μ {r | φ r = some a}).toReal

/-- The law of a total function of the tape, as a vector. -/
def lawT (ψ : Tape → A) (a : A) : ℝ := (μ {r | ψ r = a}).toReal

lemma law_mem {φ : Tape → Option A} (hφ : ∀ o, MeasurableSet {r | φ r = o})
    (h0 : μ {r | φ r = none} = 0) : law φ ∈ stdSimplex ℝ A := by
  refine ⟨fun a ↦ ENNReal.toReal_nonneg, ?_⟩
  simp only [law]
  rw [← ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _]
  have hU : (⋃ a ∈ (Finset.univ : Finset A), {r | φ r = some a}) = {r | φ r = none}ᶜ := by
    ext r
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro ⟨a, ha⟩; rw [ha]; simp
    · intro h; obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h; exact ⟨a, ha⟩
  rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr
    fun r (h : φ r = some a) (h' : φ r = some b) ↦ hab (Option.some_injective _
      (h.symm.trans h'))) (fun a _ ↦ hφ _), hU,
    measure_compl (hφ none) (measure_ne_top _ _), h0, measure_univ]
  simp

lemma law_hasSum {Λ : ℕ → ℝ} (hΛ : Tail Λ) {φ : Tape → Option A}
    (hφ : ∀ o, MeasurableSet {r | φ r = o}) (a : A) :
    HasSum (fun t ↦ (Λ t - Λ (t + 1)) * law (fun z ↦ φ (condAt Λ t z)) a) (law φ a) := by
  set E := {r | φ r = some a}
  have hT : ∀ t, MeasurableSet {r : Tape | timeOf Λ (r 0) = t} :=
    measurableSet_timeOf_eq' hΛ
  have hE : MeasurableSet E := hφ _
  have hsplit : μ E = ∑' t, μ (E ∩ {r | timeOf Λ (r 0) = t}) := by
    rw [← measure_iUnion (fun t t' h ↦ Set.disjoint_left.mpr
      fun r (h1 : r ∈ E ∩ {r | timeOf Λ (r 0) = t}) (h2 : r ∈ E ∩ {r | timeOf Λ (r 0) = t'}) ↦
        h (h1.2.symm.trans h2.2)) fun t ↦ hE.inter (hT t)]
    congr 1
    ext r; simp [E]
  have hterm : ∀ t, μ (E ∩ {r | timeOf Λ (r 0) = t}) =
      ENNReal.ofReal (Λ t - Λ (t + 1)) * μ (condAt Λ t ⁻¹' E) := by
    intro t
    have hδ : ENNReal.ofReal (Λ t - Λ (t + 1)) ≠ 0 := by
      simpa using hΛ.anti (Nat.lt_succ_self t)
    rw [condAt_apply hΛ t hE, ← mul_assoc, ENNReal.mul_inv_cancel hδ ENNReal.ofReal_ne_top,
      one_mul]
  have hfin : ∑' t, μ (E ∩ {r | timeOf Λ (r 0) = t}) ≠ ⊤ := hsplit ▸ measure_ne_top _ _
  have hs := (ENNReal.summable_toReal hfin).hasSum
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, ← hsplit] at hs
  rw [show law φ a = (μ E).toReal from rfl]
  convert hs using 2 with t
  rw [hterm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hΛ.anti (Nat.lt_succ_self t)])]
  rfl

/-- Two runs that mostly agree have nearly the same expected payoffs. -/
lemma pay_sub_le {B : Type} [Fintype B] (U : A → B → ℝ) {φ : Tape → Option A} {ψ : Tape → A}
    (hφ : ∀ o, MeasurableSet {r | φ r = o}) (hψ : ∀ a, MeasurableSet {r | ψ r = a})
    {y : B → ℝ} (hy : y ∈ stdSimplex ℝ B) :
    pay U (law φ) y - pay U (lawT ψ) y ≤
      2 * (∑ a, ∑ b, |U a b|) * (μ {r | φ r ≠ some (ψ r)}).toReal := by
  set D := {r | φ r ≠ some (ψ r)}
  set q : A → ℝ := fun a ↦ (μ ({r | φ r = some a} ∩ {r | ψ r = a}ᶜ)).toReal
  set q' : A → ℝ := fun a ↦ (μ ({r | ψ r = a} ∩ {r | φ r = some a}ᶜ)).toReal
  have hsplit : ∀ a, law φ a - lawT ψ a = q a - q' a := by
    intro a
    have h1 : μ {r | φ r = some a} = μ ({r | φ r = some a} ∩ {r | ψ r = a}) +
        μ ({r | φ r = some a} ∩ {r | ψ r = a}ᶜ) := (measure_inter_add_diff _ (hψ a)).symm
    have h2 : μ {r | ψ r = a} = μ ({r | ψ r = a} ∩ {r | φ r = some a}) +
        μ ({r | ψ r = a} ∩ {r | φ r = some a}ᶜ) := (measure_inter_add_diff _ (hφ _)).symm
    simp only [law, lawT, q, q']
    rw [h1, h2, Set.inter_comm {r | ψ r = a}, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hsum : ∀ (S : A → Set Tape), (∀ a, MeasurableSet (S a)) → (∀ a, S a ⊆ D) →
      Pairwise (Function.onFun Disjoint S) → ∑ a, (μ (S a)).toReal ≤ (μ D).toReal := by
    intro S hS hSD hdis
    rw [← ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _,
      ← measure_biUnion_finset (fun a _ b _ hab ↦ hdis hab) fun a _ ↦ hS a]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (iUnion₂_subset fun a _ ↦ hSD a))
  have hq : ∑ a, q a ≤ (μ D).toReal := hsum _ (fun a ↦ (hφ _).inter (hψ a).compl)
    (fun a r hr h ↦ hr.2 (Option.some_injective _ (h.symm.trans hr.1)))
    (fun a b hab ↦ Set.disjoint_left.mpr fun r h h' ↦ hab (Option.some_injective _
      (h.1.symm.trans h'.1)))
  have hq' : ∑ a, q' a ≤ (μ D).toReal := hsum _ (fun a ↦ (hψ a).inter (hφ _).compl)
    (fun a r hr h ↦ hr.2 (show φ r = some a by rw [h, (hr.1 : ψ r = a)]))
    (fun a b hab ↦ Set.disjoint_left.mpr fun r h h' ↦ hab (h.1.symm.trans h'.1))
  set M := ∑ a, ∑ b, |U a b|
  have hW : ∀ a, |∑ b, y b * U a b| ≤ M := by
    intro a
    calc |∑ b, y b * U a b| ≤ ∑ b, |y b * U a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, |U a b| := Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_of_nonneg (hy.1 b)]
          refine mul_le_of_le_one_left (abs_nonneg _) ?_
          rw [← hy.2]
          exact Finset.single_le_sum (fun i _ ↦ hy.1 i) (Finset.mem_univ b)
      _ ≤ M := Finset.single_le_sum (f := fun a ↦ ∑ b, |U a b|)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ a)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
  rw [pay_eq_sum_left, pay_eq_sum_left, ← Finset.sum_sub_distrib]
  calc ∑ a, (law φ a * ∑ b, y b * U a b - lawT ψ a * ∑ b, y b * U a b)
      = ∑ a, (q a - q' a) * ∑ b, y b * U a b :=
        Finset.sum_congr rfl fun a _ ↦ by rw [← sub_mul, hsplit]
    _ ≤ ∑ a, (q a + q' a) * M := Finset.sum_le_sum fun a _ ↦ by
        have hqa : 0 ≤ q a := ENNReal.toReal_nonneg
        have hqa' : 0 ≤ q' a := ENNReal.toReal_nonneg
        calc (q a - q' a) * ∑ b, y b * U a b ≤ |q a - q' a| * |∑ b, y b * U a b| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ (q a + q' a) * M := mul_le_mul (by rw [abs_le]; constructor <;> linarith)
              (hW a) (abs_nonneg _) (by linarith)
    _ = (∑ a, q a + ∑ a, q' a) * M := by rw [← Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ 2 * M * (μ D).toReal := by nlinarith

end Laws

end Simulationist
