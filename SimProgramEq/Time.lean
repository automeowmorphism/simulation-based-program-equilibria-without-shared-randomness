module

public import SimProgramEq.Cond

@[expose] public section

/-!
# A random time read from the first entry of a tape

For a strictly decreasing tail `Λ` from `1` to `0`, the time `timeOf Λ u` of a uniform `u` is
at least `t` with probability `Λ t`.
-/

open MeasureTheory Set Filter
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

/-- A tail of a distribution on `ℕ` with full support. -/
structure Tail (Λ : ℕ → ℝ) : Prop where
  zero : Λ 0 = 1
  anti : StrictAnti Λ
  pos : ∀ t, 0 < Λ t
  lim : Tendsto Λ atTop (nhds 0)

/-- The first `s` with `Λ (s + 1) ≤ u`, and `0` at `u = 0`. -/
def timeOf (Λ : ℕ → ℝ) (u : I) : ℕ :=
  if h : ∃ s, Λ (s + 1) ≤ u then Nat.find h else 0

variable {Λ : ℕ → ℝ}

lemma Tail.le_one (hΛ : Tail Λ) (t : ℕ) : Λ t ≤ 1 :=
  hΛ.zero ▸ hΛ.anti.antitone (Nat.zero_le t)

lemma le_timeOf_iff (hΛ : Tail Λ) {t : ℕ} (ht : t ≠ 0) (u : I) :
    t ≤ timeOf Λ u ↔ 0 < (u : ℝ) ∧ (u : ℝ) < Λ t := by
  rcases (u.2.1 : (0 : ℝ) ≤ u).lt_or_eq with hu | hu
  · have hex : ∃ s, Λ (s + 1) ≤ u := by
      obtain ⟨s, hs⟩ := (hΛ.lim.eventually (gt_mem_nhds hu)).exists_forall_of_atTop
      exact ⟨s, (hs (s + 1) (Nat.le_succ s)).le⟩
    rw [timeOf, dite_eq_left hex, Nat.le_find_iff]
    constructor
    · intro h
      refine ⟨hu, ?_⟩
      have := h (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at this
      exact not_le.mp this
    · rintro ⟨-, h⟩ s hs
      exact not_le.mpr (h.trans_le (hΛ.anti.antitone (by omega)))
  · have hex : ¬ ∃ s, Λ (s + 1) ≤ u := by
      rintro ⟨s, hs⟩
      rw [← hu] at hs
      exact (hΛ.pos _).not_ge hs
    rw [timeOf, dite_eq_right hex, ← hu]
    simp only [lt_self_iff_false, false_and, iff_false, not_le]
    omega

lemma timeOf_eq_of_mem (hΛ : Tail Λ) {t : ℕ} {u : I} (h1 : Λ (t + 1) ≤ u) (h2 : (u : ℝ) < Λ t) :
    timeOf Λ u = t := by
  have hu : 0 < (u : ℝ) := (hΛ.pos _).trans_le h1
  have hnot : ¬ t + 1 ≤ timeOf Λ u := by
    rw [le_timeOf_iff hΛ (by omega)]
    exact fun h ↦ h1.not_gt h.2
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · omega
  · have : t ≤ timeOf Λ u := (le_timeOf_iff hΛ ht.ne' u).mpr ⟨hu, h2⟩
    omega

lemma mem_of_timeOf_eq (hΛ : Tail Λ) {t : ℕ} {u : I} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1)
    (h : timeOf Λ u = t) : Λ (t + 1) ≤ u ∧ (u : ℝ) < Λ t := by
  have h1 : ¬ t + 1 ≤ timeOf Λ u := by omega
  rw [le_timeOf_iff hΛ (by omega)] at h1
  refine ⟨not_lt.mp fun h' ↦ h1 ⟨hu0, h'⟩, ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hΛ.zero]; exact hu1
  · exact ((le_timeOf_iff hΛ ht.ne' u).mp h.ge).2

lemma timeOf_affine (hΛ : Tail Λ) (t : ℕ) (z : I) :
    timeOf Λ (affine (Λ (t + 1)) (Λ t) z) = t := by
  obtain ⟨h1, h2⟩ := affine_mem (hΛ.pos _).le (hΛ.anti (Nat.lt_succ_self t)) (hΛ.le_one t) z
  exact timeOf_eq_of_mem hΛ h1 h2

lemma measurableSet_timeOf_eq (hΛ : Tail Λ) (t : ℕ) : MeasurableSet {u : I | timeOf Λ u = t} := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : {u : I | timeOf Λ u = 0} = {u : I | ¬ (0 < (u : ℝ) ∧ (u : ℝ) < Λ 1)} := by
      ext u
      simp only [mem_ofPred_eq, ← le_timeOf_iff hΛ one_ne_zero u]
      omega
    rw [this]
    exact ((measurableSet_lt measurable_const measurable_subtypeVal).inter
      (measurableSet_lt measurable_subtypeVal measurable_const)).compl
  · have : {u : I | timeOf Λ u = t} =
        {u : I | 0 < (u : ℝ) ∧ (u : ℝ) < Λ t} \ {u : I | 0 < (u : ℝ) ∧ (u : ℝ) < Λ (t + 1)} := by
      ext u
      simp only [mem_ofPred_eq, Set.mem_sdiff, ← le_timeOf_iff hΛ ht.ne' u,
        ← le_timeOf_iff hΛ (Nat.succ_ne_zero t) u]
      omega
    rw [this]
    exact ((measurableSet_lt measurable_const measurable_subtypeVal).inter
      (measurableSet_lt measurable_subtypeVal measurable_const)).diff
      ((measurableSet_lt measurable_const measurable_subtypeVal).inter
      (measurableSet_lt measurable_subtypeVal measurable_const))

lemma measurable_timeOf (hΛ : Tail Λ) : Measurable (timeOf Λ) :=
  measurable_to_countable' fun t ↦ measurableSet_timeOf_eq hΛ t

lemma μ_preimage_zero {S : Set I} (hS : MeasurableSet S) : μ {r | r 0 ∈ S} = volume S :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure I)) 0).measure_preimage
    hS.nullMeasurableSet

/-- Almost every tape has its first entry strictly inside the unit interval. -/
lemma ae_head_mem : ∀ᵐ r ∂μ, 0 < (r 0 : ℝ) ∧ (r 0 : ℝ) < 1 := by
  have h0 : volume {u : I | (u : ℝ) ≤ 0 ∨ 1 ≤ (u : ℝ)} = 0 := by
    have : {u : I | (u : ℝ) ≤ 0 ∨ 1 ≤ (u : ℝ)} = Icc 0 0 ∪ Icc 1 1 := by
      ext u
      simp only [mem_ofPred_eq, mem_union, mem_Icc, ← Subtype.coe_le_coe]
      have h0u : (0 : ℝ) ≤ u := u.2.1
      have h1u : (u : ℝ) ≤ 1 := u.2.2
      constructor
      · rintro (h | h)
        · left; exact ⟨h0u, h⟩
        · right; exact ⟨h, h1u⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · left; exact h
        · right; exact h
    rw [this]
    refine measure_union_null ?_ ?_ <;> simp
  have hmeas : MeasurableSet {u : I | (u : ℝ) ≤ 0 ∨ 1 ≤ (u : ℝ)} :=
    (measurableSet_le measurable_subtypeVal measurable_const).union
      (measurableSet_le measurable_const measurable_subtypeVal)
  have : μ {r | r 0 ∈ {u : I | (u : ℝ) ≤ 0 ∨ 1 ≤ (u : ℝ)}} = 0 := by
    rw [μ_preimage_zero hmeas, h0]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with r hr
  simp only [not_or, not_le] at hr
  exact hr

lemma timeOf_ae_eq (hΛ : Tail Λ) (t : ℕ) :
    {r : Tape | timeOf Λ (r 0) = t} =ᵐ[μ]
      {r : Tape | Λ (t + 1) ≤ (r 0 : ℝ) ∧ (r 0 : ℝ) < Λ t} := by
  filter_upwards [ae_head_mem] with r hr
  constructor
  · exact mem_of_timeOf_eq hΛ hr.1 hr.2
  · rintro ⟨h1, h2⟩
    exact timeOf_eq_of_mem hΛ h1 h2

lemma μ_le_timeOf (hΛ : Tail Λ) (t : ℕ) :
    μ {r | t ≤ timeOf Λ (r 0)} = ENNReal.ofReal (Λ t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [hΛ.zero]
  have hset : {r : Tape | t ≤ timeOf Λ (r 0)} =
      {r | r 0 ∈ Ioo (0 : I) ⟨Λ t, (hΛ.pos t).le, hΛ.le_one t⟩} := by
    ext r
    simp only [mem_ofPred_eq, le_timeOf_iff hΛ ht.ne', mem_Ioo, ← Subtype.coe_lt_coe]
    rfl
  rw [hset, μ_preimage_zero measurableSet_Ioo, unitInterval.volume_Ioo]
  simp

lemma measurableSet_timeOf_eq' (hΛ : Tail Λ) (t : ℕ) :
    MeasurableSet {r : Tape | timeOf Λ (r 0) = t} :=
  (measurableSet_timeOf_eq hΛ t).preimage (measurable_pi_apply 0)

lemma μ_timeOf_eq (hΛ : Tail Λ) (t : ℕ) :
    μ {r | timeOf Λ (r 0) = t} = ENNReal.ofReal (Λ t - Λ (t + 1)) := by
  have hsub : {r : Tape | t + 1 ≤ timeOf Λ (r 0)} ⊆ {r | t ≤ timeOf Λ (r 0)} :=
    fun r hr ↦ le_trans (Nat.le_succ t) hr
  have heq : {r : Tape | timeOf Λ (r 0) = t} =
      {r | t ≤ timeOf Λ (r 0)} \ {r | t + 1 ≤ timeOf Λ (r 0)} := by
    ext r; simp only [mem_ofPred_eq, Set.mem_sdiff]; omega
  have hm : MeasurableSet {r : Tape | t + 1 ≤ timeOf Λ (r 0)} :=
    (measurableSet_le measurable_const
      ((measurable_timeOf hΛ).comp (measurable_pi_apply 0)))
  rw [heq, measure_sdiff hsub hm.nullMeasurableSet (measure_ne_top _ _), μ_le_timeOf hΛ,
    μ_le_timeOf hΛ, ← ENNReal.ofReal_sub _ (hΛ.pos _).le]

/-- A tape conditioned on the time `t`. -/
def condAt (Λ : ℕ → ℝ) (t : ℕ) : Tape → Tape := cond (Λ (t + 1)) (Λ t)

lemma timeOf_condAt (hΛ : Tail Λ) (t : ℕ) (r : Tape) : timeOf Λ (condAt Λ t r 0) = t := by
  rw [condAt, cond_zero]; exact timeOf_affine hΛ t (r 0)

lemma measurable_condAt (Λ : ℕ → ℝ) (t : ℕ) : Measurable (condAt Λ t) := measurable_cond _ _

/-- The law of a tape conditioned on the time `t`. -/
lemma condAt_apply (hΛ : Tail Λ) (t : ℕ) {E : Set Tape} (hE : MeasurableSet E) :
    μ (condAt Λ t ⁻¹' E) =
      (ENNReal.ofReal (Λ t - Λ (t + 1)))⁻¹ * μ (E ∩ {r | timeOf Λ (r 0) = t}) := by
  rw [condAt, cond_apply (hΛ.pos _).le (hΛ.anti (Nat.lt_succ_self t)) (hΛ.le_one t) hE]
  congr 1
  refine measure_congr ?_
  filter_upwards [timeOf_ae_eq hΛ t] with r hr
  simp only [Set.mem_inter_iff]
  exact and_congr_right fun _ ↦ hr.symm

lemma condAt_null (hΛ : Tail Λ) (t : ℕ) {E : Set Tape} (hE : MeasurableSet E) (h0 : μ E = 0) :
    μ (condAt Λ t ⁻¹' E) = 0 := by
  rw [condAt_apply hΛ t hE, measure_mono_null Set.inter_subset_left h0, mul_zero]

end Simulationist
