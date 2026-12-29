module

public import SimProgramEq.Law

@[expose] public section

/-!
# Random cells with weights that may be zero

The first entry of a tape selects the cell `n` with probability `w n`. Conditioning on a cell is
possible when its weight is positive.
-/

open MeasureTheory Set Filter
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

/-- The weights of countably many cells. -/
structure Weights (w : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ w n
  total : HasSum w 1

/-- The weight of the cells from `n` on. -/
def above (w : ℕ → ℝ) (n : ℕ) : ℝ := 1 - ∑ k ∈ Finset.range n, w k

/-- The cell that contains `u`. Cell `n` is `[above w (n + 1), above w n)`. -/
def cell (w : ℕ → ℝ) (u : I) : ℕ := timeOf (above w) u

variable {w : ℕ → ℝ} (hw : Weights w)

lemma above_sub (w : ℕ → ℝ) (n : ℕ) : above w n - above w (n + 1) = w n := by
  rw [above, above, Finset.sum_range_succ]; ring

include hw

lemma above_nonneg (n : ℕ) : 0 ≤ above w n :=
  sub_nonneg.mpr (sum_le_hasSum _ (fun k _ ↦ hw.nonneg k) hw.total)

lemma above_le_one (n : ℕ) : above w n ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun k _ ↦ hw.nonneg k)

lemma above_anti : Antitone (above w) :=
  antitone_nat_of_succ_le fun n ↦ by linarith [above_sub w n, hw.nonneg n]

lemma above_lim : Tendsto (above w) atTop (nhds 0) := by
  have h := hw.total.tendsto_sum_nat.const_sub 1
  rwa [sub_self] at h

lemma cell_eq_of_mem {n : ℕ} {u : I} (h1 : above w (n + 1) ≤ u) (h2 : (u : ℝ) < above w n) :
    cell w u = n := by
  have hex : ∃ s, above w (s + 1) ≤ u := ⟨n, h1⟩
  rw [cell, timeOf, dite_eq_left hex, Nat.find_eq_iff]
  exact ⟨h1, fun s hs ↦ not_le.mpr (h2.trans_le (above_anti hw (by omega)))⟩

lemma mem_of_cell_eq {n : ℕ} {u : I} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1)
    (h : cell w u = n) : above w (n + 1) ≤ u ∧ (u : ℝ) < above w n := by
  have hex : ∃ s, above w (s + 1) ≤ u := by
    obtain ⟨s, hs⟩ := ((above_lim hw).eventually (gt_mem_nhds hu0)).exists_forall_of_atTop
    exact ⟨s, (hs (s + 1) (Nat.le_succ s)).le⟩
  rw [cell, timeOf, dite_eq_left hex, Nat.find_eq_iff] at h
  refine ⟨h.1, ?_⟩
  rcases n with _ | n
  · simpa [above] using hu1
  · exact not_le.mp (h.2 n (Nat.lt_succ_self n))

omit hw in
lemma measurable_cell (w : ℕ → ℝ) : Measurable (cell w) := by
  have hm : ∀ s, Measurable fun u : I ↦ above w (s + 1) ≤ u := fun s ↦
    measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_subtypeVal)
  refine measurable_to_countable' fun n ↦ ?_
  have : cell w ⁻¹' {n} = {u : I | (above w (n + 1) ≤ u ∧ ∀ s < n, ¬ above w (s + 1) ≤ u) ∨
      ((¬ ∃ s, above w (s + 1) ≤ u) ∧ 0 = n)} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, cell, timeOf]
    by_cases hex : ∃ s, above w (s + 1) ≤ u
    · rw [dite_eq_left hex, Nat.find_eq_iff]
      simp only [hex, not_true, false_and, or_false]
    · rw [dite_eq_right hex]
      simp only [hex, not_false_eq_true, true_and]
      exact ⟨.inr, fun h ↦ h.resolve_left fun h' ↦ hex ⟨n, h'.1⟩⟩
  rw [this]
  exact measurableSet_setOfPred.mpr (((hm n).and (.forall fun s ↦
    .imp measurable_const (hm s).not)).or ((Measurable.exists hm).not.and measurable_const))

omit hw in
lemma measurableSet_cell (w : ℕ → ℝ) (S : Set ℕ) : MeasurableSet {u : I | cell w u ∈ S} :=
  measurable_cell w MeasurableSet.of_discrete

lemma cell_ae_eq (n : ℕ) : {r : Tape | cell w (r 0) = n} =ᵐ[μ]
    {r : Tape | above w (n + 1) ≤ (r 0 : ℝ) ∧ (r 0 : ℝ) < above w n} := by
  filter_upwards [ae_head_mem] with r hr
  exact ⟨mem_of_cell_eq hw hr.1 hr.2, fun h ↦ cell_eq_of_mem hw h.1 h.2⟩

lemma μ_cell (n : ℕ) : μ {r : Tape | cell w (r 0) = n} = ENNReal.ofReal (w n) := by
  rw [measure_congr (cell_ae_eq hw n)]
  have : {r : Tape | above w (n + 1) ≤ (r 0 : ℝ) ∧ (r 0 : ℝ) < above w n} =
      {r | r 0 ∈ Ico (⟨above w (n + 1), above_nonneg hw _, above_le_one hw _⟩ : I)
        ⟨above w n, above_nonneg hw _, above_le_one hw _⟩} := by
    ext r
    simp only [mem_ofPred_eq, mem_Ico, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
  rw [this, μ_preimage_zero measurableSet_Ico, unitInterval.volume_Ico, above_sub]

/-- The probability of an event that depends on the cell. -/
lemma hasSum_cell (S : Set ℕ) : HasSum (fun n ↦ if n ∈ S then w n else 0)
    (volume {u : I | cell w u ∈ S}).toReal := by
  have h1 : volume {u : I | cell w u ∈ S} = ∑' n, μ {r : Tape | cell w (r 0) = n ∧ n ∈ S} := by
    rw [← μ_preimage_zero (measurableSet_cell w S), ← measure_iUnion]
    · congr 1; ext r; simp
    · exact fun n n' h ↦ Set.disjoint_left.mpr fun r h1 h2 ↦ h (h1.1.symm.trans h2.1)
    · exact fun n ↦ ((measurable_cell w).comp (measurable_pi_apply 0)
        (measurableSet_singleton n)).inter (.const _)
  have h2 : ∀ n, μ {r : Tape | cell w (r 0) = n ∧ n ∈ S} =
      ENNReal.ofReal (if n ∈ S then w n else 0) := by
    intro n
    split_ifs with h
    · simp only [h, and_true]; exact μ_cell hw n
    · simp [h]
  have hne : ∑' n, ENNReal.ofReal (if n ∈ S then w n else 0) ≠ ⊤ := by
    simp only [← h2, ← h1]; exact measure_ne_top _ _
  have h := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top] at h
  simp only [← h2, ← h1] at h
  convert h using 2 with n
  rw [h2, ENNReal.toReal_ofReal]
  split_ifs
  · exact hw.nonneg n
  · rfl

lemma cell_condAt {n : ℕ} (hn : 0 < w n) (r : Tape) : cell w (condAt (above w) n r 0) = n := by
  rw [condAt, cond_zero]
  obtain ⟨h1, h2⟩ := affine_mem (above_nonneg hw (n + 1))
    (by linarith [above_sub w n] : above w (n + 1) < above w n) (above_le_one hw n) (r 0)
  exact cell_eq_of_mem hw h1 h2

/-- The law of a tape conditioned on the cell `n`. -/
lemma condAt_cell {n : ℕ} (hn : 0 < w n) {E : Set Tape} (hE : MeasurableSet E) :
    μ (condAt (above w) n ⁻¹' E) =
      (ENNReal.ofReal (w n))⁻¹ * μ (E ∩ {r | cell w (r 0) = n}) := by
  rw [condAt, cond_apply (above_nonneg hw _) (by linarith [above_sub w n]) (above_le_one hw n) hE,
    above_sub]
  congr 1
  refine measure_congr ?_
  filter_upwards [cell_ae_eq hw n] with r hr
  simp only [Set.mem_inter_iff]
  exact and_congr_right fun _ ↦ hr.symm

/-- The probability that `E` happens and the cell is in `S`, cell by cell. -/
lemma hasSum_condAt (S : Set ℕ) {E : Set Tape} (hE : MeasurableSet E) :
    HasSum (fun n ↦ if n ∈ S then w n * (μ (condAt (above w) n ⁻¹' E)).toReal else 0)
      (μ (E ∩ {r | cell w (r 0) ∈ S})).toReal := by
  have hc : ∀ n, MeasurableSet {r : Tape | cell w (r 0) = n} := fun n ↦
    ((measurable_cell w).comp (measurable_pi_apply 0)) (measurableSet_singleton n)
  have h1 : μ (E ∩ {r | cell w (r 0) ∈ S}) =
      ∑' n, μ (E ∩ {r : Tape | cell w (r 0) = n} ∩ {_r | n ∈ S}) := by
    rw [← measure_iUnion]
    · congr 1; ext r; simp
    · exact fun n n' h ↦ Set.disjoint_left.mpr fun r h1 h2 ↦ h (h1.1.2.symm.trans h2.1.2)
    · exact fun n ↦ (hE.inter (hc n)).inter (.const _)
  have hne : ∑' n, μ (E ∩ {r : Tape | cell w (r 0) = n} ∩ {_r | n ∈ S}) ≠ ⊤ :=
    h1 ▸ measure_ne_top _ _
  have h := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, ← h1] at h
  convert h using 2 with n
  by_cases hS : n ∈ S
  · simp only [hS, ite_true, ofPred_true, inter_univ]
    rcases (hw.nonneg n).lt_or_eq with hn | hn
    · rw [condAt_cell hw hn hE, ← ENNReal.toReal_ofReal hn.le, ← ENNReal.toReal_mul, ← mul_assoc,
        ENNReal.toReal_ofReal hn.le, ENNReal.mul_inv_cancel (by simpa using hn)
        ENNReal.ofReal_ne_top, one_mul]
    · rw [← hn, zero_mul, measure_mono_null Set.inter_subset_right (by simp [μ_cell hw, ← hn]),
        ENNReal.toReal_zero]
  · simp [hS]

lemma condAt_cell_null {n : ℕ} (hn : 0 < w n) {E : Set Tape} (hE : MeasurableSet E)
    (h0 : μ E = 0) : μ (condAt (above w) n ⁻¹' E) = 0 := by
  rw [condAt_cell hw hn hE, measure_mono_null Set.inter_subset_left h0, mul_zero]

end Simulationist
