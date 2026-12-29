module

public import SimProgramEq.Time

@[expose] public section

/-!
# Sampling an action from a mixed strategy

The inverse distribution function of a mixed strategy `w`, applied to a uniform point, has
law `w`.
-/

open MeasureTheory Set
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The total weight of the first `j` actions in a fixed order. -/
def cum (w : A → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card A) ↦ (i : ℕ) < j),
    w ((Fintype.equivFin A).symm i)

/-- The interval of `a`. -/
def piece (w : A → ℝ) (a : A) : Set I :=
  {u | cum w (Fintype.equivFin A a) ≤ u ∧ (u : ℝ) < cum w (Fintype.equivFin A a + 1)}

/-- The action whose interval contains `u`. -/
def samp (w : A → ℝ) (u : I) : A :=
  if h : ∃ a, u ∈ piece w a then h.choose else Classical.arbitrary A

variable {w : A → ℝ}

lemma cum_zero (w : A → ℝ) : cum w 0 = 0 := by simp [cum]

lemma cum_succ (w : A → ℝ) (j : ℕ) :
    cum w (j + 1) = cum w j +
      if h : j < Fintype.card A then w ((Fintype.equivFin A).symm ⟨j, h⟩) else 0 := by
  unfold cum
  split_ifs with h
  · have : Finset.univ.filter (fun i : Fin (Fintype.card A) ↦ (i : ℕ) < j + 1) =
        insert ⟨j, h⟩ (Finset.univ.filter (fun i : Fin (Fintype.card A) ↦ (i : ℕ) < j)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [this, Finset.sum_insert (by simp), add_comm]
  · have : Finset.univ.filter (fun i : Fin (Fintype.card A) ↦ (i : ℕ) < j + 1) =
        Finset.univ.filter (fun i : Fin (Fintype.card A) ↦ (i : ℕ) < j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [this, add_zero]

lemma cum_succ_sub (w : A → ℝ) (a : A) :
    cum w (Fintype.equivFin A a + 1) - cum w (Fintype.equivFin A a) = w a := by
  rw [cum_succ, dif_pos (Fintype.equivFin A a).2]
  simp

variable (hw : w ∈ stdSimplex ℝ A)
include hw

lemma cum_mono {j k : ℕ} (hjk : j ≤ k) : cum w j ≤ cum w k :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun i ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    fun _ _ _ ↦ hw.1 _

lemma cum_card : cum w (Fintype.card A) = 1 := by
  rw [← hw.2, cum]
  have : Finset.univ.filter (fun i : Fin (Fintype.card A) ↦ (i : ℕ) < Fintype.card A) =
    Finset.univ := by ext i; simp
  rw [this]
  exact Fintype.sum_equiv (Fintype.equivFin A).symm _ _ fun _ ↦ rfl

lemma cum_nonneg (j : ℕ) : 0 ≤ cum w j := cum_zero w ▸ cum_mono hw (Nat.zero_le j)

lemma cum_le_one (j : ℕ) : cum w j ≤ 1 := by
  rcases le_total j (Fintype.card A) with h | h
  · exact cum_card hw ▸ cum_mono hw h
  · have : Finset.univ.filter (fun i : Fin (Fintype.card A) ↦ (i : ℕ) < j) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [cum, this, ← hw.2]
    exact (Fintype.sum_equiv (Fintype.equivFin A).symm _ _ fun _ ↦ rfl).le

omit hw in
lemma measurableSet_piece (w : A → ℝ) (a : A) : MeasurableSet (piece w a) :=
  (measurableSet_le measurable_const measurable_subtypeVal).inter
    (measurableSet_lt measurable_subtypeVal measurable_const)

lemma piece_disjoint {a a' : A} {u : I} (h : u ∈ piece w a) (h' : u ∈ piece w a') : a = a' := by
  by_contra hne
  have hne' : Fintype.equivFin A a ≠ Fintype.equivFin A a' :=
    fun h ↦ hne ((Fintype.equivFin A).injective h)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
  · have := cum_mono hw (show (Fintype.equivFin A a : ℕ) + 1 ≤ Fintype.equivFin A a' by omega)
    linarith [h.2, h'.1]
  · have := cum_mono hw (show (Fintype.equivFin A a' : ℕ) + 1 ≤ Fintype.equivFin A a by omega)
    linarith [h.1, h'.2]

lemma exists_piece {u : I} (hu : (u : ℝ) < 1) : ∃ a, u ∈ piece w a := by
  have hex : ∃ m, (u : ℝ) < cum w m := ⟨Fintype.card A, by rw [cum_card hw]; exact hu⟩
  set m := Nat.find hex
  have hm : (u : ℝ) < cum w m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h; rw [h, cum_zero] at hm; exact absurd u.2.1 (not_le.mpr hm)
  have hmn : m ≤ Fintype.card A := Nat.find_min' hex (by rw [cum_card hw]; exact hu)
  have hlow : cum w (m - 1) ≤ u := not_lt.mp (Nat.find_min hex (by omega))
  refine ⟨(Fintype.equivFin A).symm ⟨m - 1, by omega⟩, ?_⟩
  simp only [piece, mem_ofPred_eq, Equiv.apply_symm_apply]
  exact ⟨hlow, by rw [show m - 1 + 1 = m by omega]; exact hm⟩

lemma samp_eq_iff_of_mem {a : A} {u : I} (h : u ∈ piece w a) (a' : A) :
    samp w u = a' ↔ a = a' := by
  have hex : ∃ a, u ∈ piece w a := ⟨a, h⟩
  rw [samp, dif_pos hex]
  exact ⟨fun h' ↦ h' ▸ piece_disjoint hw h hex.choose_spec,
    fun h' ↦ h' ▸ (piece_disjoint hw h hex.choose_spec).symm⟩

lemma samp_ae_eq (a : A) : {u : I | samp w u = a} =ᵐ[volume] piece w a := by
  have hnull : (volume : Measure I) {u | ¬ (u : ℝ) < 1} = 0 := by
    have : {u : I | ¬ (u : ℝ) < 1} = Icc 1 1 := by
      ext u; simp only [mem_ofPred_eq, not_lt, mem_Icc, ← Subtype.coe_le_coe]
      exact ⟨fun h ↦ ⟨h, u.2.2⟩, fun h ↦ h.1⟩
    rw [this, unitInterval.volume_Icc, sub_self, ENNReal.ofReal_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with u hu
  simp only [not_not] at hu
  obtain ⟨a', ha'⟩ := exists_piece hw hu
  rw [samp_eq_iff_of_mem hw ha']
  exact ⟨fun h ↦ h ▸ ha', fun h ↦ piece_disjoint hw ha' h⟩

/-- The sampler has law `w`. -/
lemma volume_samp (a : A) : volume {u : I | samp w u = a} = ENNReal.ofReal (w a) := by
  rw [measure_congr (samp_ae_eq hw a)]
  have h0 := cum_nonneg hw (Fintype.equivFin A a)
  have h1 := cum_le_one hw (Fintype.equivFin A a + 1)
  have : piece w a = Ico (⟨_, h0, (cum_le_one hw _)⟩ : I) ⟨_, (cum_nonneg hw _), h1⟩ := by
    ext u; simp [piece, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
  rw [this, unitInterval.volume_Ico]
  simp only
  rw [cum_succ_sub]

lemma measurableSet_samp_eq (a : A) : MeasurableSet {u | samp w u = a} := by
  have hH : MeasurableSet {u : I | ∃ a, u ∈ piece w a} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun a ↦ measurableSet_piece w a
  have : {u | samp w u = a} = piece w a ∪ ({u | ¬ ∃ a, u ∈ piece w a} ∩
      {_u | Classical.arbitrary A = a}) := by
    ext u
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    by_cases hex : ∃ a, u ∈ piece w a
    · obtain ⟨a', ha'⟩ := hex
      rw [samp_eq_iff_of_mem hw ha']
      constructor
      · intro h; left; exact h ▸ ha'
      · rintro (h | ⟨h, -⟩)
        · exact piece_disjoint hw ha' h
        · exact absurd ⟨a', ha'⟩ h
    · have : samp w u = Classical.arbitrary A := by rw [samp, dif_neg hex]
      rw [this]
      constructor
      · intro h; right; exact ⟨hex, h⟩
      · rintro (h | ⟨-, h⟩)
        · exact absurd ⟨a, h⟩ hex
        · exact h
  rw [this]
  exact (measurableSet_piece w a).union (hH.compl.inter (MeasurableSet.const _))

/-- Sampling from entry `i` of a fresh tape. -/
lemma μ_samp (i : ℕ) (a : A) : μ {r | samp w (r i) = a} = ENNReal.ofReal (w a) := by
  rw [← volume_samp hw a]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure I)) i).measure_preimage
    (measurableSet_samp_eq hw a).nullMeasurableSet

end Simulationist
