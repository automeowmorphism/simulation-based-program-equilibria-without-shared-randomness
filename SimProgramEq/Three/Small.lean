module

public import SimProgramEq.Three.Cells
public import SimProgramEq.Three.Pay

@[expose] public section

open MeasureTheory Filter
open scoped Classical unitInterval Topology

noncomputable section
namespace Uncorrelated

variable {m : ℕ} {A : Player m → Type}

lemma opponents_deviate_self (b : Bots A) (i : Player m) (e : Edit (A i)) :
    opponents (deviate b i e) i = opponents (submit b) i := by
  funext k
  simp [opponents, deviate, Fin.succAbove_ne]

lemma rel_opponents (b : Bots A) (i j : Player m) (e : Edit (A i)) (k : Fin m) :
    Rel e (opponents (submit b) j k) (opponents (deviate b i e) j k) := by
  unfold opponents deviate
  generalize Fin.succAbove j k = l
  by_cases h : l = i
  · subst h
    simpa [submit] using Rel.edit (e := e) (b l)
  · simpa [h] using Rel.same (e := e) (submit b l)

lemma tape_zero_null (x : ℝ) : tapeLaw {r : Tape | (r 0 : ℝ) = x} = 0 := by
  have hs : MeasurableSet {u : unitInterval | (u : ℝ) = x} :=
    measurable_subtypeVal (measurableSet_singleton x)
  have h := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ (volume : Measure unitInterval)) 0).measure_preimage hs.nullMeasurableSet
  refine h.trans (Set.Subsingleton.measure_zero ?_ _)
  intro u hu v hv
  exact Subtype.ext (hu.trans hv.symm)

variable [∀ i, Fintype (A i)]

omit [∀ i, Fintype (A i)] in
lemma law_close {X Y : (i : Player m) → Tape → A i} (j : Player m) (a : A j) :
    |lawOf Y j a - lawOf X j a| ≤ tapeLaw.real {r | Y j r ≠ X j r} := by
  have h1 : lawOf Y j a ≤ lawOf X j a + tapeLaw.real {r | Y j r ≠ X j r} := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro r hr
    by_cases h : Y j r = X j r
    · exact .inl (h.symm.trans hr)
    · exact .inr h
  have h2 : lawOf X j a ≤ lawOf Y j a + tapeLaw.real {r | Y j r ≠ X j r} := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro r hr
    by_cases h : Y j r = X j r
    · exact .inl (h.trans hr)
    · exact .inr h
  rw [abs_le]
  constructor <;> linarith

/-- Small deviations. If player i plays src with positive probability, some edit moves
a probability θ from src to dst, while the other players' laws change by at most η. -/
theorem small_deviation (b : Bots A) {X : (j : Player m) → Tape → A j}
    (hX : IsPlay (submit b) X) (i : Player m) (src dst : A i) (hne : src ≠ dst)
    (hpos : 0 < lawOf X i src)
    (Y : Edit (A i) → (j : Player m) → Tape → A j)
    (hY : ∀ e, IsPlay (deviate b i e) (Y e)) {η : ℝ} (hη : 0 < η) :
    ∃ (e : Edit (A i)) (θ : ℝ), 0 < θ ∧ (∀ a, lawOf (Y e) i a =
        lawOf X i a + (if a = dst then θ else 0) - if a = src then θ else 0) ∧
      ∀ j ≠ i, ∀ a, |lawOf (Y e) j a - lawOf X j a| ≤ η := by
  have hmX := (hX i).1
  set S : Set Tape := {r | X i r = src} with hS
  have hm0 : Measurable fun r : Tape ↦ (r 0 : ℝ) :=
    measurable_subtypeVal.comp (measurable_pi_apply 0)
  let ν : Measure ℝ := (tapeLaw.restrict S).map fun r ↦ (r 0 : ℝ)
  have hν : ∀ T : Set ℝ, MeasurableSet T → ν T = tapeLaw ({r | (r 0 : ℝ) ∈ T} ∩ S) := by
    intro T hT
    rw [Measure.map_apply hm0 hT, Measure.restrict_apply (hm0 hT)]
    rfl
  have hν0 : ν ≠ 0 := by
    intro h
    have h1 := hν Set.univ MeasurableSet.univ
    rw [h] at h1
    simp only [FunLike.coe_zero, Pi.zero_apply, Set.mem_univ, Set.ofPred_true,
      Set.univ_inter] at h1
    have : lawOf X i src = 0 := by
      change (tapeLaw S).toReal = 0
      rw [← h1]; rfl
    exact hpos.ne' this
  have hs : ∀ x, ν {x} = 0 := fun x ↦ by
    rw [hν _ (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (tape_zero_null x)
  have : NullSingletonClass ν := ⟨hs⟩
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have hI : ∀ᵐ y ∂ν, y ∈ Set.Ico (0 : ℝ) 1 := by
    have h1 : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_iff hm0.aemeasurable measurableSet_Icc).2
        (Eventually.of_forall fun r ↦ (r 0).2)
    filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 (hs 1)] with y hy hy1
    exact ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
  obtain ⟨x, hx, hfreq⟩ := exists_point ν hν0 hI
  set e := halfEdit src dst x
  -- the other players do not notice, for almost every tape and all large n
  have hother : ∀ j ≠ i, ∀ᵐ r ∂tapeLaw, ∀ᶠ n in atTop, Y (e n) j r = X j r := by
    intro j hj
    have hall : ∀ᵐ r ∂tapeLaw, ∀ n, ∃ k,
        Runs A (deviate b i (e n) j) (opponents (deviate b i (e n)) j) r [] k ⟨j, Y (e n) j r⟩ :=
      ae_all_iff.2 fun n ↦ (hY (e n) j).2
    filter_upwards [(hX j).2, hall] with r ⟨k, hr⟩ hr'
    obtain ⟨F, hF⟩ := Runs.finite hr i
    filter_upwards [eventually_not_sib x (F.image (Subtype.val : unitInterval → ℝ))] with n hn
    have h1 := hF (e n) (fun y hy ↦ fun h ↦ hn y (Finset.mem_image_of_mem _ hy)
      (sib_of_hits h)) _ _ (.same _)
      (rel_opponents b i j (e n)) (.inl rfl)
    obtain ⟨k', h2⟩ := hr' n
    have h3 : deviate b i (e n) j = submit b j := by simp [deviate, hj]
    rw [h3] at h2
    exact eq_of_heq (Sigma.mk.inj (h2.unique h1).2).2
  have hsmall : ∀ᶠ n in atTop, ∀ j, j ≠ i →
      tapeLaw.real {r | Y (e n) j r ≠ X j r} < η := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    have hm : ∀ n, MeasurableSet {r | Y (e n) j r ≠ X j r} := by
      intro n
      have : {r | Y (e n) j r ≠ X j r} =
          (⋃ a : A j, {r | Y (e n) j r = a} ∩ {r | X j r = a})ᶜ := by
        ext r
        simp only [ne_eq, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff,
          not_exists, not_and]
        exact ⟨fun h a h1 h2 ↦ h (h1.trans h2.symm), fun h h1 ↦ h _ h1 rfl⟩
      rw [this]
      exact (MeasurableSet.iUnion fun a ↦ ((hY (e n) j).1 a).inter ((hX j).1 a)).compl
    have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (μ := tapeLaw) MeasurableSet.empty hm (by
        filter_upwards [hother j hj] with r hr
        filter_upwards [hr] with n hn
        simp [hn])
    rw [measure_empty] at ht
    have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    filter_upwards [ht'.eventually_lt_const (show (0 : ENNReal).toReal < η by simpa)] with n hn _
    exact hn
  obtain ⟨n, hnpos, hn⟩ := (hfreq.and_eventually hsmall).exists
  -- player i's own law
  have hown : ∀ᵐ r ∂tapeLaw, Y (e n) i r = if Sib x n (r 0) ∧ X i r = src then dst else X i r := by
    filter_upwards [(hX i).2, (hY (e n) i).2] with r ⟨k, hr⟩ ⟨k', hr'⟩
    have h3 : deviate b i (e n) i = .wrap (b i) (e n) := by simp [deviate]
    rw [opponents_deviate_self, h3] at hr'
    rw [← halfEdit_run src dst x n r k]
    exact eq_of_heq (Sigma.mk.inj (hr'.unique (Runs.wrap hr)).2).2
  set T : Set Tape := {r | (r 0 : ℝ) ∈ {y | Sib x n y}} ∩ S with hT
  have hmT : MeasurableSet {y | Sib x n y} :=
    (measurable_flr n (measurableSet_singleton _)).inter
      (measurable_flr (n + 1) (measurableSet_singleton _)).compl
  have hTpos : 0 < tapeLaw.real T := by
    rw [hν _ hmT] at hnpos
    exact ENNReal.toReal_pos hnpos.ne' (measure_ne_top _ _)
  have hTm : MeasurableSet T := (hm0 hmT).inter (hmX src)
  refine ⟨e n, _, hTpos, fun a ↦ ?_, fun j hj a ↦ (law_close j a).trans (hn j hj).le⟩
  have hlaw : lawOf (Y (e n)) i a =
      tapeLaw.real {r | (if Sib x n (r 0) ∧ X i r = src then dst else X i r) = a} := by
    refine measureReal_congr ?_
    filter_upwards [hown] with r hr
    simp only [hr]
  have hT' : ∀ r : Tape, r ∈ T ↔ Sib x n (r 0) ∧ X i r = src := fun r ↦ Iff.rfl
  rw [hlaw]
  simp only [← hT', lawOf]
  by_cases h1 : a = dst
  · subst h1
    have hdis : Disjoint {r | X i r = a} T := Set.disjoint_left.mpr fun r h h' ↦
      hne (h'.2.symm.trans h)
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne), sub_zero, ← measureReal_union hdis hTm]
    congr 1
    ext r
    by_cases h : r ∈ T <;> simp [h]
  · rw [ite_eq_right h1, add_zero]
    by_cases h2 : a = src
    · subst h2
      have hsub : T ⊆ {r | X i r = a} := fun r h ↦ h.2
      rw [ite_eq_left rfl, ← measureReal_sdiff hsub hTm]
      congr 1
      ext r
      by_cases h : r ∈ T <;> simp [h, Ne.symm h1]
    · rw [ite_eq_right h2, sub_zero]
      congr 1
      ext r
      by_cases h : r ∈ T
      · have h3 : X i r = src := h.2
        simp [h, h3, Ne.symm h1, Ne.symm h2]
      · simp [h]

end Uncorrelated

end
