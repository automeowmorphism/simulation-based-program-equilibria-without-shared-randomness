module

public import SimProgramEq.Three.Rounding
public import SimProgramEq.Three.Small

@[expose] public section

/-!
# Theorem 12 of Cooper, Oesterheld and Conitzer

The time of a player is the depth of the run of its program. The deviation keeps the action of
runs of small depth, and otherwise plays a mixed strategy read off from the first tape entry.
-/

open MeasureTheory Finset
open scoped Classical unitInterval

set_option linter.unusedSectionVars false

noncomputable section
namespace Uncorrelated

variable {m : ℕ} {A : Player m → Type}

/-! ## Measure theory -/

section Measure

variable {X : Type} [Fintype X]

/-- A conditional law, which may be anything if the condition has probability zero. -/
lemma exists_cond [Nonempty X] {S : Set Tape} (hS : MeasurableSet S) {f : Tape → X}
    (hf : ∀ a, MeasurableSet {r | f r = a}) :
    ∃ p : PMF X, ∀ a, tapeLaw.real S * (p a).toReal = tapeLaw.real (S ∩ {r | f r = a}) := by
  by_cases h0 : tapeLaw S = 0
  · refine ⟨PMF.pure (Classical.arbitrary X), fun a ↦ ?_⟩
    rw [measureReal_def, h0, measureReal_def, measure_mono_null Set.inter_subset_left h0]
    simp
  have hne : tapeLaw S ≠ ⊤ := measure_ne_top _ _
  have hs : ∑ a, tapeLaw (S ∩ {r | f r = a}) = tapeLaw S := by
    have hU : S = ⋃ a ∈ (univ : Finset X), (S ∩ {r | f r = a}) := by ext r; simp
    conv_rhs => rw [hU]
    refine (measure_biUnion_finset (fun a _ b _ hab ↦ ?_) fun a _ ↦ hS.inter (hf a)).symm
    exact Set.disjoint_left.mpr fun r h h' ↦ hab (h.2.symm.trans h'.2)
  refine ⟨PMF.ofFintype (fun a ↦ tapeLaw (S ∩ {r | f r = a}) / tapeLaw S) ?_, fun a ↦ ?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul, hs]
    exact ENNReal.mul_inv_cancel h0 hne
  · rw [PMF.ofFintype_apply, ENNReal.toReal_div, measureReal_def, measureReal_def]
    exact mul_div_cancel₀ _ (ENNReal.toReal_ne_zero.mpr ⟨h0, hne⟩)

variable {N : Tape → ℕ} (hN : Measurable N)
include hN

lemma real_lt_eq (t : ℕ) {S : Set Tape} (hS : MeasurableSet S) :
    ∑ k ∈ range t, tapeLaw.real ({r | N r = k} ∩ S) = tapeLaw.real ({r | N r < t} ∩ S) := by
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext r
    simp
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun r h h' ↦ hab (h.1.symm.trans h'.1)
  · exact fun k _ ↦ (hN (measurableSet_singleton k)).inter hS

lemma hasSum_real {S : Set Tape} (hS : MeasurableSet S) :
    HasSum (fun k ↦ tapeLaw.real ({r | N r = k} ∩ S)) (tapeLaw.real S) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ measureReal_nonneg]
  simp only [real_lt_eq hN _ hS]
  have hU : S = ⋃ t, ({r | N r < t} ∩ S) := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨N r + 1, Nat.lt_succ_self _, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hmono : Monotone fun t : ℕ ↦ ({r | N r < t} ∩ S) :=
    fun s t hst r hr ↦ ⟨lt_of_lt_of_le hr.1 hst, hr.2⟩
  have h := tendsto_measure_iUnion_atTop (μ := tapeLaw) hmono
  rw [← hU] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

lemma real_split (t : ℕ) {S : Set Tape} (_ : MeasurableSet S) : tapeLaw.real S =
    tapeLaw.real ({r | N r < t} ∩ S) + tapeLaw.real ({r | t ≤ N r} ∩ S) := by
  have hm : MeasurableSet {r | N r < t} := hN measurableSet_Iio
  rw [← measureReal_inter_add_sdiff (s := S) hm, Set.inter_comm S]
  congr 2
  ext r
  simp [and_comm]

omit hN in
/-- A dyadic cell of the first tape entry has small probability. -/
lemma real_cell_le (l k : ℕ) :
    tapeLaw.real {r : Tape | ⌊(r 0 : ℝ) * 2 ^ l⌋₊ = k} ≤ (1 / 2) ^ l := by
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  have hm : MeasurableSet {u : I | ⌊(u : ℝ) * 2 ^ l⌋₊ = k} :=
    (Nat.measurable_floor.comp (measurable_subtypeVal.mul_const _)) (measurableSet_singleton k)
  have h := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ (volume : Measure I)) 0).measure_preimage hm.nullMeasurableSet
  have h2 : volume {u : I | ⌊(u : ℝ) * 2 ^ l⌋₊ = k} ≤ ENNReal.ofReal ((1 / 2) ^ l) := by
    rw [unitInterval.volume_apply]
    have hsub : Subtype.val '' {u : I | ⌊(u : ℝ) * 2 ^ l⌋₊ = k} ⊆
        Set.Ico ((k : ℝ) / 2 ^ l) ((k + 1) / 2 ^ l) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Set.mem_ofPred_eq, Nat.floor_eq_iff (mul_nonneg u.2.1 hp.le)] at hu
      exact ⟨(div_le_iff₀ hp).mpr hu.1, (lt_div_iff₀ hp).mpr hu.2⟩
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [Real.volume_Ico]
    congr 1
    rw [← sub_div, add_sub_cancel_left, one_div_pow]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  exact (le_of_eq h).trans h2

end Measure

/-! ## The times of the players -/

lemma Runs.depth_pos {q : Program A} {xs : Inputs A} {r : Tape} {l : List (Reply A)} {n : ℕ}
    {b : Reply A} (H : Runs A q xs r l n b) : 1 ≤ n := by
  induction H with
  | done => exact le_rfl
  | ask _ _ _ _ _ _ => exact (Nat.le_add_left 1 _).trans (le_max_left _ _)
  | wrap _ ih => exact ih

section Times

variable {b : Bots A} {X : (i : Player m) → Tape → A i} (hX : IsPlay (submit b) X)
  (Y : (i : Player m) → Edit (A i) → (j : Player m) → Tape → A j)
  (hY : ∀ i e, IsPlay (deviate b i e) (Y i e))
include hX hY

/-- The deviator's own action. -/
lemma own_action (i : Player m) (e : Edit (A i)) : ∀ᵐ r ∂tapeLaw, ∀ n a,
    Runs A (submit b i) (opponents (submit b) i) r [] n ⟨i, a⟩ → Y i e i r = e.run r n a := by
  filter_upwards [(hY i e i).2] with r ⟨k, hr⟩ n a h
  have h3 : deviate b i e i = .wrap (b i) e := by simp [deviate]
  rw [opponents_deviate_self, h3] at hr
  exact eq_of_heq (Sigma.mk.inj (hr.unique (Runs.wrap h)).2).2

/-- Depths are measurable, for a player with a choice, because deviations have measurable
actions. For a player with one action the time does not matter. -/
lemma exists_time (i : Player m) : ∃ N : Tape → ℕ, Measurable N ∧ (∀ r, 1 ≤ N r) ∧
    ((∃ a a' : A i, a ≠ a') → ∀ᵐ r ∂tapeLaw,
      Runs A (submit b i) (opponents (submit b) i) r [] (N r) ⟨i, X i r⟩) := by
  by_cases hA : ∃ a a' : A i, a ≠ a'
  swap
  · exact ⟨fun _ ↦ 1, measurable_const, fun _ ↦ le_rfl, fun h ↦ absurd h hA⟩
  obtain ⟨a, a', haa⟩ := hA
  let P : Tape → ℕ → Prop := fun r n ↦
    Runs A (submit b i) (opponents (submit b) i) r [] n ⟨i, X i r⟩
  let N₀ : Tape → ℕ := fun r ↦ if h : ∃ n, P r n then h.choose else 1
  have hN₀ : ∀ᵐ r ∂tapeLaw, P r (N₀ r) := by
    filter_upwards [(hX i).2] with r hr
    have : N₀ r = hr.choose := dite_eq_left hr
    rw [this]; exact hr.choose_spec
  let e : ℕ → A i → Edit (A i) := fun t c ↦ ⟨t, 0, fun _ _ ↦ c⟩
  have hge : ∀ t, NullMeasurableSet {r | t ≤ N₀ r} tapeLaw := by
    intro t
    refine NullMeasurableSet.congr (((hY i (e t a) i).1 a).inter
      ((hY i (e t a') i).1 a')).nullMeasurableSet ?_
    filter_upwards [hN₀, own_action hX Y hY i (e t a), own_action hX Y hY i (e t a')]
      with r h0 h1 h2
    have e1 := h1 _ _ h0
    have e2 := h2 _ _ h0
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hlt
      have hlt : ¬ t ≤ N₀ r := hlt
      simp only [Edit.run, e, ite_eq_right hlt] at e1 e2
      exact haa ((h.1 : Y i (e t a) i r = a).symm.trans (e1.trans (e2.symm.trans h.2)))
    · have h : t ≤ N₀ r := h
      simp only [Edit.run, e, ite_eq_left h] at e1 e2
      exact ⟨e1, e2⟩
  have hnull : NullMeasurable N₀ tapeLaw := by
    intro s _
    have : N₀ ⁻¹' s = ⋃ t ∈ s, ({r | t ≤ N₀ r} \ {r | t + 1 ≤ N₀ r}) := by
      ext r
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq, exists_prop]
      constructor
      · exact fun h ↦ ⟨N₀ r, h, le_rfl, by omega⟩
      · rintro ⟨t, h, h1, h2⟩
        rwa [show N₀ r = t by omega]
    rw [this]
    exact .biUnion (Set.to_countable s) fun t _ ↦ (hge t).diff (hge (t + 1))
  have hae := hnull.aemeasurable
  refine ⟨fun r ↦ max 1 (hae.mk N₀ r), (measurable_from_top (f := max 1)).comp hae.measurable_mk,
    fun r ↦ le_max_left _ _, fun _ ↦ ?_⟩
  filter_upwards [hN₀, hae.ae_eq_mk] with r h h'
  rw [← h', max_eq_right h.depth_pos]
  exact h

end Times

/-! ## The schedule and the theorem -/

variable [∀ i, Fintype (A i)]

/-- The condition of Theorem 12 for the action laws of the programs. -/
lemma test12_of_play {G : Game A} {b : Bots A} {X : (i : Player m) → Tape → A i}
    (hX : IsPlay (submit b) X) {Y : (i : Player m) → Edit (A i) → (j : Player m) → Tape → A j}
    (hY : ∀ i e, IsPlay (deviate b i e) (Y i e)) {c : Profile A}
    (hc : ∀ i a, (c i a).toReal = lawOf X i a)
    (hle : ∀ i e, expectedUtility G (Y i e) i ≤ payoff G c i) : Test12 G c 0 := by
  have hne : ∀ i, Nonempty (A i) := fun i ↦ ⟨X i fun _ ↦ 0⟩
  choose N hN hN1 hrun using exists_time hX Y hY
  have hmX := fun i ↦ (hX i).1
  -- the schedule
  have hmt : ∀ i t, MeasurableSet {r | N i r = t} := fun i t ↦ hN i (measurableSet_singleton t)
  choose stage hstage using fun i t ↦ exists_cond (hmt i t) (hmX i)
  let D : Schedule c :=
    { weight := fun i t ↦ tapeLaw.real {r | N i r = t}
      stage := stage
      zero := fun i ↦ by
        have : {r | N i r = 0} = ∅ := by
          ext r
          have := hN1 i r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          omega
        rw [this, measureReal_empty]
      bounds := fun i t ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
      total := fun i ↦ by simpa using hasSum_real (hN i) MeasurableSet.univ
      average := fun i a ↦ by simpa only [hstage, hc, lawOf] using hasSum_real (hN i) (hmX i a) }
  have htail : ∀ i t, tailMass D i t = tapeLaw.real {r | t ≤ N i r} := by
    intro i t
    have h1 := real_split (hN i) t MeasurableSet.univ
    have h2 := real_lt_eq (hN i) t MeasurableSet.univ
    simp only [Set.inter_univ, probReal_univ] at h1 h2
    rw [tailMass_eq, h2]
    linarith
  have hcut : ∀ i t (d : PMF (A i)) a, cutRow D i t d a =
      tapeLaw.real ({r | N i r < t} ∩ {r | X i r = a}) +
        tapeLaw.real {r | t ≤ N i r} * (d a).toReal := by
    intro i t d a
    rw [cutRow, htail]
    congr 1
    rw [← real_lt_eq (hN i) t (hmX i a)]
    exact sum_congr rfl fun k _ ↦ hstage i k a
  refine ⟨D, fun i t ht d ↦ ?_⟩
  rw [zero_mul, sub_zero]
  -- approximate `d` by reading it off from a dyadic cell
  set K : ℝ := (∑ a : Actions A, |G.u a i|) * Fintype.card (A i)
  refine ge_of_tendsto' (x := Filter.atTop)
    (f := fun l : ℕ ↦ payoff G c i + K * (1 / 2) ^ l) ?_ fun l ↦ ?_
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul K).const_add (payoff G c i)
  have hmc : Measurable fun r : Tape ↦ ⌊(r 0 : ℝ) * 2 ^ l⌋₊ :=
    Nat.measurable_floor.comp
      ((measurable_subtypeVal.comp (measurable_pi_apply 0)).mul_const _)
  have hmT : MeasurableSet {r | t ≤ N i r} := hN i measurableSet_Ici
  set cell : Tape → ℕ := fun r ↦ ⌊(r 0 : ℝ) * 2 ^ l⌋₊
  have hcell : ∀ r, cell r < 2 ^ l + 1 := fun r ↦ by
    rw [Nat.lt_succ_iff]
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_left (by positivity) (r 0).2.2
  have hcells : ∀ S : Set Tape, MeasurableSet S →
      ∑ k ∈ range (2 ^ l + 1), tapeLaw.real ({r | cell r = k} ∩ S) = tapeLaw.real S := by
    intro S hS
    rw [real_lt_eq hmc _ hS]
    congr 1
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun _ ↦ hcell r
  obtain ⟨f, hf⟩ := exists_assignment (2 ^ l + 1)
    (fun k ↦ tapeLaw.real ({r | cell r = k} ∩ {r | t ≤ N i r}))
    (fun k ↦ ⟨measureReal_nonneg,
      (measureReal_mono Set.inter_subset_left).trans (real_cell_le l k)⟩)
    (fun a ↦ tapeLaw.real {r | t ≤ N i r} * (d a).toReal)
    (fun a ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg) (by
      rw [hcells _ hmT, ← mul_sum]
      have h1 := d.tsum_coe
      rw [tsum_fintype] at h1
      rw [← ENNReal.toReal_sum fun a _ ↦ d.apply_ne_top a, h1, ENNReal.toReal_one, mul_one])
  let e : Edit (A i) := ⟨t, l, fun k _ ↦ f k⟩
  have hmY := fun j ↦ (hY i e j).1
  -- the deviator's law
  have hown : ∀ᵐ r ∂tapeLaw, Y i e i r = if t ≤ N i r then f (cell r) else X i r := by
    by_cases hA : ∃ a a' : A i, a ≠ a'
    · filter_upwards [hrun i hA, own_action hX Y hY i e] with r h1 h2
      exact h2 _ _ h1
    · push Not at hA
      exact Filter.Eventually.of_forall fun r ↦ hA _ _
  have hlaw : ∀ a, |lawOf (Y i e) i a - cutRow D i t d a| ≤ Fintype.card (A i) * (1 / 2) ^ l := by
    intro a
    have hmfa : MeasurableSet {r | f (cell r) = a} :=
      hmc (MeasurableSet.of_discrete (s := f ⁻¹' {a}))
    have e1 : lawOf (Y i e) i a = tapeLaw.real ({r | N i r < t} ∩ {r | X i r = a}) +
        tapeLaw.real ({r | t ≤ N i r} ∩ {r | f (cell r) = a}) := by
      rw [lawOf, real_split (hN i) t (hmY i a)]
      congr 1
      · refine measureReal_congr ?_
        filter_upwards [hown] with r hr
        refine and_congr_right fun (h : N i r < t) ↦ ?_
        rw [ite_eq_right (not_le.mpr h)] at hr
        simp only [Set.mem_ofPred_eq, hr]
      · refine measureReal_congr ?_
        filter_upwards [hown] with r hr
        refine and_congr_right fun (h : t ≤ N i r) ↦ ?_
        rw [ite_eq_left h] at hr
        simp only [Set.mem_ofPred_eq, hr]
    have e2 : tapeLaw.real ({r | t ≤ N i r} ∩ {r | f (cell r) = a}) =
        ∑ k ∈ range (2 ^ l + 1) with f k = a,
          tapeLaw.real ({r | cell r = k} ∩ {r | t ≤ N i r}) := by
      rw [← hcells _ (hmT.inter hmfa), sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · congr 1
        ext r
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, by rw [h.1]; exact hk⟩⟩
      · rw [← measureReal_empty (μ := tapeLaw)]
        congr 1
        ext r
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, -, h2⟩
        exact hk (h1 ▸ h2)
    rw [e1, hcut, add_sub_add_left_eq_sub, e2]
    exact hf a
  -- the other players' laws
  choose s hs using fun j ↦ exists_cond (hN j (measurableSet_Ici (a := t + 1))) (hmY j)
  have hother : ∀ j ≠ i, lawOf (Y i e) j = cutRow D j (t + 1) (s j) := by
    intro j hj
    funext a
    rw [lawOf, real_split (hN j) (t + 1) (hmY j a), hcut]
    congr 1
    · refine measureReal_congr ?_
      by_cases hA : ∃ a a' : A j, a ≠ a'
      · filter_upwards [hrun j hA, (hY i e j).2] with r h1 ⟨k, h2⟩
        refine and_congr_right fun (h : N j r < t + 1) ↦ ?_
        have h3 : deviate b i e j = submit b j := by simp [deviate, hj]
        rw [h3] at h2
        have h4 := h1.of_depth_le (e := e) (Nat.lt_succ_iff.mp h) (.same _)
          (rel_opponents b i j e) (.inl rfl)
        have h5 : Y i e j r = X j r := eq_of_heq (Sigma.mk.inj (h2.unique h4).2).2
        simp only [Set.mem_ofPred_eq, h5]
      · push Not at hA
        exact Filter.Eventually.of_forall fun r ↦ and_congr_right fun _ ↦
          ⟨fun _ ↦ hA _ _, fun _ ↦ hA _ _⟩
    · exact (hs j a).symm
  have h1 : productPay G (lawOf (Y i e)) i ≤ payoff G c i := by
    rw [← expectedUtility_eq G (Y i e) hmY]; exact hle i e
  refine cut_le D G i t d s _ ?_
  have h2 : cutRows D i t d s = Function.update (lawOf (Y i e)) i (cutRow D i t d) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [cutRows]
    · simp [cutRows, hj, hother j hj]
  rw [h2]
  refine (productPay_update_le G _ i _ (fun j a ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    hlaw).trans ?_
  rw [← mul_assoc]
  exact add_le_add_left h1 _

/-! ## Opponents of tempted players -/

lemma productPay_row (G : Game A) (p : Rows A) (i : Player m) (q : A i → ℝ) :
    productPay G (Function.update p i q) i =
      ∑ a, q a * productPay G (Function.update p i (Pi.single a 1)) i := by
  have e : ∀ (q : A i → ℝ) (a : Actions A), ∏ j, Function.update p i q j (a j) =
      q (a i) * ∏ j ∈ univ.erase i, p j (a j) := by
    intro q a
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp only [productPay, e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_eq_single (a i) (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simp only [Pi.single_eq_same]
  ring

lemma payoff_update (G : Game A) (s : Profile A) (i : Player m) (x : PMF (A i)) :
    payoff G (Function.update s i x) i =
      productPay G (Function.update (fun j a ↦ (s j a).toReal) i fun a ↦ (x a).toReal) i := by
  unfold payoff
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- If a player could gain by a deviation from `c` alone, then the other players have strategies
that hurt this player when it plays as in `c`. -/
lemma hurt_of_play {G : Game A} {b : Bots A} {X : (i : Player m) → Tape → A i}
    (hX : IsPlay (submit b) X) {Y : (i : Player m) → Edit (A i) → (j : Player m) → Tape → A j}
    (hY : ∀ i e, IsPlay (deviate b i e) (Y i e)) {c : Profile A}
    (hc : ∀ i a, (c i a).toReal = lawOf X i a)
    (hle : ∀ i e, expectedUtility G (Y i e) i ≤ payoff G c i) (i : Player m)
    (hi : ∃ x, payoff G c i < payoff G (Function.update c i x) i) :
    ∃ s : Profile A, payoff G (Function.update s i (c i)) i < payoff G c i := by
  by_contra hno
  push Not at hno
  have hne : ∀ i, Nonempty (A i) := fun i ↦ ⟨X i fun _ ↦ 0⟩
  set K : A i → Rows A → ℝ := fun a p ↦ productPay G (Function.update p i (Pi.single a 1)) i
  have hKc : ∀ a, Continuous (K a) := fun a ↦ by
    have h1 : Continuous fun p : Rows A ↦ Function.update p i (Pi.single a (1 : ℝ)) :=
      continuous_id.update i continuous_const
    have h2 : Continuous fun p : Rows A ↦ productPay G p i := by
      unfold productPay; fun_prop
    exact h2.comp h1
  set C : Rows A := fun j a ↦ (c j a).toReal
  have hXC : lawOf X = C := funext fun j ↦ funext fun a ↦ (hc j a).symm
  have hsum1 : ∀ x : PMF (A i), ∑ a, (x a).toReal = 1 := fun x ↦ by
    have h1 := x.tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum fun a _ ↦ x.apply_ne_top a, h1, ENNReal.toReal_one]
  have hval : payoff G c i = ∑ a, (c i a).toReal * K a C := by
    rw [← productPay_row, ← payoff_update, Function.update_eq_self]
  -- a better action and a worse one that is played
  obtain ⟨x, hx⟩ := hi
  rw [payoff_update, productPay_row] at hx
  obtain ⟨dst, hdst⟩ : ∃ a, payoff G c i < K a C := by
    by_contra h
    push Not at h
    refine hx.not_ge ?_
    calc ∑ a, (x a).toReal * K a C ≤ ∑ a, (x a).toReal * payoff G c i :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
      _ = payoff G c i := by rw [← sum_mul, hsum1, one_mul]
  obtain ⟨src, hpos, hsrc⟩ : ∃ a, 0 < (c i a).toReal ∧ K a C ≤ payoff G c i := by
    by_contra h
    push Not at h
    obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < (c i a).toReal := by
      by_contra h0
      push Not at h0
      have := hsum1 (c i)
      linarith [sum_nonpos fun a (_ : a ∈ univ) ↦ h0 a]
    have hlt : ∑ a, (c i a).toReal * payoff G c i < ∑ a, (c i a).toReal * K a C := by
      refine sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, mem_univ _, mul_lt_mul_of_pos_left (h _ ha₀) ha₀⟩
      rcases (ENNReal.toReal_nonneg (a := c i a)).lt_or_eq with h1 | h1
      · exact (mul_lt_mul_of_pos_left (h _ h1) h1).le
      · rw [← h1]; simp
    rw [← sum_mul, hsum1, one_mul, ← hval] at hlt
    exact lt_irrefl _ hlt
  have hne' : src ≠ dst := fun h ↦ (h ▸ hsrc).not_gt hdst
  -- ever smaller deviations
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  choose e θ hθ hmove hclose using fun n ↦ small_deviation b hX i src dst hne'
    (by rw [← hc]; exact hpos) (Y i) (hY i) (hη n)
  have hKi : ∀ a (p : Rows A) q, K a (Function.update p i q) = K a p := fun a p q ↦ by
    simp only [K, Function.update_idem]
  have hlim : ∀ a, Filter.Tendsto (fun n ↦ K a (lawOf (Y i (e n)))) Filter.atTop
      (nhds (K a C)) := by
    intro a
    have h1 : Filter.Tendsto (fun n ↦ Function.update (lawOf (Y i (e n))) i (C i)) Filter.atTop
        (nhds C) := by
      refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun a' ↦ ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp only [Function.update_of_ne hj]
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Real.dist_eq, ← hXC]
        exact hclose n j hj a'
    simpa only [hKi, Function.comp_def] using ((hKc a).tendsto C).comp h1
  have hev := ((hlim dst).sub (hlim src)).eventually_const_lt
    (show 0 < K dst C - K src C by linarith)
  obtain ⟨n, hn⟩ := hev.exists
  have hmY := fun j ↦ (hY i (e n) j).1
  set L := lawOf (Y i (e n))
  -- the opponents' laws are strategies, so they do not hurt the player at `c`
  choose s hs using fun j ↦ exists_cond MeasurableSet.univ (hmY j)
  simp only [probReal_univ, one_mul, Set.univ_inter] at hs
  have h1 : payoff G c i ≤ ∑ a, (c i a).toReal * K a L := by
    refine (hno s).trans (le_of_eq ?_)
    rw [payoff_update, productPay_row]
    have : (fun j a ↦ (s j a).toReal) = L := funext fun j ↦ funext fun a ↦ hs j a
    rw [this]
  have h2 : productPay G L i = ∑ a, L i a * K a L := by
    rw [← productPay_row, Function.update_eq_self]
  have h3 := hle i (e n)
  rw [expectedUtility_eq G _ hmY] at h3
  change productPay G L i ≤ _ at h3
  have h4 : ∑ a, L i a * K a L =
      ∑ a, (c i a).toReal * K a L + θ n * (K dst L - K src L) := by
    simp only [L, hmove n, hc, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true]
    ring
  have h5 := mul_pos (hθ n) hn
  rw [h2, h4] at h3
  linarith

/-- The strategies of the programs in an equilibrium meet both necessary conditions. -/
theorem necessary_of_equilibrium {G : Game A} {b : Bots A} {v : Player m → ℝ}
    (hb : HaltOutputIndependently b) (he : ProgramEquilibrium G b v) {c : Profile A}
    (h : HasStrategies b c) : payoff G c = v ∧ Test12 G c 0 ∧
      ∀ i, (∃ x, payoff G c i < payoff G (Function.update c i x) i) →
        ∃ s : Profile A, payoff G (Function.update s i (c i)) i < payoff G c i := by
  obtain ⟨⟨X', hX', hv⟩, heq⟩ := he
  obtain ⟨X, hX, hXc⟩ := h
  choose Y hY hle using fun i e ↦ heq i e (hb.2 i e)
  have hc : ∀ i a, (c i a).toReal = lawOf X i a := fun i a ↦ by rw [← hXc]; rfl
  have hc' : ∀ i a, (c i a).toReal = lawOf X' i a := fun i a ↦ by
    rw [hc]
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [(hX i).2, (hX' i).2] with r ⟨n, h1⟩ ⟨n', h2⟩
    have h3 : X i r = X' i r := by simpa using (h1.unique h2).2
    exact ⟨fun h ↦ h3.symm.trans h, fun h ↦ h3.trans h⟩
  have hpay : payoff G c = v := by
    rw [← hv]
    funext i
    rw [expectedUtility_eq G X' fun i ↦ (hX' i).1]
    exact congrArg (productPay G · i) (funext fun j ↦ funext fun a ↦ hc' j a)
  rw [← hpay] at hle
  exact ⟨hpay, test12_of_play hX hY hc hle, hurt_of_play hX hY hc hle⟩

theorem necessary_of_supported {G : Game A} {v : Player m → ℝ} (h : Supported G v) :
    ∃ c : Profile A, payoff G c = v ∧ Test12 G c 0 ∧
      ∀ i, (∃ x, payoff G c i < payoff G (Function.update c i x) i) →
        ∃ s : Profile A, payoff G (Function.update s i (c i)) i < payoff G c i := by
  obtain ⟨b, hb, he⟩ := h
  obtain ⟨X, hX, -⟩ := he.1
  have hne : ∀ i, Nonempty (A i) := fun i ↦ ⟨X i fun _ ↦ 0⟩
  choose c hc using fun i ↦ exists_cond MeasurableSet.univ (hX i).1
  simp only [probReal_univ, one_mul, Set.univ_inter] at hc
  exact ⟨c, necessary_of_equilibrium hb he ⟨X, hX, fun i a ↦
    ((ENNReal.toReal_eq_toReal_iff' ((c i).apply_ne_top a) (measure_ne_top _ _)).mp
      (hc i a)).symm⟩⟩

end Uncorrelated

end
