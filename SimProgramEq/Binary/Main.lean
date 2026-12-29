module

public import SimProgramEq.Binary.Guard
public import SimProgramEq.Binary.Numbers
public import SimProgramEq.Margin.Bridge

@[expose] public section

/-!
# The 2x2 rule: sufficiency

The programs of `Guard` for the schedule of Theorem 12 are an equilibrium.
-/

open MeasureTheory Finset SimProgramEq
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false

/-! ## The cells of a schedule -/

/-- The cell `n` has the weight of the action `n.bodd` at time `n.div2`. -/
def cells (M : ℕ → ℝ) (c : ℕ → Bool → ℝ) (n : ℕ) : ℝ :=
  (M n.div2 - M (n.div2 + 1)) * c n.div2 n.bodd

lemma hasSum_bodd {v : ℕ → ℝ} {V : ℝ} (hv : HasSum v V) (a : Bool) :
    HasSum (fun n : ℕ ↦ if n.bodd = a then v n.div2 else 0) V := by
  have hinj : Function.Injective (Nat.bit a) := fun k l h ↦ by
    simpa using congrArg Nat.div2 h
  refine (hinj.hasSum_iff fun n hn ↦ ite_eq_right fun h ↦ hn ⟨n.div2, ?_⟩).mp ?_
  · rw [← h]; exact Nat.bit_bodd_div2 n
  · convert hv using 1
    funext k
    simp

section Cells

variable {M : ℕ → ℝ} {c : ℕ → Bool → ℝ} (h : Sched M c)
include h

lemma hasSum_cells (a : Bool) :
    HasSum (fun n : ℕ ↦ if n.bodd = a then cells M c n else 0) (avg M c a) := by
  convert hasSum_bodd (h.hasSum a) a using 2 with n
  split_ifs with ha
  · rw [cells, ha]
  · rfl

lemma weights_cells : Weights (cells M c) where
  nonneg n := mul_nonneg (h.weight_nonneg _) ((h.mem _).1 _)
  total := by
    have h1 := (hasSum_cells h true).add (hasSum_cells h false)
    have h2 := h.avg_mem.2
    rw [Fintype.sum_bool] at h2
    rw [h2] at h1
    convert h1 using 2 with n
    cases n.bodd <;> simp

lemma toReal_bodd (a : Bool) :
    (volume {u : I | cell (cells M c) u ∈ {n | n.bodd = a}}).toReal = avg M c a :=
  (hasSum_cell (weights_cells h) _).unique (by
    convert hasSum_cells h a using 2
    exact ite_congr rfl (fun _ ↦ rfl) fun _ ↦ rfl)

lemma toReal_late (a : Bool) (m : ℕ) :
    (volume {u : I | cell (cells M c) u ∈ {n | n.bodd = a ∧ m < 2 * n.div2}}).toReal =
      rest M c (m.div2 + 1) a := by
  have h1 := hasSum_cell (weights_cells h) {n | n.bodd = a ∧ m < 2 * n.div2}
  have h2 : HasSum (fun k ↦ if k < m.div2 + 1 then (M k - M (k + 1)) * c k a else 0)
      (∑ k ∈ range (m.div2 + 1), (M k - M (k + 1)) * c k a) := by
    set F := fun k ↦ if k < m.div2 + 1 then (M k - M (k + 1)) * c k a else 0
    have : HasSum F (∑ k ∈ range (m.div2 + 1), F k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right fun h ↦ hk (mem_range.mpr h)
    rwa [sum_congr rfl fun k hk ↦ ite_eq_left (mem_range.mp hk)] at this
  have h3 := h1.add (hasSum_bodd h2 a)
  rw [rest, eq_sub_iff_add_eq]
  refine h3.unique ?_
  convert hasSum_cells h a using 2 with n
  by_cases ha : n.bodd = a
  · have : m < 2 * n.div2 ↔ ¬ n.div2 < m.div2 + 1 := by
      simp only [Nat.div2_val]; omega
    by_cases hn : n.div2 < m.div2 + 1 <;> simp [ha, this, hn, cells]
  · simp [ha]

omit h in
/-- The mass of the action `W` in the cells before that of `W` at time `t`. -/
lemma sum_cells_bit (W : Bool) (t : ℕ) :
    ∑ n ∈ range (Nat.bit W t), (if n.bodd = W then cells M c n else 0) =
      ∑ k ∈ range t, (M k - M (k + 1)) * c k W := by
  have h2 : ∀ k : ℕ, (2 * k).bodd = false ∧ (2 * k).div2 = k ∧ (2 * k + 1).bodd = true ∧
      (2 * k + 1).div2 = k := fun k ↦ by
    simp [Nat.div2_val]
  have key : ∑ n ∈ range (2 * t), (if n.bodd = W then cells M c n else 0) =
      ∑ k ∈ range t, (M k - M (k + 1)) * c k W := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, add_assoc]
      congr 1
      cases W <;> simp [cells, h2]
  cases W
  · simpa [Nat.bit] using key
  · simpa [Nat.bit, sum_range_succ, h2] using key

end Cells

/-! ## One direction -/

section Side

variable {U : Bool → Bool → ℝ} {M M' : ℕ → ℝ} {c c' : ℕ → Bool → ℝ} (h : Sched M c)
  (h' : Sched M' c')

lemma eq_of_mem {X Y : Bool → ℝ} (hX : X ∈ stdSimplex ℝ Bool) (hY : Y ∈ stdSimplex ℝ Bool)
    (H : Bool) (hH : X H = Y H) : X = Y := by
  funext a
  by_cases ha : a = H
  · rw [ha, hH]
  · rw [show a = !H from Bool.eq_not.mpr ha, bool_not hX, bool_not hY, hH]

lemma law_run_mem' {A B : Type} [Fintype A] [Fintype B] (P : Program B A) (hP : Robust P)
    {f : Tape → Option A} (hf : ∀ o, MeasurableSet {r | f r = o}) (hh : Halts f) :
    law (P.run f) ∈ stdSimplex ℝ B := by
  have h2 := hP ⟨fun _ ↦ f, fun _ ↦ hf⟩ hh
  rw [Halts, ae_iff] at h2
  exact law_mem (measurableSet_none (P.measurableSet_run fun a ↦ hf _)) (by simpa using h2)

include h h'

/-- The opponent of a player with payoffs `U` has a program against which this player, by any
deviation, gets at most `0`. -/
theorem exists_guard (h0 : pay U (avg M c) (avg M' c') = 0) (hT : Margin U M c M' c' 0)
    (hurt : (∃ a, 0 < pay U (Pi.single a 1) (avg M' c')) →
      ∃ s ∈ stdSimplex ℝ Bool, pay U (avg M c) s < 0) :
    ∃ (W H : Bool) (ρ : ℕ → I) (N : ℕ), ∀ f : Tape → Option Bool,
      (∀ o, MeasurableSet {r | f r = o}) → Halts f →
        pay U (law f) (law ((Guard.mk (cells M' c') (cells M c) W H ρ N).program.run f)) ≤ 0 := by
  set C := avg M c
  set E := avg M' c'
  have hC : C ∈ stdSimplex ℝ Bool := h.avg_mem
  have hE : E ∈ stdSimplex ℝ Bool := h'.avg_mem
  have hw := weights_cells h
  have hw' := weights_cells h'
  by_cases ht : ∃ a, 0 < pay U (Pi.single a 1) E
  · obtain ⟨a, ha⟩ := ht
    obtain ⟨s, hs, hs'⟩ := hurt ⟨a, ha⟩
    obtain ⟨H, hH⟩ := exists_hurt hs hs'
    obtain ⟨W, rfl⟩ : ∃ W, a = !W := ⟨!a, by simp⟩
    have hg := gain_pos hC hE h0 ha
    have hh := harm_pos hC hE h0 hH
    set g := gain U E W
    set k := cross U W H
    set l := harm U C H
    have hk : 0 < l - k * C W := cross_lt h h' h0 hT hg hh
    have hfair : ∀ t, fair g l k (rest M c t W) ≤ rest M' c' (t + 1) (!H) :=
      fair_le_rest h h' h0 hT hg hh
    obtain ⟨L₁, L₂, hL₁, hL⟩ := fair_slope hg hh hk
    obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (L₂ / L₁))
    have hN1 : 1 ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
    have hNL : L₂ ≤ N * L₁ := (div_le_iff₀ hL₁).mp ((le_max_right _ _).trans hN)
    -- the mass of `W` in the cells from `m` on
    set w : ℕ → ℝ := fun n ↦ if n.bodd = W then cells M c n else 0
    set b : ℕ → ℝ := fun m ↦ C W - ∑ n ∈ range m, w n
    have hwn : ∀ n, 0 ≤ w n := fun n ↦ by
      simp only [w]; split_ifs
      · exact hw.nonneg n
      · rfl
    have hbw : ∀ m, b m - b (m + 1) = w m := fun m ↦ by simp only [b, sum_range_succ]; ring
    have hb0 : b 0 = C W := by simp [b]
    have hblim : Filter.Tendsto b Filter.atTop (nhds 0) := by
      have := (hasSum_cells h W).tendsto_sum_nat.const_sub (C W)
      rwa [sub_self] at this
    have hbnn : ∀ m, 0 ≤ b m := fun m ↦
      sub_nonneg.mpr (sum_le_hasSum _ (fun k _ ↦ hwn k) (hasSum_cells h W))
    have hble : ∀ m, b m ≤ C W := fun m ↦ sub_le_self _ (sum_nonneg fun k _ ↦ hwn k)
    have hbW : ∀ m : ℕ, m.bodd = W → b m = rest M c m.div2 W := by
      intro m hm
      have := sum_cells_bit (M := M) (c := c) W m.div2
      rw [← hm, Nat.bit_bodd_div2, hm] at this
      simp only [b, w, this, rest, C]
    let ρ : ℕ → I := fun m ↦
      Set.projIcc 0 1 zero_le_one (fair g l k (b m) / rest M' c' (m.div2 + 1) (!H))
    refine ⟨W, H, ρ, N, fun f hf hhf ↦ ?_⟩
    set G : Guard := ⟨cells M' c', cells M c, W, H, ρ, N⟩
    have hn : μ {x | f x = none} = 0 := by rw [Halts, ae_iff] at hhf; simpa using hhf
    have hM := Guard.measurableSet_mis (G := G) hf
    set a := G.rate f
    have ha01 : ∀ m, 0 ≤ a m ∧ a m ≤ 1 := mprob_mem hM
    have hX : law f ∈ stdSimplex ℝ Bool := law_mem hf hn
    have hY := law_run_mem' G.program (Guard.robust hw) hf hhf
    -- the opponent's answer
    have hlaw := Guard.law_H (G := G) hw hf hn
    rw [show (volume {u : I | cell G.own u ∈ {n | n.bodd = G.H}}).toReal = E H from
      toReal_bodd h' H] at hlaw
    set z := law (G.program.run f) H - E H
    have hz : HasSum (fun m ↦ firstAt N a m * fair g l k (b m)) z := by
      convert hlaw using 2 with m
      by_cases hm : m.bodd = W
      · have hD : G.late m = rest M' c' (m.div2 + 1) (!H) := toReal_late h' (!H) m
        have h1 : fair g l k (b m) ≤ rest M' c' (m.div2 + 1) (!H) := hbW m hm ▸ hfair _
        have h2 : 0 ≤ fair g l k (b m) := fair_nonneg hg hh hk (hbnn m) (hble m)
        have h3 : (ρ m : ℝ) * rest M' c' (m.div2 + 1) (!H) = fair g l k (b m) := by
          rcases (h2.trans h1).eq_or_lt with h4 | h4
          · rw [← h4, mul_zero]; linarith
          · rw [Set.coe_projIcc, min_eq_right ((div_le_one h4).mpr h1),
              max_eq_right (div_nonneg h2 h4.le), div_mul_cancel₀ _ h4.ne']
        rw [hD]
        exact congrArg _ h3.symm
      · have : a m = 0 := by
          have : {y | G.Mis f m y} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hm hy.1.1
          simp [a, Guard.rate, mprob, this]
        have h1 : firstAt N a m = 0 := by simp [firstAt_eq, this]
        rw [show G.N = N from rfl, h1, zero_mul, zero_mul]
    have hzB : z ≤ fair g l k (C W) := by
      refine le_of_tendsto' hz.tendsto_sum_nat fun n ↦ ?_
      have hB := fair_nonneg hg hh hk (hC.1 W) le_rfl
      calc ∑ m ∈ range n, firstAt N a m * fair g l k (b m)
          ≤ ∑ m ∈ range n, firstAt N a m * fair g l k (C W) := sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (fair_mono hg hh hk (hbnn m) (hble m) le_rfl)
              (firstAt_nonneg ha01 m)
        _ = (1 - surv N a n) * fair g l k (C W) := by rw [← sum_mul, sum_firstAt]
        _ ≤ _ := mul_le_of_le_one_left hB (by linarith [surv_nonneg (N := N) ha01 n])
    -- the mass that the deviator moves
    set F := {r | f r = some W}ᶜ
    set S := {r : Tape | cell (cells M c) (r 0) ∈ {n : ℕ | n.bodd = W}}
    have hF : MeasurableSet F := (hf _).compl
    set m := (μ (F ∩ S)).toReal
    have hS : (μ S).toReal = C W :=
      (congrArg _ (μ_preimage_zero (measurableSet_cell _ _))).trans (toReal_bodd h W)
    have hm : HasSum (fun n ↦ w n * a n) m := by
      convert hasSum_condAt hw {n : ℕ | n.bodd = W} hF using 2 with n
      by_cases hn : n.bodd = W
      · simp only [w, hn, ite_true, Set.mem_ofPred_eq]
        rcases (hw.nonneg n).eq_or_lt with h1 | h1
        · rw [← h1, zero_mul, zero_mul]
        · have h2 : {y | G.Mis f n y} = condAt (above (cells M c)) n ⁻¹' F := by
            ext y
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hn, h1⟩, h⟩⟩
          simp only [a, Guard.rate, mprob, h2]
      · simp [w, hn]
    have hmC : m ≤ C W := hS ▸ ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono Set.inter_subset_right)
    have hd : C W - law f W ≤ m := by
      have h1 : S ⊆ {r | f r = some W} ∪ F ∩ S := fun r hr ↦ by
        by_cases h : f r = some W
        · exact .inl h
        · exact .inr ⟨h, hr⟩
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        measure_ne_top _ _⟩) ((measure_mono h1).trans (measure_union_le (μ := μ) _ _))
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hS] at h2
      simp only [law]
      linarith
    have hmz : fair g l k m ≤ z := le_of_firstAt hwn ha01 hbw hblim hL₁.le (by simp [fair])
      (fun x y hx hxy hy ↦ hL x y hx hxy (hb0 ▸ hy)) hN1 hNL hm hz
    have := no_gain hg hh hk ENNReal.toReal_nonneg hmC hd hmz hzB
    rw [pay_moves U hC hE hX hY W H, h0]
    linarith
  · push Not at ht
    refine ⟨true, true, fun _ ↦ 0, 0, fun f hf hhf ↦ ?_⟩
    set G : Guard := ⟨cells M' c', cells M c, true, true, fun _ ↦ 0, 0⟩
    have hn : μ {x | f x = none} = 0 := by rw [Halts, ae_iff] at hhf; simpa using hhf
    have hX : law f ∈ stdSimplex ℝ Bool := law_mem hf hn
    have hY := law_run_mem' G.program (Guard.robust hw) hf hhf
    have hlaw := Guard.law_H (G := G) hw hf hn
    rw [show (volume {u : I | cell G.own u ∈ {n | n.bodd = G.H}}).toReal = E true from
      toReal_bodd h' true] at hlaw
    have hz : law (G.program.run f) true = E true := by
      refine sub_eq_zero.mp (hlaw.unique ?_)
      convert hasSum_zero using 2 with m
      simp [G]
    rw [eq_of_mem hY hE true hz, pay_eq_sum_left]
    refine sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (hX.1 a) ?_
    have := ht a
    rwa [pay_single_left] at this

end Side

/-! ## The equilibrium -/

section Equilibrium

open Uncorrelated (Player Game Profile Test12 Supported Binary)

lemma vec_pure (a : Bool) : vec (PMF.pure a) = Pi.single a 1 := by
  funext b
  by_cases h : b = a
  · subst h; simp [vec]
  · simp [vec, h]

lemma law_play_guard {G G' : Guard} {M M' : ℕ → ℝ} {c c' : ℕ → Bool → ℝ} (h : Sched M c)
    (h' : Sched M' c') (h₁ : G.opp = G'.own) (h₂ : G'.opp = G.own) (e : G.own = cells M c)
    (e' : G'.own = cells M' c') : law (play G.program G'.program) = avg M c := by
  funext a
  simp only [law, Guard.play_eq h₁ h₂ (e ▸ weights_cells h) (e' ▸ weights_cells h'),
    Option.some_inj]
  rw [← toReal_bodd h a]
  refine congrArg _ (Eq.trans ?_ (μ_preimage_zero (measurableSet_cell _ _)))
  rw [← e]
  rfl

/-- Two schedules that pass the test of Theorem 12 give an equilibrium, if each tempted player can
be hurt. -/
lemma equilibrium_of_sched (u : Fin 2 → Bool → Bool → ℝ) {C E : PMF Bool} {v₀ v₁ : ℝ}
    {M M' : ℕ → ℝ} {c c' : ℕ → Bool → ℝ} (s0 : Sched M c) (s1 : Sched M' c')
    (a0 : avg M c = vec C) (a1 : avg M' c' = vec E)
    (hv₀ : pay (u 0) (vec C) (vec E) = v₀) (hv₁ : pay (u 1) (vec C) (vec E) = v₁)
    (t0 : Margin (fun a b ↦ u 0 a b - v₀) M c M' c' 0)
    (t1 : Margin (fun b a ↦ u 1 a b - v₁) M' c' M c 0)
    (hurt₀ : (∃ a, v₀ < pay (u 0) (vec (PMF.pure a)) (vec E)) →
      ∃ s : PMF Bool, pay (u 0) (vec C) (vec s) < v₀)
    (hurt₁ : (∃ a, v₁ < pay (u 1) (vec C) (vec (PMF.pure a))) →
      ∃ s : PMF Bool, pay (u 1) (vec s) (vec E) < v₁) :
    ∃ P Q : Program Bool Bool, HaltsOutputIndependently P Q ∧ ProgramEquilibrium u P Q ∧
      HasLaw (play P Q) C ∧ HasLaw (play Q P) E ∧
      ∀ i, programPayoff (u i) (play P Q) (play Q P) = pay (u i) (vec C) (vec E) := by
  obtain ⟨W, H, ρ, N, hQ⟩ := exists_guard s0 s1 (U := fun a b ↦ u 0 a b - v₀)
    (by rw [a0, a1, pay_sub_const _ _ (vec_mem _) (vec_mem _), hv₀, sub_self]) t0 (by
      rw [a0, a1]
      rintro ⟨a, ha⟩
      rw [pay_sub_const _ _ (single_mem a) (vec_mem _), ← vec_pure] at ha
      obtain ⟨s, hs⟩ := hurt₀ ⟨a, sub_pos.mp ha⟩
      refine ⟨vec s, vec_mem _, ?_⟩
      rw [pay_sub_const _ _ (vec_mem _) (vec_mem _)]
      exact sub_neg.mpr hs)
  obtain ⟨W', H', ρ', N', hP⟩ := exists_guard s1 s0 (U := fun b a ↦ u 1 a b - v₁)
    (by rw [a0, a1, pay_sub_const (fun b a ↦ u 1 a b) _ (vec_mem _) (vec_mem _),
          pay_flip (u 1), hv₁, sub_self]) t1 (by
      rw [a0, a1]
      rintro ⟨a, ha⟩
      rw [pay_sub_const (fun b a ↦ u 1 a b) _ (single_mem a) (vec_mem _),
        pay_flip (u 1), ← vec_pure] at ha
      obtain ⟨s, hs⟩ := hurt₁ ⟨a, sub_pos.mp ha⟩
      refine ⟨vec s, vec_mem _, ?_⟩
      rw [pay_sub_const (fun b a ↦ u 1 a b) _ (vec_mem _) (vec_mem _), pay_flip (u 1)]
      exact sub_neg.mpr hs)
  set G₀ : Guard := ⟨cells M c, cells M' c', W', H', ρ', N'⟩
  set G₁ : Guard := ⟨cells M' c', cells M c, W, H, ρ, N⟩
  have w0 : Weights G₀.own := weights_cells s0
  have w1 : Weights G₁.own := weights_cells s1
  have l0 : law (play G₀.program G₁.program) = vec C :=
    (law_play_guard s0 s1 rfl rfl rfl rfl).trans a0
  have l1 : law (play G₁.program G₀.program) = vec E :=
    (law_play_guard s1 s0 rfl rfl rfl rfl).trans a1
  have r0 : Robust G₀.program := Guard.robust (G := G₀) w1
  have r1 : Robust G₁.program := Guard.robust (G := G₁) w0
  have hmem : ∀ {f : Tape → Option Bool}, (∀ o, MeasurableSet {r | f r = o}) → Halts f →
      law f ∈ stdSimplex ℝ Bool := fun hf hh ↦
    law_mem hf (by rw [Halts, ae_iff] at hh; simpa using hh)
  refine ⟨G₀.program, G₁.program, ⟨.of_forall fun r ↦ ?_, .of_forall fun r ↦ ?_, r0, r1⟩,
    ⟨fun X hX _ ↦ ?_, fun X hX _ ↦ ?_⟩, hasLaw_of_law l0, hasLaw_of_law l1, fun i ↦ ?_⟩
  · simp [Guard.play_eq (G := G₀) (G' := G₁) rfl rfl w0 w1]
  · simp [Guard.play_eq (G := G₁) (G' := G₀) rfl rfl w1 w0]
  · have key := hQ _ (X.measurable G₁.program) hX
    rw [pay_sub_const _ _ (hmem (X.measurable _) hX)
      (law_run_mem' _ r1 (X.measurable _) hX)] at key
    rw [programPayoff_eq, programPayoff_eq, l0, l1, hv₀]
    linarith
  · have key := hP _ (X.measurable G₀.program) hX
    rw [pay_sub_const (fun b a ↦ u 1 a b) _ (hmem (X.measurable _) hX)
      (law_run_mem' _ r0 (X.measurable _) hX)] at key
    rw [programPayoff_eq, programPayoff_eq, l0, l1, pay_flip (u 1) (vec C), hv₁]
    linarith
  · rw [programPayoff_eq, l0, l1]

/-- **The 2x2 rule, sufficiency**, against all measurable deviations. -/
theorem exists_programEquilibrium_binary (G : Game (Binary 2)) (c : Profile (Binary 2))
    (h : Test12 G c 0)
    (hurt : ∀ i, (∃ x, Uncorrelated.payoff G c i <
        Uncorrelated.payoff G (Function.update c i x) i) →
      ∃ s : Profile (Binary 2), Uncorrelated.payoff G (Function.update s i (c i)) i <
        Uncorrelated.payoff G c i) :
    ∃ P Q : Program Bool Bool,
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium (twoPlayerUtility G) P Q ∧
      HasLaw (play P Q) (c 0) ∧ HasLaw (play Q P) (c 1) ∧
      ∀ i, programPayoff (twoPlayerUtility G i) (play P Q) (play Q P) =
        Uncorrelated.payoff G c i := by
  obtain ⟨D, hD⟩ := h
  have hv : ∀ (s : Profile (Binary 2)) i, Uncorrelated.payoff G s i =
      pay (twoPlayerUtility G i) (vec (s 0)) (vec (s 1)) :=
    fun s i ↦ productPay_two G (fun j a ↦ (s j a).toReal) i
  have h₀ : (∃ a, Uncorrelated.payoff G c 0 <
      pay (twoPlayerUtility G 0) (vec (PMF.pure a)) (vec (c 1))) →
      ∃ s : PMF Bool, pay (twoPlayerUtility G 0) (vec (c 0)) (vec s) <
        Uncorrelated.payoff G c 0 := by
    rintro ⟨a, ha⟩
    obtain ⟨s, hs⟩ := hurt 0 ⟨PMF.pure a, by rw [hv (Function.update c 0 _)]; exact ha⟩
    refine ⟨s 1, ?_⟩
    rw [hv (Function.update s 0 _)] at hs
    exact hs
  have h₁ : (∃ a, Uncorrelated.payoff G c 1 <
      pay (twoPlayerUtility G 1) (vec (c 0)) (vec (PMF.pure a))) →
      ∃ s : PMF Bool, pay (twoPlayerUtility G 1) (vec s) (vec (c 1)) <
        Uncorrelated.payoff G c 1 := by
    rintro ⟨a, ha⟩
    obtain ⟨s, hs⟩ := hurt 1 ⟨PMF.pure a, by rw [hv (Function.update c 1 _)]; exact ha⟩
    refine ⟨s 0, ?_⟩
    rw [hv (Function.update s 1 _)] at hs
    exact hs
  have e₀ := (hv c 0).symm
  have e₁ := (hv c 1).symm
  have t₀ := test_zero hD
  have t₁ := test_one hD
  obtain ⟨P, Q, h1, h2, h3, h4, h5⟩ := equilibrium_of_sched (twoPlayerUtility G) (C := c 0)
    (E := c 1) (sched D 0) (sched D 1) (avg_eq D 0) (avg_eq D 1) e₀ e₁ t₀ t₁ h₀ h₁
  exact ⟨P, Q, h1, h2, h3, h4, fun i ↦ (h5 i).trans (hv c i).symm⟩

end Equilibrium

end Simulationist
