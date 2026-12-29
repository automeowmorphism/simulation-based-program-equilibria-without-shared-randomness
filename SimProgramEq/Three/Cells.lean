module

public import SimProgramEq.Three.Finite

@[expose] public section

open MeasureTheory Filter
open scoped Classical unitInterval

noncomputable section
namespace Uncorrelated

/-- The number of the dyadic interval of length 2 ^ (-n) around y. -/
def flr (n : ℕ) (y : ℝ) : ℕ := ⌊y * 2 ^ n⌋₊

lemma flr_succ (n : ℕ) (y : ℝ) : flr n y = flr (n + 1) y / 2 := by
  unfold flr
  rw [← Nat.floor_div_ofNat]
  congr 1
  rw [pow_succ]
  ring
lemma flr_mono {n k : ℕ} (h : n ≤ k) {x y : ℝ} (hxy : flr k x = flr k y) :
    flr n x = flr n y := by
  induction k, h using Nat.le_induction with
  | base => exact hxy
  | succ k _ ih => exact ih (by rw [flr_succ, flr_succ k, hxy])

/-- y lies in the interval around x of level n, but not in the one of level n + 1. -/
def Sib (x : ℝ) (n : ℕ) (y : ℝ) : Prop := flr n y = flr n x ∧ flr (n + 1) y ≠ flr (n + 1) x

lemma eventually_not_sib (x : ℝ) (F : Finset ℝ) : ∀ᶠ n in atTop, ∀ y ∈ F, ¬ Sib x n y := by
  rw [Finset.eventually_all]
  intro y _
  by_cases h : ∃ n, Sib x n y
  · obtain ⟨n, hn⟩ := h
    filter_upwards [eventually_gt_atTop n] with k hk hs
    exact hn.2 (flr_mono hk hs.1)
  · push Not at h
    exact Eventually.of_forall h

lemma eq_of_flr {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ∀ n, flr n y = flr n x) : y = x := by
  by_contra hne
  have hpos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |y - x|) (one_lt_two : (1 : ℝ) < 2)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hx1 := Nat.floor_le (mul_nonneg hx h2.le)
  have hx2 := Nat.lt_floor_add_one (x * 2 ^ n)
  have hy1 := Nat.floor_le (mul_nonneg hy h2.le)
  have hy2 := Nat.lt_floor_add_one (y * 2 ^ n)
  have := h n
  unfold flr at this
  rw [this] at hy1 hy2
  have h3 : |y - x| * 2 ^ n < 1 := by
    have h4 : |(y - x) * 2 ^ n| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    rwa [abs_mul, abs_of_pos h2] at h4
  rw [div_lt_iff₀ hpos] at hn
  linarith

lemma measurable_flr (n : ℕ) : Measurable (flr n) :=
  Nat.measurable_floor.comp (measurable_id.mul_const _)

/-- A finite nonzero measure on [0, 1) without atoms charges infinitely many siblings of the
intervals around some point. -/
lemma exists_point (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (h0 : ν ≠ 0) (hI : ∀ᵐ y ∂ν, y ∈ Set.Ico (0 : ℝ) 1) :
    ∃ x ∈ Set.Ico (0 : ℝ) 1, ∃ᶠ n in atTop, 0 < ν {y | Sib x n y} := by
  have hN : ∀ᵐ x ∂ν, ∀ n, ν {y | flr n y = flr n x} ≠ 0 := by
    rw [ae_all_iff]
    intro n
    have : ∀ᵐ x ∂ν, ∀ c : ℕ, ν {y | flr n y = c} = 0 → flr n x ≠ c := by
      rw [ae_all_iff]
      intro c
      by_cases hc : ν {y | flr n y = c} = 0
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with x hx _ using hx
      · exact Eventually.of_forall fun x h ↦ absurd h hc
    filter_upwards [this] with x hx h using hx _ h rfl
  have : (ae ν).NeBot := ae_neBot.2 h0
  obtain ⟨x, hx, hxI⟩ := (hN.and hI).exists
  refine ⟨x, hxI, frequently_atTop.2 fun N ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  refine hx N (le_antisymm ?_ zero_le)
  have hsub : ∀ᵐ y ∂ν, flr N y = flr N x → ∃ n, y ∈ {y | N ≤ n ∧ Sib x n y} ∪ {x} := by
    filter_upwards [hI] with y hy hyN
    by_cases hyx : y = x
    · exact ⟨0, .inr hyx⟩
    · have : ∃ n, flr n y ≠ flr n x := by
        by_contra hc
        push Not at hc
        exact hyx (eq_of_flr hxI.1 hy.1 hc)
      have hne := Nat.find_spec this
      have hmin := fun k ↦ Nat.find_min this (m := k)
      have hlt : N < Nat.find this := by
        by_contra hle
        exact hne (flr_mono (not_lt.1 hle) hyN)
      refine ⟨Nat.find this - 1, .inl ⟨by omega, ?_, ?_⟩⟩
      · exact not_not.1 (hmin _ (by omega))
      · rwa [Nat.sub_add_cancel (by omega)]
  have hz : ν (⋃ n, ({y | N ≤ n ∧ Sib x n y} ∪ {x})) = 0 := by
    refine measure_iUnion_null fun n ↦ measure_union_null ?_ (measure_singleton x)
    by_cases hn : N ≤ n
    · simpa [hn] using hcon n hn
    · simp [hn]
  calc ν {y | flr N y = flr N x} ≤ ν (⋃ n, ({y | N ≤ n ∧ Sib x n y} ∪ {x})) := by
        refine measure_mono_ae ?_
        filter_upwards [hsub] with y hy h
        exact Set.mem_iUnion.2 (hy h)
    _ = 0 := hz

/-- Move src to dst on the half of the interval around x of level n that does not contain x. -/
def halfEdit {X : Type} (src dst : X) (x : ℝ) (n : ℕ) : Edit X where
  start := 0
  level := n + 1
  change k a := if k / 2 = flr n x ∧ k ≠ flr (n + 1) x ∧ a = src then dst else a

lemma halfEdit_run {X : Type} (src dst : X) (x : ℝ) (n : ℕ) (r : Tape) (k : ℕ) (a : X) :
    (halfEdit src dst x n).run r k a = if Sib x n (r 0) ∧ a = src then dst else a := by
  simp only [Edit.run, halfEdit, Nat.zero_le, ite_true, Sib, flr_succ n (r 0), and_assoc]
  rfl

lemma sib_of_hits {X : Type} {src dst : X} {x : ℝ} {n : ℕ} {y : ℝ}
    (h : (halfEdit src dst x n).Hits y) : Sib x n y := by
  obtain ⟨a, ha⟩ := h
  simp only [halfEdit, ne_eq, ite_eq_right_iff, not_forall] at ha
  obtain ⟨⟨h1, h2, -⟩, -⟩ := ha
  exact ⟨(flr_succ n y).trans h1, h2⟩

end Uncorrelated

end
