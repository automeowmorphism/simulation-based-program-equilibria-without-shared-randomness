module

public import Mathlib

@[expose] public section

noncomputable section

namespace SimProgramEq

open Finset

set_option linter.deprecated false

/-- Finite minimax, in the form used for common punishments: if every mixed strategy of the
row player can be held to at most `r` by some mixed strategy of the column player, then one
mixed strategy of the column player holds every pure row strategy to at most `r`. -/
theorem exists_mixed_le_of_forall {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [Nonempty B]
    (M : A → B → ℝ) (r : ℝ)
    (h : ∀ x ∈ stdSimplex ℝ A, ∃ y ∈ stdSimplex ℝ B, ∑ a, ∑ b, x a * y b * M a b ≤ r) :
    ∃ y ∈ stdSimplex ℝ B, ∀ a, ∑ b, y b * M a b ≤ r := by
  by_contra hne
  push Not at hne
  set C : Set (A → ℝ) := (Matrix.mulVecLin (Matrix.of M)) '' stdSimplex ℝ B
  set K : Set (A → ℝ) := Set.pi Set.univ fun _ ↦ Set.Iic r
  have hCc : IsCompact C :=
    (isCompact_stdSimplex ℝ B).image (LinearMap.continuous_of_finiteDimensional _)
  have hCv : Convex ℝ C := (convex_stdSimplex ℝ B).linear_image _
  have hKc : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_Iic
  have hKv : Convex ℝ K := convex_pi fun _ _ ↦ convex_Iic r
  have hdisj : Disjoint C K := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hz
    obtain ⟨a, ha⟩ := hne y hy
    have := hz a (Set.mem_univ _)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Set.mem_Iic] at this
    exact absurd (by simpa [mul_comm] using this) (not_le.mpr ha)
  obtain ⟨f, u, v, hfC, huv, hfK⟩ := geometric_hahn_banach_compact_closed hCv hCc hKv hKc hdisj
  -- `f` is a weighted sum of coordinates
  have hf : ∀ z : A → ℝ, f z = ∑ a, z a * f (Pi.single a 1) := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (Pi.single a (z a) : A → ℝ) = z a • (Pi.single a (1 : ℝ) : A → ℝ) by
      ext i; by_cases hi : i = a <;> simp [hi], map_smul, smul_eq_mul]
  have hK0 : (fun _ ↦ r : A → ℝ) ∈ K := fun _ _ ↦ le_rfl
  have hw : ∀ a, f (Pi.single a 1) ≤ 0 := by
    intro a
    by_contra hpos
    push Not at hpos
    set t := (f (fun _ ↦ r) - v) / f (Pi.single a 1) + 1
    have ht : 0 ≤ t := by
      have := hfK _ hK0
      have : 0 ≤ (f (fun _ ↦ r) - v) / f (Pi.single a 1) := div_nonneg (by linarith) hpos.le
      linarith
    have hmem : (fun _ ↦ r) - t • Pi.single a (1 : ℝ) ∈ K := by
      intro i _
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Iic]
      have : 0 ≤ t * (Pi.single a (1 : ℝ) : A → ℝ) i := mul_nonneg ht (by
        by_cases hi : i = a <;> simp [hi])
      linarith
    have h1 := hfK _ hmem
    rw [map_sub, map_smul, smul_eq_mul] at h1
    have : t * f (Pi.single a 1) = f (fun _ ↦ r) - v + f (Pi.single a 1) := by
      simp only [t]; field_simp
    linarith
  set w : A → ℝ := fun a ↦ -f (Pi.single a 1)
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ by simp [w, hw a]
  set S := ∑ a, w a
  have hS : 0 < S := by
    rcases (Finset.sum_nonneg fun a _ ↦ hw0 a).lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    have hz : ∀ a, w a = 0 := fun a ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hw0 a).mp heq.symm a (Finset.mem_univ a)
    have hf0 : ∀ z, f z = 0 := fun z ↦ by
      rw [hf z]; exact Finset.sum_eq_zero fun a _ ↦ by
        have := hz a; simp only [w, neg_eq_zero] at this; simp [this]
    obtain ⟨b⟩ := ‹Nonempty B›
    classical
    have h1 := hfC _ ⟨_, single_mem_stdSimplex ℝ b, rfl⟩
    have h2 := hfK _ hK0
    rw [hf0] at h1 h2
    linarith
  set x : A → ℝ := fun a ↦ w a / S
  have hx : x ∈ stdSimplex ℝ A := by
    refine ⟨fun a ↦ div_nonneg (hw0 a) hS.le, ?_⟩
    simp only [x, ← Finset.sum_div, S]
    exact div_self hS.ne'
  obtain ⟨y, hy, hle⟩ := h x hx
  have h1 := hfC _ ⟨y, hy, rfl⟩
  have h2 := hfK _ hK0
  rw [hf] at h1 h2
  have e1 : ∑ a, (Matrix.mulVecLin (Matrix.of M) y) a * f (Pi.single a 1) =
      -S * ∑ a, ∑ b, x a * y b * M a b := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, x, w,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    field_simp
  have e2 : ∑ a, (fun _ ↦ r : A → ℝ) a * f (Pi.single a 1) = -S * r := by
    simp only [w, S, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [e1] at h1
  rw [e2] at h2
  nlinarith

end SimProgramEq
