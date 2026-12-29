module

public import SimProgramEq.PlanCode
public import SimProgramEq.Assembly

@[expose] public section

/-!
# The coded theorem

The plans of `exists_equilibrium_measurable` are described by finitely many reals, so their
programs are computed by codes.
-/

open SimProgramEq
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A B : Type} [Fintype A] [Fintype B]

lemma eval_geom (ρ : ℝ) : (⟨[], 1, ρ⟩ : TailData).eval = fun t ↦ ρ ^ t := by
  funext t; simp [TailData.eval]

lemma eval_table {Λ : ℕ → ℝ} {ρ ν : ℝ} {S : ℕ} (h : ∀ t, S < t → Λ (t + 1) = ν * ρ ^ t) :
    (⟨(List.range (S + 2)).map Λ, ν * ρ ^ (S + 1), ρ⟩ : TailData).eval = Λ := by
  funext t
  simp only [TailData.eval, List.length_map, List.length_range]
  split_ifs with ht
  · simp
  · rw [show t = (t - 1) + 1 by omega, h (t - 1) (by omega), mul_assoc, ← pow_add]
    congr 2
    omega

lemma pun_table {C : Type} {P : ℕ → C → ℝ} {w : C → ℝ} {L : ℕ} (h : ∀ t, L ≤ t → P t = w) :
    (fun t ↦ if h : t < ((List.range L).map P).length then ((List.range L).map P)[t] else w) =
      P := by
  funext t
  split_ifs with ht
  · simp
  · exact (h t (by simpa using ht)).symm

/-- **Theorem**, with codes: the programs of the measurable theorem are computed by codes. -/
theorem exists_equilibrium_coded' (u : Fin 2 → A → B → ℝ) (c : PMF A) (d : PMF B)
    (hir : StrictIR u c d) (hp : StrictParetoLimit u c d) :
    ∃ (cP : Code A B) (cQ : Code B A) (P : Program A B) (Q : Program B A),
      (∀ r, cP.Computes r (P.tree r)) ∧ (∀ r, cQ.Computes r (Q.tree r)) ∧
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium u P Q ∧
      HasLaw (play P Q) c ∧ HasLaw (play Q P) d := by
  have : Nonempty A := ⟨c.support_nonempty.some⟩
  have : Nonempty B := ⟨d.support_nonempty.some⟩
  obtain ⟨Λ₁, Λ₂, B₁, B₂, γ₁, γ₂, hγ₁, hγ₂, h10, h20, ha1, ha2, hp1, hp2, hl1, hl2, hB₁, hB₂,
    hpun₁, hpun₂, ρ, ν, S, b₁, b₂, hΛ₁, hgeo⟩ := exists_tails_geom (normalized u c d hir hp)
  set v₁ := payoff (u 0) c d
  set v₂ := payoff (u 1) c d
  set N₁ := ⌈2 * (∑ b, ∑ a, |u 1 a b - v₂|) / γ₂⌉₊
  set N₂ := ⌈2 * (∑ a, ∑ b, |u 0 a b - v₁|) / γ₁⌉₊
  let π₁ : Plan A B := ⟨Λ₁, Λ₂, fun _ ↦ vec c, fun _ ↦ vec d, B₁, N₁⟩
  let π₂ : Plan B A := ⟨Λ₂, Λ₁, fun _ ↦ vec d, fun _ ↦ vec c, B₂, N₂⟩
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
  have hΛ₁' : Λ₁ = fun t ↦ ρ ^ t := funext hΛ₁
  let T₁ : TailData := ⟨[], 1, ρ⟩
  let T₂ : TailData := ⟨(List.range (S + 2)).map Λ₂, ν * ρ ^ (S + 1), ρ⟩
  let D₁ : CodeData A B := ⟨T₁, T₂, vec c, vec d, (List.range (S + 2)).map B₁,
    Pi.single b₁ 1, N₁⟩
  let D₂ : CodeData B A := ⟨T₂, T₁, vec d, vec c, (List.range (S + 1)).map B₂,
    Pi.single b₂ 1, N₂⟩
  have f₁ : T₁.eval = Λ₁ := by rw [hΛ₁']; exact eval_geom ρ
  have f₂ : T₂.eval = Λ₂ := eval_table fun t ht ↦ (hgeo t ht).1
  have hP₁ : D₁.plan = π₁ := by
    simp only [CodeData.plan, D₁, π₁, f₁, f₂, Plan.mk.injEq, true_and, and_true]
    exact pun_table fun t ht ↦ by
      rw [show t = (t - 1) + 1 by omega]; exact (hgeo (t - 1) (by omega)).2.2
  have hP₂ : D₂.plan = π₂ := by
    simp only [CodeData.plan, D₂, π₂, f₁, f₂, Plan.mk.injEq, true_and, and_true]
    exact pun_table fun t ht ↦ (hgeo t (by omega)).2.1
  refine ⟨D₁.code, D₂.code, π₁.program h₁, π₂.program h₂, D₁.computes_of_eq hP₁ h₁,
    D₂.computes_of_eq hP₂ h₂, hh, he,
    hasLaw_of_law ((law_play₁ hm h₁ h₂).trans e₁), hasLaw_of_law ((law_play₂ hm h₁ h₂).trans e₂)⟩

end Simulationist
