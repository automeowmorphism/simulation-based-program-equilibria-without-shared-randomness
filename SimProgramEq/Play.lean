module

public import SimProgramEq.Defs

@[expose] public section

/-!
# Unfolding the mutual runs

`play P Q` is the least fixed point of the mutual calls: it agrees everywhere with `P` run
against `play Q P`.
-/

open MeasureTheory
open scoped Classical

noncomputable section
namespace Simulationist

variable {A B : Type}

/-- `g` agrees with `f` wherever `f` gives an answer. -/
def Extends (f g : Tape → Option A) : Prop := ∀ r a, f r = some a → g r = some a

lemma Tree.run_mono {f g : Tape → Option B} (hfg : Extends f g) :
    ∀ (T : Tree A B) {a}, T.run f = some a → T.run g = some a
  | .output a, _, h => h
  | .call r k, a, h => by
    simp only [Tree.run] at h ⊢
    obtain ⟨b, hb, hk⟩ := Option.bind_eq_some_iff.mp h
    rw [hfg r b hb, Option.bind_some]
    exact Tree.run_mono hfg (k b) hk

lemma Program.run_mono (P : Program A B) {f g : Tape → Option B} (hfg : Extends f g) :
    Extends (P.run f) (P.run g) := fun r _ h ↦ Tree.run_mono hfg (P.tree r) h

lemma approx_mono_succ (P : Program A B) (Q : Program B A) (n : ℕ) :
    Extends (approx P Q n).1 (approx P Q (n + 1)).1 ∧
      Extends (approx P Q n).2 (approx P Q (n + 1)).2 := by
  induction n with
  | zero => exact ⟨fun _ _ h ↦ by simp [approx] at h, fun _ _ h ↦ by simp [approx] at h⟩
  | succ n ih =>
    exact ⟨P.run_mono ih.2, Q.run_mono ih.1⟩

lemma approx_mono (P : Program A B) (Q : Program B A) {n m : ℕ} (hnm : n ≤ m) :
    Extends (approx P Q n).1 (approx P Q m).1 ∧ Extends (approx P Q n).2 (approx P Q m).2 := by
  induction hnm with
  | refl => exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  | step _ ih =>
    exact ⟨fun r a h ↦ (approx_mono_succ P Q _).1 r a (ih.1 r a h),
      fun r a h ↦ (approx_mono_succ P Q _).2 r a (ih.2 r a h)⟩

lemma approx_swap (P : Program A B) (Q : Program B A) (n : ℕ) :
    (approx Q P n).1 = (approx P Q n).2 ∧ (approx Q P n).2 = (approx P Q n).1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [approx, ih.1, ih.2, and_self]

lemma play_eq_some_iff (P : Program A B) (Q : Program B A) (r : Tape) (a : A) :
    play P Q r = some a ↔ ∃ n, (approx P Q n).1 r = some a := by
  constructor
  · intro h
    unfold play at h
    split_ifs at h with hex
    · exact ⟨_, h⟩
  · rintro ⟨n, hn⟩
    have hex : ∃ n, (approx P Q n).1 r ≠ none := ⟨n, by simp [hn]⟩
    unfold play
    rw [dite_eq_left hex]
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec hex)
    have h1 := (approx_mono P Q (Nat.find_min' hex (by simp [hn] : (approx P Q n).1 r ≠ none))).1
      r a' ha'
    rw [hn] at h1
    cases h1
    exact ha'

lemma approx_extends_play (P : Program A B) (Q : Program B A) (n : ℕ) :
    Extends (approx P Q n).1 (play P Q) := fun r a h ↦ (play_eq_some_iff P Q r a).mpr ⟨n, h⟩

/-- A run that succeeds against `f` succeeds against a finite stage of any monotone sequence
of answers that eventually agrees with `f` wherever `f` answers. -/
lemma Tree.exists_run_of_run {f : Tape → Option B} {g : ℕ → Tape → Option B}
    (hg : ∀ {n m}, n ≤ m → Extends (g n) (g m))
    (hf : ∀ r b, f r = some b → ∃ n, g n r = some b) :
    ∀ (T : Tree A B) {a}, T.run f = some a → ∃ n, T.run (g n) = some a
  | .output a, _, h => ⟨0, h⟩
  | .call r k, a, h => by
    simp only [Tree.run] at h ⊢
    obtain ⟨b, hb, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n₁, hn₁⟩ := hf r b hb
    obtain ⟨n₂, hn₂⟩ := Tree.exists_run_of_run hg hf (k b) hk
    refine ⟨max n₁ n₂, ?_⟩
    rw [hg (le_max_left _ _) r b hn₁, Option.bind_some]
    exact Tree.run_mono (hg (le_max_right _ _)) (k b) hn₂

/-- The mutual runs unfold: `P` against `Q` is `P` run against `Q`'s answers to `P`. -/
theorem play_unfold (P : Program A B) (Q : Program B A) :
    play P Q = P.run (play Q P) := by
  funext r
  apply Option.ext
  intro a
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (play_eq_some_iff P Q r a).mp h
    cases n with
    | zero => simp [approx] at hn
    | succ m =>
      refine P.run_mono (fun r' b hb ↦ ?_) r a hn
      have := approx_extends_play Q P m r' b
      rw [(approx_swap P Q m).1] at this
      exact this hb
  · intro h
    have hmono : ∀ {n m}, n ≤ m → Extends (approx P Q n).2 (approx P Q m).2 :=
      fun hnm ↦ (approx_mono P Q hnm).2
    obtain ⟨n, hn⟩ := Tree.exists_run_of_run hmono (fun r' b hb ↦ by
      obtain ⟨n, hn⟩ := (play_eq_some_iff Q P r' b).mp hb
      exact ⟨n, by rw [← (approx_swap P Q n).1]; exact hn⟩) (P.tree r) h
    exact (play_eq_some_iff P Q r a).mpr ⟨n + 1, hn⟩

end Simulationist
