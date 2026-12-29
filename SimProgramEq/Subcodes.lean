module

public import SimProgramEq.Exec
public import SimProgramEq.Sampler

@[expose] public section

/-!
# Two subcodes

A tail given by a finite table and then a geometric sequence, and inverse-CDF sampling with
finitely many constants.
-/

open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A B : Type} [Fintype A] [Fintype B]

@[simp] lemma Store.putNat_nats (s : Store) (i n : ℕ) :
    (s.putNat i n).nats = Function.update s.nats i n := rfl
@[simp] lemma Store.putNat_reals (s : Store) (i n : ℕ) : (s.putNat i n).reals = s.reals := rfl
@[simp] lemma Store.putReal_nats (s : Store) (i : ℕ) (x : ℝ) :
    (s.putReal i x).nats = s.nats := rfl
@[simp] lemma Store.putReal_reals (s : Store) (i : ℕ) (x : ℝ) :
    (s.putReal i x).reals = Function.update s.reals i x := rfl

/-! ### Tails -/

/-- A tail given by a finite table, then a geometric sequence. -/
structure TailData where
  tbl : List ℝ
  ν : ℝ
  ρ : ℝ

/-- The value of the tail at `t`. -/
def TailData.eval (d : TailData) (t : ℕ) : ℝ :=
  if h : t < d.tbl.length then d.tbl[t] else d.ν * d.ρ ^ (t - d.tbl.length)

/-- The entry `l[e - j]`, by tests on `e`. -/
def tblExpr (e : NExpr) : List ℝ → ℕ → RExpr
  | [], _ => .lit 0
  | x :: xs, j => .ite (.natEq e (.lit j)) (.lit x) (tblExpr e xs (j + 1))

lemma eval_tblExpr (e : NExpr) (s : Store) (r : Tape) : ∀ (l : List ℝ) (j : ℕ)
    (h : j ≤ e.eval s) (h' : e.eval s < j + l.length),
    (tblExpr e l j).eval s r = l[e.eval s - j]'(by omega)
  | [], j, h, h' => by simp at h'; omega
  | x :: xs, j, h, h' => by
    simp only [tblExpr, RExpr.eval, Test.holds, NExpr.eval]
    split_ifs with he
    · simp [he]
    · rw [eval_tblExpr e s r xs (j + 1) (by omega)
        (by simp only [List.length_cons] at h'; omega)]
      have : e.eval s - j = (e.eval s - (j + 1)) + 1 := by omega
      simp only [this, List.getElem_cons_succ, he, ite_false]

/-- Compute the tail at `src` into the real variable `dst`, using natural variables 8, 11. -/
def tailCode (d : TailData) (src : NExpr) (dst : ℕ) : Code A B :=
  .seq (.setNat 11 src) (.ite (.natLt (.var 11) (.lit d.tbl.length))
    (.setReal dst (tblExpr (.var 11) d.tbl 0))
    (.seq (.setReal dst (.lit d.ν)) (.seq (.setNat 8 (.lit d.tbl.length))
      (.whileDo (.natLt (.var 8) (.var 11))
        (.seq (.setReal dst (.mul (.var dst) (.lit d.ρ))) (.setNat 8 (.add (.var 8) (.lit 1))))))))

/-- The store differs from `s` at most in the natural variables 8, 11 and the real `dst`. -/
def Frame (s s' : Store) (dst : ℕ) : Prop :=
  (∀ i, i ≠ 8 → i ≠ 11 → s'.nats i = s.nats i) ∧ ∀ i, i ≠ dst → s'.reals i = s.reals i

lemma runs_power (d : TailData) (dst n : ℕ) {r : Tape} : ∀ (m : ℕ) (s : Store),
    s.nats 8 + m = n → d.tbl.length ≤ s.nats 8 → s.nats 11 = n →
    s.reals dst = d.ν * d.ρ ^ (s.nats 8 - d.tbl.length) →
    ∃ s', Runs r (.whileDo (.natLt (.var 8) (.var 11))
        (.seq (.setReal dst (.mul (.var dst) (.lit d.ρ))) (.setNat 8 (.add (.var 8) (.lit 1)))) :
          Code A B) s s' ∧
      s'.reals dst = d.ν * d.ρ ^ (n - d.tbl.length) ∧ s'.nats 11 = n ∧
      (∀ i, i ≠ 8 → s'.nats i = s.nats i) ∧ ∀ i, i ≠ dst → s'.reals i = s.reals i
  | 0, s, h8, hL, h11, hd => ⟨s, runs_while_neg (by simp [Test.holds, NExpr.eval]; omega),
      by rw [hd]; congr 2; omega, h11, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | m + 1, s, h8, hL, h11, hd => by
    set s1 := (s.putReal dst (s.reals dst * d.ρ)).putNat 8 (s.nats 8 + 1)
    have h11' : s1.nats 11 = n := by simp [s1, Function.update, h11]
    obtain ⟨s', hr, h1, h2, h3, h4⟩ := runs_power d dst n m s1
      (by simp [s1]; omega) (by simp [s1]; omega) h11'
      (by simp [s1, hd]; rw [show s.nats 8 + 1 - d.tbl.length =
        (s.nats 8 - d.tbl.length) + 1 by omega, pow_succ, mul_assoc])
    refine ⟨s', Runs.while_pos (by simp [Test.holds, NExpr.eval]; omega)
      ((runs_setReal _ _).seq (by simpa [RExpr.eval, NExpr.eval] using runs_setNat 8 _)) ?_,
      h1, h2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact hr
    · rw [h3 i hi]; simp [s1, Function.update, hi]
    · rw [h4 i hi]; simp [s1, Function.update, hi]

lemma runs_tailCode (d : TailData) (src : NExpr) (dst : ℕ) (r : Tape) (s : Store) :
    ∃ s', Runs r (tailCode d src dst : Code A B) s s' ∧
      s'.reals dst = d.eval (src.eval s) ∧ Frame s s' dst := by
  set n := src.eval s
  set s1 := s.putNat 11 n
  have h11 : s1.nats 11 = n := by simp [s1]
  by_cases hn : n < d.tbl.length
  · refine ⟨s1.putReal dst ((tblExpr (.var 11) d.tbl 0).eval s1 r),
      (runs_setNat 11 src).seq (Runs.ite_pos (by simp only [Test.holds, NExpr.eval]; exact hn)
        (runs_setReal _ _)), ?_, ?_, ?_⟩
    · simp only [Store.putReal_reals, Function.update_self]
      rw [eval_tblExpr _ _ _ _ _ (Nat.zero_le _) (by simp [NExpr.eval, h11, hn])]
      simp [NExpr.eval, h11, TailData.eval, hn]
    · intro i h8 h11'; simp [s1, Function.update, h11']
    · intro i hi; simp [s1, Function.update, hi]
  · set s3 := (s1.putReal dst d.ν).putNat 8 d.tbl.length
    obtain ⟨s', hr, h1, -, h3, h4⟩ := runs_power (A := A) (B := B) d dst n (n - d.tbl.length) s3
      (by simp [s3]; omega) (by simp [s3]) (by simp [s3, Function.update, h11])
      (by simp [s3])
    refine ⟨s', (runs_setNat 11 src).seq (Runs.ite_neg
      (by simp only [Test.holds, NExpr.eval]; exact hn)
      ((runs_setReal _ _).seq ((runs_setNat _ _).seq hr))),
      ?_, ?_, ?_⟩
    · rw [h1]; simp [TailData.eval, hn, n]
    · intro i h8 h11'; rw [h3 i h8]; simp [s3, s1, Function.update, h8, h11']
    · intro i hi; rw [h4 i hi]; simp [s3, s1, Function.update, hi]

/-! ### Sampling -/

variable {C : Type} [Fintype C] [Nonempty C]

/-- The index of the default action. -/
def dflt (C : Type) [Fintype C] [Nonempty C] : ℕ := Fintype.equivFin C (Classical.arbitrary C)

/-- Tests `u < cum w (j + 1)` for `j = m - 1, …, 0`, the last success setting `dst := j`. -/
def sampChain (w : C → ℝ) (dst : ℕ) : ℕ → Code A B
  | 0 => .skip
  | m + 1 => .seq (.ite (.realLt (.var 4) (.lit (cum w (m + 1)))) (.setNat dst (.lit m)) .skip)
      (sampChain w dst m)

/-- Sample from `w` at the tape entry `e` into the natural variable `dst`. -/
def sampCode (w : C → ℝ) (e : NExpr) (dst : ℕ) : Code A B :=
  .seq (.setReal 4 (.read e))
    (.seq (.setNat dst (.lit (dflt C))) (sampChain w dst (Fintype.card C)))

/-- What `sampChain` leaves in `dst`, starting from `d`. -/
def chainVal (w : C → ℝ) (u : ℝ) : ℕ → ℕ → ℕ
  | 0, d => d
  | m + 1, d => chainVal w u m (if u < cum w (m + 1) then m else d)

lemma runs_sampChain (w : C → ℝ) (dst : ℕ) (r : Tape) : ∀ (m : ℕ) (s : Store),
    ∃ s', Runs r (sampChain w dst m : Code A B) s s' ∧
      s'.nats dst = chainVal w (s.reals 4) m (s.nats dst) ∧ s'.reals = s.reals ∧
      ∀ i, i ≠ dst → s'.nats i = s.nats i
  | 0, s => ⟨s, runs_skip, rfl, rfl, fun _ _ ↦ rfl⟩
  | m + 1, s => by
    set s1 := if s.reals 4 < cum w (m + 1) then s.putNat dst m else s
    obtain ⟨s', hr, h1, h2, h3⟩ := runs_sampChain w dst r m s1
    have hs1 : s1.reals = s.reals := by simp only [s1]; split_ifs <;> rfl
    refine ⟨s', (Runs.ite ?_).seq hr, ?_, ?_, fun i hi ↦ ?_⟩
    · by_cases hu : s.reals 4 < cum w (m + 1)
      · simp only [Test.holds, RExpr.eval, s1, hu, ↓reduceIte]
        exact runs_setNat (A := A) (B := B) _ _
      · simp only [Test.holds, RExpr.eval, s1, hu, ↓reduceIte]
        exact runs_skip
    · rw [h1, hs1, chainVal]; congr 1; simp only [s1]; split_ifs <;> simp
    · rw [h2, hs1]
    · rw [h3 i hi]; simp only [s1]; split_ifs <;> simp [Function.update, hi]

omit [Nonempty C] in
lemma chainVal_none (w : C → ℝ) (u : ℝ) {k : ℕ} (hmin : ∀ j < k, ¬ u < cum w (j + 1)) :
    ∀ m d, m ≤ k → chainVal w u m d = d
  | 0, _, _ => rfl
  | m + 1, d, h => by
    rw [chainVal, if_neg (hmin m (by omega))]
    exact chainVal_none w u hmin m d (by omega)

omit [Nonempty C] in
lemma chainVal_eq (w : C → ℝ) (u : ℝ) {j₀ : ℕ} (hmin : ∀ j < j₀, ¬ u < cum w (j + 1))
    (hj : u < cum w (j₀ + 1)) : ∀ m d, j₀ < m → chainVal w u m d = j₀
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, d, h => by
    rw [chainVal]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact chainVal_eq w u hmin hj m _ h
    · rw [if_pos hj]
      exact chainVal_none w u hmin _ _ le_rfl

lemma chainVal_samp {w : C → ℝ} (hw : w ∈ stdSimplex ℝ C) (u : I) :
    chainVal w u (Fintype.card C) (dflt C) = Fintype.equivFin C (samp w u) := by
  by_cases hp : ∃ a, u ∈ piece w a
  · obtain ⟨a, ha⟩ := hp
    have hs : samp w u = a := (samp_eq_iff_of_mem hw ha a).mpr rfl
    rw [hs]
    refine chainVal_eq w u (fun j hj hlt ↦ ?_) ha.2 _ _ (Fintype.equivFin C a).2
    have := cum_mono hw (show j + 1 ≤ Fintype.equivFin C a by omega)
    linarith [ha.1]
  · have hs : samp w u = Classical.arbitrary C := by rw [samp, dif_neg hp]
    rw [hs]
    refine chainVal_none w u (k := Fintype.card C) (fun j hj hlt ↦ hp ?_) _ _ le_rfl
    have hex : ∃ j, j < Fintype.card C ∧ (u : ℝ) < cum w (j + 1) := ⟨j, hj, hlt⟩
    set j₀ := Nat.find hex
    obtain ⟨hj₀, hlt₀⟩ := Nat.find_spec hex
    refine ⟨(Fintype.equivFin C).symm ⟨j₀, hj₀⟩, ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply]
      rcases Nat.eq_zero_or_eq_succ_pred j₀ with h0 | h0
      · rw [h0, cum_zero]; exact u.2.1
      · have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
        exact not_lt.mp fun hlt ↦ this ⟨by omega, by rwa [show j₀ - 1 + 1 = j₀ by omega]⟩
    · simpa using hlt₀

lemma runs_sampCode {w : C → ℝ} (hw : w ∈ stdSimplex ℝ C) (e : NExpr) (dst : ℕ) (r : Tape)
    (s : Store) :
    ∃ s', Runs r (sampCode w e dst : Code A B) s s' ∧
      s'.nats dst = Fintype.equivFin C (samp w (r (e.eval s))) ∧
      (∀ i, i ≠ dst → s'.nats i = s.nats i) ∧ ∀ i, i ≠ 4 → s'.reals i = s.reals i := by
  set s1 := (s.putReal 4 (r (e.eval s))).putNat dst (dflt C)
  obtain ⟨s', hr, h1, h2, h3⟩ := runs_sampChain (A := A) (B := B) w dst r (Fintype.card C) s1
  refine ⟨s', (runs_setReal _ _).seq ((runs_setNat _ _).seq hr), ?_, fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · rw [h1]
    simpa [s1, NExpr.eval] using chainVal_samp hw (r (e.eval s))
  · rw [h3 i hi]; simp [s1, Function.update, hi]
  · rw [h2]; simp [s1, Function.update, hi]

end Simulationist
