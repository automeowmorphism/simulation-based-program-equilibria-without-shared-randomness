module

public import SimProgramEq.Subcodes
public import SimProgramEq.Programs

@[expose] public section

/-!
# The programs as codes

A plan whose tails and punishments are given by finitely many reals is computed by a code.

Natural variables: 0 the time `T`, 1 the call counter `i`, 2 the step `t = i / N`, 3 the
sample `k = i % N`, 5 the mismatch flag, 6 the first step with a mismatch, 7 the answer,
9 the expected answer, 10 the output; 8 and 11 are used by `tailCode`, 12 by the call.
Real variables: 0 the time entry `r 0`, 1 a tail value, 2 and 3 the bounds of the rescaled
entry, 4 the sampled entry.
-/

open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- A plan described by finitely many reals. -/
structure CodeData (A B : Type) where
  tail : TailData
  otail : TailData
  base : A → ℝ
  obase : B → ℝ
  ptbl : List (A → ℝ)
  pdef : A → ℝ
  N : ℕ

namespace CodeData

variable (D : CodeData A B)

/-- The punishment at step `t`. -/
def pun (t : ℕ) : A → ℝ := if h : t < D.ptbl.length then D.ptbl[t] else D.pdef

/-- The plan described. -/
def plan : Plan A B :=
  ⟨D.tail.eval, D.otail.eval, fun _ ↦ D.base, fun _ ↦ D.obase, D.pun, D.N⟩

@[simp] lemma plan_tail : D.plan.tail = D.tail.eval := rfl
@[simp] lemma plan_otail : D.plan.otail = D.otail.eval := rfl
@[simp] lemma plan_base : D.plan.base = fun _ ↦ D.base := rfl
@[simp] lemma plan_obase : D.plan.obase = fun _ ↦ D.obase := rfl
@[simp] lemma plan_pun : D.plan.pun = D.pun := rfl
@[simp] lemma plan_N : D.plan.N = D.N := rfl

/-- Compute the time into natural variable 0. -/
def timeCode : Code A B :=
  .seq (.setReal 0 (.read (.lit 0))) (.seq (.setNat 0 (.lit 0))
    (.ite (.realEq (.var 0) (.lit 0)) .skip
      (.seq (tailCode D.tail (.add (.var 0) (.lit 1)) 1)
        (.whileDo (.realLt (.var 0) (.var 1))
          (.seq (.setNat 0 (.add (.var 0) (.lit 1)))
            (tailCode D.tail (.add (.var 0) (.lit 1)) 1))))))

/-- Set the counters and the mismatch flag to zero. -/
def initCode : Code A B :=
  .seq (.setNat 1 (.lit 0)) (.seq (.setNat 2 (.lit 0)) (.seq (.setNat 3 (.lit 0))
    (.seq (.setNat 5 (.lit 0)) (.setNat 6 (.lit 0)))))

/-- The tape index `3 + pair (pair t k) n`, with `n` the natural variable 12. -/
def idxExpr : NExpr := .add (.lit 3) (.pair (.pair (.var 2) (.var 3)) (.var 12))

/-- The called tape: entry 0 rescaled into `[lo, hi)`, the others copied. -/
def tapeExpr : RExpr :=
  .ite (.natEq (.var 12) (.lit 0))
    (.add (.var 2) (.mul (.sub (.var 3) (.var 2))
      (.ite (.realLt (.read idxExpr) (.lit 1)) (.read idxExpr) (.lit 0))))
    (.read idxExpr)

/-- Record a first mismatch, then advance the counters. -/
def updateCode : Code A B :=
  .seq (.ite (.conj (.neg (.natEq (.var 7) (.var 9))) (.natEq (.var 5) (.lit 0)))
      (.seq (.setNat 5 (.lit 1)) (.setNat 6 (.var 2))) .skip)
    (.seq (.setNat 1 (.add (.var 1) (.lit 1))) (.seq (.setNat 3 (.add (.var 3) (.lit 1)))
      (.ite (.natEq (.var 3) (.lit D.N)) (.seq (.setNat 3 (.lit 0))
        (.setNat 2 (.add (.var 2) (.lit 1)))) .skip)))

/-- One call and its bookkeeping. -/
def bodyCode : Code A B :=
  .seq (tailCode D.otail (.add (.var 2) (.lit 1)) 2) (.seq (tailCode D.otail (.var 2) 3)
    (.seq (.call 7 12 tapeExpr) (.seq
      (sampCode D.obase (.add (.lit 3) (.pair (.pair (.var 2) (.var 3)) (.lit 1))) 9)
      D.updateCode)))

/-- The loop over all calls. -/
def loopCode : Code A B := .whileDo (.natLt (.var 1) (.mul (.var 0) (.lit D.N))) D.bodyCode

/-- Sample the punishment at the step in natural variable 6, by tests on it. -/
def punChain : List (A → ℝ) → ℕ → Code A B
  | [], _ => sampCode D.pdef (.lit 2) 10
  | w :: ws, j => .ite (.natEq (.var 6) (.lit j)) (sampCode w (.lit 2) 10) (punChain ws (j + 1))

/-- Choose the output and output it. -/
def finalCode : Code A B :=
  .seq (.ite (.natEq (.var 5) (.lit 1)) (D.punChain D.ptbl 0) (sampCode D.base (.lit 1) 10))
    (.output (.var 10))

/-- The whole code. -/
def code : Code A B := .seq D.timeCode (.seq initCode (.seq D.loopCode D.finalCode))

/-! ### The time -/

lemma runs_timeCode (hT : Tail D.tail.eval) (r : Tape) (s : Store) :
    ∃ s', Runs r (D.timeCode) s s' ∧ s'.nats 0 = timeOf D.tail.eval (r 0) := by
  set u : I := r 0
  set s1 := (s.putReal 0 (r 0)).putNat 0 0
  have hs1 : s1.reals 0 = u := by simp [s1]; rfl
  by_cases hu : (u : ℝ) = 0
  · refine ⟨s1, (runs_setReal _ _).seq ((runs_setNat _ _).seq
      (Runs.ite_pos (by simp only [Test.holds, RExpr.eval]; exact hs1.trans hu) runs_skip)), ?_⟩
    have : ¬ ∃ t, D.tail.eval (t + 1) ≤ u := fun ⟨t, ht⟩ ↦ by
      have := hT.pos (t + 1); linarith
    simp [s1, timeOf, this, u]
  have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
  set τ := timeOf D.tail.eval u
  have loop : ∀ m (s : Store), s.nats 0 + m = τ → s.reals 0 = u →
      s.reals 1 = D.tail.eval (s.nats 0 + 1) → ∃ s', Runs r (.whileDo (.realLt (.var 0) (.var 1))
        (.seq (.setNat 0 (.add (.var 0) (.lit 1))) (tailCode D.tail (.add (.var 0) (.lit 1)) 1)) :
          Code A B) s s' ∧ s'.nats 0 = τ := by
    intro m
    induction m with
    | zero =>
      intro s h0 hr0 hr1
      refine ⟨s, runs_while_neg ?_, by omega⟩
      simp only [Test.holds, RExpr.eval, hr0, hr1]
      intro hlt
      have := (le_timeOf_iff hT (Nat.succ_ne_zero _) u).mpr ⟨hu0, hlt⟩
      omega
    | succ m ih =>
      intro s h0 hr0 hr1
      have hlt : (u : ℝ) < D.tail.eval (s.nats 0 + 1) :=
        ((le_timeOf_iff hT (Nat.succ_ne_zero _) u).mp (by omega)).2
      set s2 := s.putNat 0 (s.nats 0 + 1)
      obtain ⟨s3, hr, h1, hf1, hf2⟩ := runs_tailCode (A := A) (B := B) D.tail
        (.add (.var 0) (.lit 1)) 1 r s2
      have h30 : s3.nats 0 = s.nats 0 + 1 := by rw [hf1 0 (by decide) (by decide)]; simp [s2]
      obtain ⟨s', hr', h'⟩ := ih s3 (by omega) (by rw [hf2 0 (by decide)]; simpa [s2] using hr0)
        (by rw [h1, h30]; simp [s2, NExpr.eval])
      refine ⟨s', Runs.while_pos (by simp only [Test.holds, RExpr.eval, hr0, hr1]; exact hlt)
        ((runs_setNat _ _).seq hr) hr', h'⟩
  obtain ⟨s2, hr, h1, hf1, hf2⟩ := runs_tailCode (A := A) (B := B) D.tail
    (.add (.var 0) (.lit 1)) 1 r s1
  have h20 : s2.nats 0 = 0 := by rw [hf1 0 (by decide) (by decide)]; simp [s1]
  obtain ⟨s', hr', h'⟩ := loop τ s2 (by omega) (by rw [hf2 0 (by decide)]; exact hs1)
    (by rw [h1, h20]; simp [s1, NExpr.eval])
  exact ⟨s', (runs_setReal _ _).seq ((runs_setNat _ _).seq (Runs.ite_neg
    (by simp only [Test.holds, RExpr.eval]; exact fun h ↦ hu (hs1.symm.trans h)) (hr.seq hr'))), h'⟩

/-! ### The output -/

lemma runs_punChain (r : Tape) (s : Store) : ∀ (l : List (A → ℝ)) (j : ℕ), j ≤ s.nats 6 →
    (if h : s.nats 6 - j < l.length then l[s.nats 6 - j] else D.pdef) ∈ stdSimplex ℝ A →
    ∃ s', Runs r (D.punChain l j) s s' ∧ s'.nats 10 = Fintype.equivFin A
      (samp (if h : s.nats 6 - j < l.length then l[s.nats 6 - j] else D.pdef) (r 2))
  | [], j, _, hw => by
    simp only [List.length_nil, Nat.not_lt_zero, dite_false] at hw ⊢
    obtain ⟨s', hr, h1, -⟩ := runs_sampCode (A := A) (B := B) hw (.lit 2) 10 r s
    exact ⟨s', hr, h1⟩
  | w :: ws, j, hj, hw => by
    by_cases he : s.nats 6 = j
    · have h0 : s.nats 6 - j = 0 := by omega
      simp only [h0, List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
        at hw ⊢
      obtain ⟨s', hr, h1, -⟩ := runs_sampCode (A := A) (B := B) hw (.lit 2) 10 r s
      exact ⟨s', Runs.ite_pos (by simp only [Test.holds, NExpr.eval]; exact he) hr, h1⟩
    · have hsh : s.nats 6 - j = (s.nats 6 - (j + 1)) + 1 := by omega
      have hl : ∀ n, n + 1 < (w :: ws).length ↔ n < ws.length := fun n ↦ by simp
      simp only [hsh, hl, List.getElem_cons_succ] at hw ⊢
      obtain ⟨s', hr, h1⟩ := runs_punChain r s ws (j + 1) (by omega) hw
      exact ⟨s', Runs.ite_neg (by simp only [Test.holds, NExpr.eval]; exact he) hr, h1⟩

lemma runs_pun (hD : D.plan.Good) (r : Tape) (s : Store) :
    ∃ s', Runs r (D.punChain D.ptbl 0) s s' ∧
      s'.nats 10 = Fintype.equivFin A (samp (D.pun (s.nats 6)) (r 2)) := by
  obtain ⟨s', hr, h1⟩ := runs_punChain D r s D.ptbl 0 (Nat.zero_le _)
    (by rw [Nat.sub_zero]; exact hD.pun (s.nats 6))
  refine ⟨s', hr, ?_⟩
  rw [h1]
  simp only [Nat.sub_zero]
  rfl

/-- Answer `j` differs from the opponent's baseline action at its step and sample. -/
def Bad (r : Tape) (l : List B) (j : ℕ) : Prop :=
  l[j]? ≠ some (D.plan.expected r (j / D.N) (j % D.N))

/-- The state of the loop after the first `i` answers `l`. -/
def Inv (r : Tape) (s : Store) (i : ℕ) (l : List B) : Prop :=
  l.length = i ∧ s.nats 0 = D.plan.time r ∧ s.nats 1 = i ∧ s.nats 2 = i / D.N ∧
    s.nats 3 = i % D.N ∧
    ((s.nats 5 = 0 ∧ ∀ j < i, ¬ D.Bad r l j) ∨
      (s.nats 5 = 1 ∧ ∃ j < i, D.Bad r l j ∧ (∀ j' < j, ¬ D.Bad r l j') ∧ s.nats 6 = j / D.N))

lemma div_mod_of_lt {N t k : ℕ} (hk : k < N) : (t * N + k) / N = t ∧ (t * N + k) % N = k :=
  (Nat.div_mod_unique (by omega)).mpr ⟨by ring, hk⟩

lemma mism_iff (r : Tape) (l : List B) {t k : ℕ} (hk : k < D.N) :
    l[t * D.N + k]? ≠ some (D.plan.expected r t k) ↔ D.Bad r l (t * D.N + k) := by
  rw [Bad, (div_mod_of_lt hk).1, (div_mod_of_lt hk).2]

lemma yields_final (hD : D.plan.Good) (r : Tape) (s : Store) (l : List B)
    (h : D.Inv r s (D.plan.time r * D.N) l) :
    Yields r (s, [D.finalCode]) (.output (D.plan.out r l)) := by
  obtain ⟨-, -, -, -, -, h5⟩ := h
  refine Yields.seq ?_
  rcases h5 with ⟨h5, hno⟩ | ⟨h5, j, hj, hb, hmin, h6⟩
  · have hout : D.plan.out r l = samp D.base (r 1) := by
      rw [Plan.out, dif_neg]
      · rfl
      rintro ⟨t, ht, k, hk, hm⟩
      refine hno _ ?_ ((D.mism_iff r l hk).mp hm)
      rw [plan_N] at hk hm
      calc t * D.N + k < t * D.N + D.N := by omega
        _ = (t + 1) * D.N := by ring
        _ ≤ D.plan.time r * D.N := Nat.mul_le_mul_right _ ht
    obtain ⟨s', hr, h1, -⟩ := runs_sampCode (A := A) (B := B) (w := D.base)
      (hD.base 0) (.lit 1) 10 r s
    refine Yields.of_runs (Runs.ite_neg (by simp only [Test.holds, NExpr.eval]; omega) hr) ?_
    rw [hout]
    exact yields_output (by simpa [NExpr.eval] using h1)
  · have hN : 0 < D.N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hj
    have hp : j / D.N < D.plan.time r ∧ D.plan.mism r l (j / D.N) := by
      refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj), j % D.N,
        Nat.mod_lt _ hN, ?_⟩
      rw [plan_N, D.mism_iff r l (Nat.mod_lt _ hN), Nat.div_add_mod']
      exact hb
    have hex : ∃ t, t < D.plan.time r ∧ D.plan.mism r l t := ⟨_, hp⟩
    have hfind : Nat.find hex = j / D.N := by
      rw [Nat.find_eq_iff]
      refine ⟨hp, fun n hn ⟨_, k, hk, hm⟩ ↦ ?_⟩
      rw [plan_N] at hk hm
      refine hmin _ ?_ ((D.mism_iff r l hk).mp hm)
      calc n * D.N + k < n * D.N + D.N := by omega
        _ = (n + 1) * D.N := by ring
        _ ≤ j / D.N * D.N := Nat.mul_le_mul_right _ hn
        _ ≤ j := Nat.div_mul_le_self j D.N
    have hout : D.plan.out r l = samp (D.pun (s.nats 6)) (r 2) := by
      rw [Plan.out, dif_pos hex, hfind, h6]
      rfl
    obtain ⟨s', hr, h1⟩ := D.runs_pun hD r s
    refine Yields.of_runs (Runs.ite_pos (by simp only [Test.holds, NExpr.eval]; omega) hr) ?_
    rw [hout]
    exact yields_output (by simpa [NExpr.eval] using h1)

/-! ### The loop -/

lemma succ_div_mod {N i : ℕ} (hN : 0 < N) :
    (i % N + 1 = N → (i + 1) / N = i / N + 1 ∧ (i + 1) % N = 0) ∧
    (i % N + 1 ≠ N → (i + 1) / N = i / N ∧ (i + 1) % N = i % N + 1) := by
  have h := Nat.mod_add_div i N
  have hm := Nat.mod_lt i hN
  refine ⟨fun he ↦ (Nat.div_mod_unique hN).mpr ⟨by rw [mul_add]; omega, hN⟩,
    fun hne ↦ (Nat.div_mod_unique hN).mpr ⟨by omega, by omega⟩⟩

lemma runs_updateCode (r : Tape) (s : Store) (hN : 0 < D.N) (i : ℕ) (h1 : s.nats 1 = i)
    (h2 : s.nats 2 = i / D.N) (h3 : s.nats 3 = i % D.N) :
    ∃ s', Runs r D.updateCode s s' ∧ s'.nats 0 = s.nats 0 ∧ s'.nats 1 = i + 1 ∧
      s'.nats 2 = (i + 1) / D.N ∧ s'.nats 3 = (i + 1) % D.N ∧
      (s.nats 7 ≠ s.nats 9 ∧ s.nats 5 = 0 → s'.nats 5 = 1 ∧ s'.nats 6 = i / D.N) ∧
      (¬ (s.nats 7 ≠ s.nats 9 ∧ s.nats 5 = 0) → s'.nats 5 = s.nats 5 ∧ s'.nats 6 = s.nats 6) := by
  set c := s.nats 7 ≠ s.nats 9 ∧ s.nats 5 = 0
  set s1 := if c then (s.putNat 5 1).putNat 6 (s.nats 2) else s
  have hr1 : Runs r (.ite (.conj (.neg (.natEq (.var 7) (.var 9))) (.natEq (.var 5) (.lit 0)))
      (.seq (.setNat 5 (.lit 1)) (.setNat 6 (.var 2))) .skip : Code A B) s s1 := by
    by_cases hc : c
    · refine Runs.ite_pos (by simp only [Test.holds, NExpr.eval]; exact hc) ?_
      simp only [s1, hc, ↓reduceIte]
      exact (runs_setNat _ _).seq (runs_setNat _ _)
    · refine Runs.ite_neg (by simp only [Test.holds, NExpr.eval]; exact hc) ?_
      simp only [s1, hc, ↓reduceIte]
      exact runs_skip
  have e1 : ∀ v, v ≠ 5 → v ≠ 6 → s1.nats v = s.nats v := fun v h5 h6 ↦ by
    simp only [s1]; split_ifs <;> simp [Function.update, h5, h6]
  set s2 := (s1.putNat 1 (s1.nats 1 + 1)).putNat 3 (s1.nats 3 + 1)
  have hk := succ_div_mod (i := i) hN
  by_cases hkN : i % D.N + 1 = D.N
  · set s3 := (s2.putNat 3 0).putNat 2 (s2.nats 2 + 1)
    refine ⟨s3, hr1.seq ((runs_setNat _ _).seq ((runs_setNat _ _).seq
      (Runs.ite_pos ?_ ((runs_setNat _ _).seq ?_)))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Test.holds, NExpr.eval, Function.update, e1, h3, hkN]
    · exact runs_setNat _ _
    · simp [s3, s2, Function.update, e1]
    · simp [s3, s2, Function.update, e1, h1]
    · simp [s3, s2, Function.update, e1, h2, (hk.1 hkN).1]
    · simp [s3, s2, Function.update, (hk.1 hkN).2]
    · intro hc; simp [s3, s2, s1, hc, Function.update, h2]
    · intro hc; simp [s3, s2, s1, hc, Function.update]
  · refine ⟨s2, hr1.seq ((runs_setNat _ _).seq ((runs_setNat _ _).seq
      (Runs.ite_neg ?_ runs_skip))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Test.holds, NExpr.eval, Function.update, e1, h3, hkN]
    · simp [s2, Function.update, e1]
    · simp [s2, Function.update, e1, h1]
    · simp [s2, Function.update, e1, h2, (hk.2 hkN).1]
    · simp [s2, Function.update, e1, h3, (hk.2 hkN).2]
    · intro hc; simp [s2, s1, hc, Function.update, h2]
    · intro hc; simp [s2, s1, hc, Function.update]

lemma bad_append_lt (r : Tape) {l : List B} {j : ℕ} (b : B) (hj : j < l.length) :
    D.Bad r (l ++ [b]) j ↔ D.Bad r l j := by
  rw [Bad, Bad, List.getElem?_append_left hj]

lemma bad_append_eq (r : Tape) (l : List B) (b : B) :
    D.Bad r (l ++ [b]) l.length ↔
      b ≠ D.plan.expected r (l.length / D.N) (l.length % D.N) := by
  simp [Bad]

lemma query_eq (r : Tape) (s : Store) {t k : ℕ} (h2 : s.nats 2 = t) (h3 : s.nats 3 = k)
    (hlo : s.reals 2 = D.otail.eval (t + 1)) (hhi : s.reals 3 = D.otail.eval t) :
    D.plan.query r t k = fun n ↦ Set.projIcc 0 1 zero_le_one (tapeExpr.eval (s.putNat 12 n) r) := by
  funext n
  simp only [Plan.query, condAt, cond, plan_otail]
  by_cases hn : n = 0
  · subst hn
    rw [Function.update_self]
    simp [tapeExpr, idxExpr, RExpr.eval, Test.holds, NExpr.eval, Function.update, h2, h3, hlo,
      hhi, affine, block, split]
  · rw [Function.update_of_ne hn]
    simp [tapeExpr, idxExpr, RExpr.eval, Test.holds, NExpr.eval, Function.update, h2, h3, hn,
      block, split]

lemma yields_loop (hD : D.plan.Good) (r : Tape) : ∀ (m i : ℕ) (l : List B) (s : Store),
    i + m = D.plan.time r * D.N → D.Inv r s i l →
    Yields r (s, D.loopCode :: [D.finalCode])
      (seqTree ((D.plan.queries r).drop i) (fun l' ↦ D.plan.out r (l ++ l')))
  | 0, i, l, s, hi, h => by
    have hiT : i = D.plan.time r * D.N := by omega
    have hdrop : (D.plan.queries r).drop i = [] :=
      List.drop_eq_nil_of_le (by rw [Plan.length_queries]; simp [hiT])
    rw [hdrop, seqTree, List.append_nil]
    refine Yields.while_neg ?_ (D.yields_final hD r s l (hiT ▸ h))
    simp only [Test.holds, NExpr.eval]
    rw [h.2.2.1, h.2.1]
    omega
  | m + 1, i, l, s, hi, h => by
    obtain ⟨hl, h0, h1, h2, h3, h5⟩ := h
    have hN : 0 < D.N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
    have hlt : i < (D.plan.queries r).length := by rw [Plan.length_queries]; simp; omega
    rw [List.drop_eq_getElem_cons hlt, seqTree]
    refine Yields.while_pos (by simp only [Test.holds, NExpr.eval]; rw [h1, h0]; omega)
      (Yields.seq ?_)
    obtain ⟨s1, hr1, hlo, hf1, hg1⟩ := runs_tailCode (A := A) (B := B) D.otail
      (.add (.var 2) (.lit 1)) 2 r s
    refine Yields.of_runs hr1 (Yields.seq ?_)
    obtain ⟨s2, hr2, hhi, hf2, hg2⟩ := runs_tailCode (A := A) (B := B) D.otail (.var 2) 3 r s1
    refine Yields.of_runs hr2 (Yields.seq ?_)
    have e : ∀ v, v ≠ 8 → v ≠ 11 → s2.nats v = s.nats v := fun v h8 h11 ↦ by
      rw [hf2 v h8 h11, hf1 v h8 h11]
    have elo : s2.reals 2 = D.otail.eval (i / D.N + 1) := by
      rw [hg2 2 (by decide), hlo]; simp [NExpr.eval, h2]
    have ehi : s2.reals 3 = D.otail.eval (i / D.N) := by
      rw [hhi]; simp [NExpr.eval, hf1 2 (by decide) (by decide), h2]
    have hq : (D.plan.queries r)[i] = D.plan.query r (i / D.N) (i % D.N) := by
      simp [Plan.queries]
    rw [hq, D.query_eq r s2 (by rw [e 2 (by decide) (by decide), h2])
      (by rw [e 3 (by decide) (by decide), h3]) elo ehi]
    refine yields_call fun b ↦ Yields.seq ?_
    set s3 := s2.putNat 7 (Fintype.equivFin B b)
    obtain ⟨s4, hr4, h9, hf4, -⟩ := runs_sampCode (A := A) (B := B) (w := D.obase)
      (hD.obase 0)
      (.add (.lit 3) (.pair (.pair (.var 2) (.var 3)) (.lit 1))) 9 r s3
    have e4 : ∀ v, v ≠ 7 → v ≠ 8 → v ≠ 9 → v ≠ 11 → s4.nats v = s.nats v :=
      fun v h7 h8 h9 h11 ↦ by rw [hf4 v h9]; simp [s3, Function.update, h7, e v h8 h11]
    have h47 : s4.nats 7 = Fintype.equivFin B b := by
      rw [hf4 7 (by decide)]; simp [s3]
    have h49 : s4.nats 9 = Fintype.equivFin B (D.plan.expected r (i / D.N) (i % D.N)) := by
      rw [h9]
      simp [NExpr.eval, s3, Function.update, e 2 (by decide) (by decide),
        e 3 (by decide) (by decide), h2, h3, Plan.expected, block, split]
    obtain ⟨s5, hr5, g0, g1, g2, g3, gpos, gneg⟩ := D.runs_updateCode r s4 hN i
      (by rw [e4 1 (by decide) (by decide) (by decide) (by decide), h1])
      (by rw [e4 2 (by decide) (by decide) (by decide) (by decide), h2])
      (by rw [e4 3 (by decide) (by decide) (by decide) (by decide), h3])
    refine Yields.of_runs hr4 (Yields.of_runs hr5 ?_)
    have hbad : D.Bad r (l ++ [b]) i ↔ s4.nats 7 ≠ s4.nats 9 := by
      rw [← hl, bad_append_eq, hl, h47, h49, Ne, Ne, Fin.val_inj,
        (Fintype.equivFin B).apply_eq_iff_eq]
    have h5' : s4.nats 5 = s.nats 5 := e4 5 (by decide) (by decide) (by decide) (by decide)
    have h6' : s4.nats 6 = s.nats 6 := e4 6 (by decide) (by decide) (by decide) (by decide)
    have hinv : D.Inv r s5 (i + 1) (l ++ [b]) := by
      refine ⟨by simp [hl], by rw [g0, e4 0 (by decide) (by decide) (by decide) (by decide), h0],
        g1, g2, g3, ?_⟩
      rcases h5 with ⟨hz, hno⟩ | ⟨ho, j, hj, hb, hmin, h6⟩
      · by_cases hc : s4.nats 7 ≠ s4.nats 9
        · obtain ⟨g5, g6⟩ := gpos ⟨hc, h5'.trans hz⟩
          refine Or.inr ⟨g5, i, by omega, hbad.mpr hc, fun j' hj' ↦ ?_, g6⟩
          rw [D.bad_append_lt r b (by omega)]; exact hno j' hj'
        · obtain ⟨g5, -⟩ := gneg fun h ↦ hc h.1
          refine Or.inl ⟨g5.trans (h5'.trans hz), fun j' hj' ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
          · rw [D.bad_append_lt r b (by omega)]; exact hno j' hj'
          · exact fun h ↦ hc (hbad.mp h)
      · obtain ⟨g5, g6⟩ := gneg fun h ↦ by omega
        refine Or.inr ⟨g5.trans (h5'.trans ho), j, by omega,
          (D.bad_append_lt r b (by omega)).mpr hb, fun j' hj' ↦ ?_, g6.trans (h6'.trans h6)⟩
        rw [D.bad_append_lt r b (by omega)]; exact hmin j' hj'
    convert yields_loop hD r m (i + 1) (l ++ [b]) s5 (by omega) hinv using 2
    all_goals first | rfl | (funext bs; simp)

/-- The code computes the plan's decision tree on every tape. -/
theorem computes (hD : D.plan.Good) (r : Tape) : D.code.Computes r (D.plan.tree r) := by
  obtain ⟨s1, hr1, h10⟩ := D.runs_timeCode hD.tail r ⟨fun _ ↦ 0, fun _ ↦ 0⟩
  set s2 := ((((s1.putNat 1 0).putNat 2 0).putNat 3 0).putNat 5 0).putNat 6 0
  have hr2 : Runs r (initCode : Code A B) s1 s2 :=
    (runs_setNat _ _).seq ((runs_setNat _ _).seq ((runs_setNat _ _).seq
      ((runs_setNat _ _).seq (runs_setNat _ _))))
  have hinv : D.Inv r s2 0 [] := by
    refine ⟨rfl, ?_, by simp [s2], by simp [s2], by simp [s2], Or.inl ⟨by simp [s2], by simp⟩⟩
    simp only [s2, Store.putNat_nats, Function.update, h10]
    rfl
  have h := D.yields_loop hD r (D.plan.time r * D.N) 0 [] s2 (by simp) hinv
  rw [List.drop_zero] at h
  exact Yields.seq (Yields.of_runs hr1 (Yields.seq (Yields.of_runs hr2 (Yields.seq h))))

lemma computes_of_eq {π : Plan A B} (hP : D.plan = π) (h : π.Good) (r : Tape) :
    D.code.Computes r ((π.program h).tree r) := by
  subst hP
  exact D.computes h r

end CodeData

end Simulationist
