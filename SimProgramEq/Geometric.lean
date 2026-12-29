module

public import SimProgramEq.Tails

@[expose] public section

noncomputable section

namespace SimProgramEq

open Finset

set_option linter.deprecated false
set_option linter.unusedSectionVars false

section Linear

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A]
  [DecidableEq B]
  (U : A → B → ℝ) (c : A → ℝ) (e : B → ℝ)

lemma ell_add_top_nonneg (hc : c ∈ stdSimplex ℝ A) : 0 ≤ ell U c + top U := by
  obtain ⟨b⟩ := ‹Nonempty B›
  have h1 : -∑ a, c a * U a b ≤ ell U c :=
    Finset.le_sup' (fun b ↦ -∑ a, c a * U a b) (Finset.mem_univ b)
  have h2 : ∑ a, c a * U a b ≤ top U := by
    calc ∑ a, c a * U a b ≤ ∑ a, c a * top U := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun ab : A × B ↦ U ab.1 ab.2) (Finset.mem_univ (a, b)))
            (hc.1 a)
      _ = top U := by rw [← Finset.sum_mul, hc.2, one_mul]
  linarith

/-- A pure action that takes `ell U c` from `c`. -/
lemma exists_best_punishment : ∃ b, pay U c (Pi.single b 1) = -ell U c := by
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b ↦ -∑ a, c a * U a b)
  exact ⟨b, by rw [pay_single_right, ell, hb, neg_neg]⟩

lemma pay_single_le_top {d : A → ℝ} (hd : d ∈ stdSimplex ℝ A) (b : B) :
    pay U d (Pi.single b 1) ≤ top U := by
  rw [pay_single_right]
  calc ∑ a, d a * U a b ≤ ∑ a, d a * top U := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun ab : A × B ↦ U ab.1 ab.2) (Finset.mem_univ (a, b))) (hd.1 a)
    _ = top U := by rw [← Finset.sum_mul, hd.2, one_mul]

/-- Small deviations met by the best pure punishment with probability at least `σ p` lose
at a linear rate. -/
lemma pay_le_linear (hc : c ∈ stdSimplex ℝ A) (h0 : pay U c e = 0) {b : B}
    (hb : pay U c (Pi.single b 1) = -ell U c) {p q σ P : ℝ} (hp0 : 0 ≤ p) (hpP : p ≤ P)
    (hσ : 0 ≤ σ) (hq : σ * p ≤ q) (hq1 : q ≤ 1) (hPL : P * (ell U c + top U) ≤ ell U c)
    {d : A → ℝ} (hd : d ∈ stdSimplex ℝ A) :
    pay U (mix p c d) (mix q e (Pi.single b 1)) ≤
      p * (gain U e - σ * ell U c + σ * P * (ell U c + top U)) := by
  have hG := pay_le_gain U e hd
  have hG0 := gain_nonneg U c e hc h0
  have hT := pay_single_le_top U hd b
  have hLT := ell_add_top_nonneg U c hc
  have hq0 : 0 ≤ q := (mul_nonneg hσ hp0).trans hq
  rw [pay_mix_right, pay_mix_left, pay_mix_left, h0, hb]
  set L := ell U c
  set T := top U
  set G := gain U e
  have hX : 0 ≤ L - p * (L + T) := by
    have := mul_le_mul_of_nonneg_right hpP hLT
    linarith
  have h1 : (1 - q) * ((1 - p) * 0 + p * pay U d e) ≤ p * G := by
    have e1 : p * pay U d e ≤ p * G := mul_le_mul_of_nonneg_left hG hp0
    have e2 : (1 - q) * (p * pay U d e) ≤ (1 - q) * (p * G) :=
      mul_le_mul_of_nonneg_left e1 (by linarith)
    have e3 : 0 ≤ q * (p * G) := mul_nonneg hq0 (mul_nonneg hp0 hG0)
    linarith
  have h2 : q * ((1 - p) * -L + p * pay U d (Pi.single b 1)) ≤ -q * (L - p * (L + T)) := by
    have e1 : p * pay U d (Pi.single b 1) ≤ p * T := mul_le_mul_of_nonneg_left hT hp0
    have e2 := mul_le_mul_of_nonneg_left e1 hq0
    linarith
  have h3 : -q * (L - p * (L + T)) ≤ -(σ * p) * (L - p * (L + T)) := by nlinarith
  have h4 : p * (σ * p * (L + T)) ≤ p * (σ * P * (L + T)) := by
    apply mul_le_mul_of_nonneg_left _ hp0
    have := mul_le_mul_of_nonneg_right hpP (mul_nonneg hσ hLT)
    nlinarith
  nlinarith

end Linear

section Geom

variable {A₁ A₂ : Type*} [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂]
  [DecidableEq A₁] [DecidableEq A₂]
  {U₁ : A₁ → A₂ → ℝ} {U₂ : A₂ → A₁ → ℝ} {c₁ : A₁ → ℝ} {c₂ : A₂ → ℝ}
  (h : Normalized U₁ U₂ c₁ c₂) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
  {s₁ : A₂ → ℝ} (hs₁ : s₁ ∈ stdSimplex ℝ A₂) (hsm₁ : ∀ a, ∑ b, s₁ b * U₁ a b ≤ -m₁)
  {s₂ : A₁ → ℝ} (hs₂ : s₂ ∈ stdSimplex ℝ A₁) (hsm₂ : ∀ a, ∑ b, s₂ b * U₂ a b ≤ -m₂)
include h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂

set_option maxHeartbeats 1000000 in
/-- The tails of `exists_tails_aux`, geometric after finitely many steps, with pure
punishments from then on. -/
lemma exists_tails_geom_aux :
    ∃ (Λ₁ Λ₂ : ℕ → ℝ) (B₁ : ℕ → A₁ → ℝ) (B₂ : ℕ → A₂ → ℝ) (γ₁ γ₂ : ℝ),
    0 < γ₁ ∧ 0 < γ₂ ∧ Λ₁ 0 = 1 ∧ Λ₂ 0 = 1 ∧ StrictAnti Λ₁ ∧ StrictAnti Λ₂ ∧
    (∀ t, 0 < Λ₁ t) ∧ (∀ t, 0 < Λ₂ t) ∧
    Filter.Tendsto Λ₁ Filter.atTop (nhds 0) ∧ Filter.Tendsto Λ₂ Filter.atTop (nhds 0) ∧
    (∀ t, B₁ t ∈ stdSimplex ℝ A₁) ∧ (∀ t, B₂ t ∈ stdSimplex ℝ A₂) ∧
    (∀ t, ∀ d ∈ stdSimplex ℝ A₁,
      pay U₁ (mix (Λ₁ t) c₁ d) (mix (Λ₂ (t + 1)) c₂ (B₂ t)) ≤ -γ₁ * Λ₁ t) ∧
    (∀ t, ∀ d ∈ stdSimplex ℝ A₂,
      pay U₂ (mix (Λ₂ t) c₂ d) (mix (Λ₁ (t + 1)) c₁ (B₁ t)) ≤ -γ₂ * Λ₂ t) ∧
    ∃ (ρ ν : ℝ) (S : ℕ) (b₁ : A₁) (b₂ : A₂), (∀ t, Λ₁ t = ρ ^ t) ∧
      ∀ t, S < t → Λ₂ (t + 1) = ν * ρ ^ t ∧ B₂ t = Pi.single b₂ 1 ∧
        B₁ (t + 1) = Pi.single b₁ 1 := by
  set Q₁ := Q U₁ c₁ c₂ m₁
  set Q₂ := Q U₂ c₂ c₁ m₂
  set G₁ := gain U₁ c₂
  set G₂ := gain U₂ c₁
  set L₁ := ell U₁ c₁
  set L₂ := ell U₂ c₂
  set T₁ := ell U₁ c₁ + top U₁
  set T₂ := ell U₂ c₂ + top U₂
  have hL₁ : m₁ ≤ L₁ := le_ell hs₁ hsm₁ h.mem₁
  have hL₂ : m₂ ≤ L₂ := le_ell hs₂ hsm₂ h.mem₂
  have hL₁0 : 0 < L₁ := hm₁.trans_le hL₁
  have hL₂0 : 0 < L₂ := hm₂.trans_le hL₂
  have hG₁ : 0 ≤ G₁ := gain_nonneg U₁ c₁ c₂ h.mem₁ h.zero₁
  have hG₂ : 0 ≤ G₂ := gain_nonneg U₂ c₂ c₁ h.mem₂ h.zero₂
  have hT₁ : 0 ≤ T₁ := ell_add_top_nonneg U₁ c₁ h.mem₁
  have hT₂ : 0 ≤ T₂ := ell_add_top_nonneg U₂ c₂ h.mem₂
  have hGL := gain_mul_gain_lt h hm₁ hm₂ hL₁ hL₂
  obtain ⟨P₁, hP₁, hP₁1, ε₀, hε₀, κ, hκ, A₀, hsmall⟩ :=
    small_region h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂
  obtain ⟨β, hβ, hcomp⟩ := compact_region h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂ hP₁ hP₁1
  have hr1 : G₁ * G₂ / (L₁ * L₂) < 1 := (div_lt_one (by positivity)).mpr hGL
  set θ := max (max κ β) (max (Q₂ 1) (G₁ * G₂ / (L₁ * L₂)))
  have hθ1 : θ < 1 := max_lt (max_lt hκ hβ) (max_lt (Q_lt_one U₂ c₂ c₁ hm₂ 1) hr1)
  have hθ0 : 0 ≤ θ := (Q_nonneg U₂ c₂ c₁ hm₂ 1).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  set ρ := (1 + θ) / 2
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρθ : θ < ρ ^ 2 := by simp only [ρ]; nlinarith
  have hκρ : κ < ρ ^ 2 := (le_max_left _ _ |>.trans (le_max_left _ _)).trans_lt hρθ
  have hβρ : β < ρ ^ 2 := (le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt hρθ
  have hQ₂ρ : Q₂ 1 < ρ := by
    have : Q₂ 1 ≤ θ := (le_max_left _ _).trans (le_max_right _ _)
    simp only [ρ]; linarith
  have hGρ : G₁ * G₂ < ρ ^ 2 * (L₁ * L₂) := by
    have : G₁ * G₂ / (L₁ * L₂) < ρ ^ 2 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hρθ
    rwa [div_lt_iff₀ (by positivity)] at this
  have hpow0 : ∀ t, 0 < ρ ^ t := fun t ↦ pow_pos hρ0 t
  have hpow1 : ∀ t, ρ ^ t ≤ 1 := fun t ↦ pow_le_one₀ hρ0.le hρ1.le
  have hpow_anti : ∀ t, ρ ^ (t + 1) < ρ ^ t := fun t ↦
    pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (Nat.lt_succ_self t)
  have hpow_le : ∀ {s t : ℕ}, s ≤ t → ρ ^ t ≤ ρ ^ s := fun hst ↦
    pow_le_pow_of_le_one hρ0.le hρ1.le hst
  -- the geometric ratio `ν` and the linear margins
  set x := G₁ / L₁
  have hx0 : 0 ≤ x := div_nonneg hG₁ hL₁0.le
  have hxL : x * L₁ = G₁ := by simp only [x]; field_simp
  set gap := ρ ^ 2 * L₂ - x * G₂
  have hgap : 0 < gap := by
    have e : x * G₂ * L₁ = G₁ * G₂ := by rw [← hxL]; ring
    have : x * G₂ * L₁ < ρ ^ 2 * L₂ * L₁ := by rw [e]; linarith
    have := lt_of_mul_lt_mul_right this hL₁0.le
    simp only [gap]; linarith
  set ν := x + gap / (2 * (G₂ + 1))
  have hgap' : 0 < gap / (2 * (G₂ + 1)) := by positivity
  have hν0 : 0 < ν := by simp only [ν]; linarith
  have hνL : G₁ < ν * L₁ := by
    have : x * L₁ < ν * L₁ := mul_lt_mul_of_pos_right (by simp only [ν]; linarith) hL₁0
    linarith
  have hνG : ν * G₂ < ρ ^ 2 * L₂ := by
    have e : gap / (2 * (G₂ + 1)) * G₂ < gap := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_left (show G₂ < 2 * (G₂ + 1) by linarith) hgap
      linarith
    have : ν * G₂ = x * G₂ + gap / (2 * (G₂ + 1)) * G₂ := by simp only [ν]; ring
    simp only [gap] at e
    linarith
  set σ := ρ ^ 2 / ν
  have hσ0 : 0 ≤ σ := by positivity
  have hσν : σ * ν = ρ ^ 2 := by simp only [σ]; field_simp
  have hσG : G₂ < σ * L₂ := by
    rw [show σ * L₂ = ρ ^ 2 * L₂ / ν by simp only [σ]; ring, lt_div_iff₀ hν0]
    linarith
  set γ₁' := (ν * L₁ - G₁) / 2
  set γ₂' := (σ * L₂ - G₂) / 2
  have hγ₁' : 0 < γ₁' := by simp only [γ₁']; linarith
  have hγ₂' : 0 < γ₂' := by simp only [γ₂']; linarith
  set K := ν * T₁ + T₁ + ν * T₂ + T₂ + ν + 1
  have hK : 0 < K := by positivity
  have hνT₁ : 0 ≤ ν * T₁ := mul_nonneg hν0.le hT₁
  have hνT₂ : 0 ≤ ν * T₂ := mul_nonneg hν0.le hT₂
  have hKT₁ : T₁ ≤ K := by simp only [K]; linarith
  have hKνT₁ : ν * T₁ ≤ K := by simp only [K]; linarith
  have hKT₂ : T₂ ≤ K := by simp only [K]; linarith
  have hKνT₂ : ν * T₂ ≤ K := by simp only [K]; linarith
  have hKν : ν ≤ K := by simp only [K]; linarith
  set g := min (min γ₁' γ₂') (min (min L₁ L₂) (1 / 2))
  have hg : 0 < g := lt_min (lt_min hγ₁' hγ₂') (lt_min (lt_min hL₁0 hL₂0) (by norm_num))
  set Pst := g / K
  have hPst : 0 < Pst := div_pos hg hK
  have hcoef : ∀ X, 0 ≤ X → X ≤ K → X * Pst ≤ g := fun X hX hXK ↦ by
    calc X * Pst ≤ K * Pst := mul_le_mul_of_nonneg_right hXK hPst.le
      _ = g := by simp only [Pst]; field_simp
  have hg1 : g ≤ γ₁' := (min_le_left _ _).trans (min_le_left _ _)
  have hg2 : g ≤ γ₂' := (min_le_left _ _).trans (min_le_right _ _)
  have hgL₁ : g ≤ L₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hgL₂ : g ≤ L₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hgh : g ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨S, hS⟩ := exists_pow_lt_of_lt_one hPst hρ1
  have hνS : ν * ρ ^ S ≤ 1 / 2 := by
    have := hcoef ν hν0.le hKν
    have := mul_le_mul_of_nonneg_left hS.le hν0.le
    linarith
  -- the composed thresholds at `ε = 0`
  have hat0 : ∀ s, Q₂ (Q₁ (ρ ^ s)) < ρ ^ (s + 2) := by
    intro s
    rcases le_or_gt P₁ (ρ ^ s) with hs | hs
    · calc Q₂ (Q₁ (ρ ^ s)) ≤ β * ρ ^ s := hcomp _ hs (hpow1 s)
        _ < ρ ^ 2 * ρ ^ s := mul_lt_mul_of_pos_right hβρ (hpow0 s)
        _ = ρ ^ (s + 2) := by ring
    · have := (hsmall (ρ ^ s) 0 (hpow0 s).le hs.le le_rfl hε₀.le).2
      simp only [zero_mul, add_zero] at this
      calc Q₂ (Q₁ (ρ ^ s)) ≤ κ * ρ ^ s := this
        _ < ρ ^ 2 * ρ ^ s := mul_lt_mul_of_pos_right hκρ (hpow0 s)
        _ = ρ ^ (s + 2) := by ring
  -- choose `ε`
  have ev : ∀ᶠ ε in nhds (0 : ℝ), Q₁ 1 + ε < 1 ∧
      ∀ s ∈ Finset.range (S + 1), Q₂ (Q₁ (ρ ^ s) + ε * ρ ^ s) < ρ ^ (s + 2) := by
    have e2 : ∀ᶠ ε in nhds (0 : ℝ), Q₁ 1 + ε < 1 :=
      (continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const
        (by simpa using Q_lt_one U₁ c₁ c₂ hm₁ 1)
    have e3 : ∀ᶠ ε in nhds (0 : ℝ),
        ∀ s ∈ Finset.range (S + 1), Q₂ (Q₁ (ρ ^ s) + ε * ρ ^ s) < ρ ^ (s + 2) := by
      rw [Filter.eventually_all_finset]
      intro s _
      refine ContinuousAt.eventually_lt (f := fun ε ↦ Q₂ (Q₁ (ρ ^ s) + ε * ρ ^ s))
        ?_ continuousAt_const (by simpa using hat0 s)
      exact (continuous_Q U₂ c₂ c₁ hm₂).continuousAt.comp (by fun_prop)
    exact e2.and e3
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ev
  set ε := δ / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨hε1, hεS⟩ := hball (show dist ε 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]; simp only [ε]; linarith)
  -- player 2's tail
  have hQ₁mono : ∀ {p p'}, 0 ≤ p → p ≤ p' → Q₁ p ≤ Q₁ p' := fun hp hpp ↦
    Q_mono U₁ c₁ c₂ hm₁ h.mem₁ hp hpp
  set lo : ℕ → ℝ := fun s ↦ Q₁ (ρ ^ s) + ε * ρ ^ s
  set v : ℕ → ℝ := fun s ↦ ν * ρ ^ (S + 1) + ν * (1 - ρ) * ρ ^ S * ρ ^ s
  have hlo1 : ∀ t, lo t < 1 := by
    intro t
    have := hQ₁mono (hpow0 t).le (hpow1 t)
    have : ε * ρ ^ t ≤ ε := mul_le_of_le_one_right hε.le (hpow1 t)
    simp only [lo]; linarith
  have hlo0 : ∀ t, 0 < lo t := fun t ↦
    add_pos_of_nonneg_of_pos (Q_nonneg U₁ c₁ c₂ hm₁ _) (mul_pos hε (hpow0 t))
  have hloanti : ∀ t, lo (t + 1) < lo t := by
    intro t
    have := hQ₁mono (hpow0 _).le (hpow_anti t).le
    have := mul_lt_mul_of_pos_left (hpow_anti t) hε
    simp only [lo]; linarith
  have hw : 0 < ν * (1 - ρ) * ρ ^ S := mul_pos (mul_pos hν0 (by linarith)) (hpow0 S)
  have hvanti : ∀ t, v (t + 1) < v t := fun t ↦ by
    have := mul_lt_mul_of_pos_left (hpow_anti t) hw
    simp only [v]; linarith
  have hvgt : ∀ t, ν * ρ ^ (S + 1) < v t := fun t ↦ by
    have := mul_pos hw (hpow0 t)
    simp only [v]; linarith
  have hvle : ∀ t, v t ≤ ν * ρ ^ S := fun t ↦ by
    have := mul_le_mul_of_nonneg_left (hpow1 t) hw.le
    have e : ν * ρ ^ (S + 1) + ν * (1 - ρ) * ρ ^ S * 1 = ν * ρ ^ S := by ring
    simp only [v]; linarith
  set q : ℕ → ℝ := fun t ↦ if t ≤ S then max (lo t) (v t) else ν * ρ ^ t
  have hq1 : ∀ t, q t < 1 := by
    intro t
    simp only [q]
    split_ifs with ht
    · exact max_lt (hlo1 t) (by linarith [hvle t])
    · have := mul_le_mul_of_nonneg_left (hpow_le (show S ≤ t by omega)) hν0.le
      linarith
  have hq0 : ∀ t, 0 < q t := by
    intro t
    simp only [q]
    split_ifs
    · exact lt_max_of_lt_right ((mul_pos hν0 (hpow0 _)).trans (hvgt t))
    · exact mul_pos hν0 (hpow0 t)
  have hqanti : ∀ t, q (t + 1) < q t := by
    intro t
    simp only [q]
    by_cases ht : t + 1 ≤ S
    · rw [if_pos ht, if_pos (by omega)]
      exact max_lt ((hloanti t).trans_le (le_max_left _ _))
        ((hvanti t).trans_le (le_max_right _ _))
    · rw [if_neg ht]
      by_cases ht' : t ≤ S
      · rw [if_pos ht']
        have : t = S := by omega
        subst this
        exact (hvgt t).trans_le (le_max_right _ _)
      · rw [if_neg ht']
        exact mul_lt_mul_of_pos_left (hpow_anti t) hν0
  set Λ₂ := startAtOne q
  have hΛ₂0 : Λ₂ 0 = 1 := rfl
  have hΛ₂s : ∀ t, Λ₂ (t + 1) = q t := fun t ↦ rfl
  have hanti : StrictAnti Λ₂ := by
    refine strictAnti_nat_of_succ_lt fun t ↦ ?_
    rcases t with _ | t
    · exact hq1 0
    · rw [hΛ₂s, hΛ₂s]; exact hqanti t
  have hpos : ∀ t, 0 < Λ₂ t := by
    intro t
    rcases t with _ | t
    · rw [hΛ₂0]; exact one_pos
    · rw [hΛ₂s]; exact hq0 t
  have hle1 : ∀ t, Λ₂ t ≤ 1 := fun t ↦ hΛ₂0 ▸ hanti.antitone (Nat.zero_le t)
  have hρlim : Filter.Tendsto (fun t : ℕ ↦ ρ ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  have hlim : Filter.Tendsto Λ₂ Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have := hρlim.const_mul ν
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop S] with t ht
    rw [hΛ₂s]; simp only [q, if_neg (show ¬ t ≤ S by omega)]
  -- the best pure punishments
  obtain ⟨b₂, hb₂⟩ := exists_best_punishment U₁ c₁
  obtain ⟨b₁, hb₁⟩ := exists_best_punishment U₂ c₂
  -- player 1's steps
  set γ₁ := min (m₁ * ε) γ₁'
  have hγ₁ : 0 < γ₁ := lt_min (mul_pos hm₁ hε) hγ₁'
  have hB₂ : ∀ t, ∃ y ∈ stdSimplex ℝ A₂, (∀ d ∈ stdSimplex ℝ A₁,
      pay U₁ (mix (ρ ^ t) c₁ d) (mix (Λ₂ (t + 1)) c₂ y) ≤ -γ₁ * ρ ^ t) ∧
      (S < t → y = Pi.single b₂ 1) := by
    intro t
    by_cases ht : t ≤ S
    · have hqt : Λ₂ (t + 1) = max (lo t) (v t) := by rw [hΛ₂s]; simp only [q, if_pos ht]
      have hQq : Q₁ (ρ ^ t) + ε * ρ ^ t ≤ Λ₂ (t + 1) := hqt ▸ le_max_left _ _
      obtain ⟨y, hy, hle⟩ := exists_common_punishment U₁ c₁ c₂ hm₁ hs₁ hsm₁ h.mem₁
        (hpow0 t).le (hpow1 t) (p := ρ ^ t) (q := Λ₂ (t + 1))
        (by linarith [mul_pos hε (hpow0 t)]) (hle1 _)
      refine ⟨y, hy, fun d hd ↦ (hle d hd).trans ?_, fun h' ↦ absurd h' (by omega)⟩
      have : γ₁ * ρ ^ t ≤ m₁ * ε * ρ ^ t :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hpow0 t).le
      have e := mul_le_mul_of_nonneg_left
        (show ε * ρ ^ t ≤ Λ₂ (t + 1) - Q₁ (ρ ^ t) by linarith) hm₁.le
      linarith
    · have hqt : Λ₂ (t + 1) = ν * ρ ^ t := by rw [hΛ₂s]; simp only [q, if_neg ht]
      refine ⟨Pi.single b₂ 1, single_mem_stdSimplex ℝ b₂, fun d hd ↦ ?_, fun _ ↦ rfl⟩
      have hρt : ρ ^ t ≤ Pst := (hpow_le (show S ≤ t by omega)).trans hS.le
      have hPL : Pst * T₁ ≤ L₁ := by
        have := hcoef T₁ hT₁ hKT₁; linarith
      have hle := pay_le_linear U₁ c₁ c₂ h.mem₁ h.zero₁ hb₂ (hpow0 t).le hρt hν0.le
        (q := Λ₂ (t + 1)) (by rw [hqt]) (hle1 _) hPL hd
      refine hle.trans ?_
      have h1 : ν * Pst * T₁ ≤ γ₁' := by
        have := hcoef (ν * T₁) hνT₁ hKνT₁; linarith
      have h2 : -γ₁ * ρ ^ t ≥ -γ₁' * ρ ^ t := by
        have := mul_le_mul_of_nonneg_right (min_le_right (m₁ * ε) γ₁') (hpow0 t).le
        linarith
      have h3 : gain U₁ c₂ - ν * ell U₁ c₁ + ν * Pst * (ell U₁ c₁ + top U₁) ≤ -γ₁' := by
        simp only [γ₁'] at h1 ⊢; linarith
      have := mul_le_mul_of_nonneg_left h3 (hpow0 t).le
      linarith
  -- player 2's steps
  obtain ⟨γS, hγS, hγSle⟩ := exists_pos_le_of_lt (S + 1)
    (fun s ↦ m₂ * (ρ ^ (s + 2) - Q₂ (lo s))) fun s hs ↦
      mul_pos hm₂ (by have := hεS s (Finset.mem_range.mpr hs); simp only [lo]; linarith)
  set γ₂ := min (m₂ * (ρ - Q₂ 1)) (min γS γ₂')
  have hγ₂ : 0 < γ₂ := lt_min (mul_pos hm₂ (by linarith)) (lt_min hγS hγ₂')
  have hlin₂ : ∀ s, Λ₂ (s + 1) ≤ ν * ρ ^ S → σ * Λ₂ (s + 1) ≤ ρ ^ (s + 2) →
      ∀ d ∈ stdSimplex ℝ A₂,
      pay U₂ (mix (Λ₂ (s + 1)) c₂ d) (mix (ρ ^ (s + 1 + 1)) c₁ (Pi.single b₁ 1)) ≤
        -γ₂ * Λ₂ (s + 1) := by
    intro s hp hσp d hd
    have hPL : ν * ρ ^ S * T₂ ≤ L₂ := by
      have := hcoef (ν * T₂) hνT₂ hKνT₂
      have := mul_le_mul_of_nonneg_left hS.le hνT₂
      linarith
    have hle := pay_le_linear U₂ c₂ c₁ h.mem₂ h.zero₂ hb₁ (hpos _).le hp hσ0
      (q := ρ ^ (s + 1 + 1)) hσp (hpow1 _) hPL hd
    refine hle.trans ?_
    have h1 : σ * (ν * ρ ^ S) * T₂ ≤ γ₂' := by
      rw [← mul_assoc, hσν]
      have := hcoef T₂ hT₂ hKT₂
      have e1 : ρ ^ 2 * ρ ^ S * T₂ ≤ ρ ^ S * T₂ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hpow0 S).le (hpow1 2)) hT₂
      have e2 : ρ ^ S * T₂ ≤ Pst * T₂ := mul_le_mul_of_nonneg_right hS.le hT₂
      linarith
    have h3 : gain U₂ c₁ - σ * ell U₂ c₂ + σ * (ν * ρ ^ S) * (ell U₂ c₂ + top U₂) ≤ -γ₂' := by
      simp only [γ₂'] at h1 ⊢; linarith
    have h2 : γ₂ ≤ γ₂' := (min_le_right _ _).trans (min_le_right _ _)
    have e1 := mul_le_mul_of_nonneg_left h3 (hpos (s + 1)).le
    have e2 := mul_le_mul_of_nonneg_right h2 (hpos (s + 1)).le
    linarith
  have hB₁ : ∀ t, ∃ y ∈ stdSimplex ℝ A₁, (∀ d ∈ stdSimplex ℝ A₂,
      pay U₂ (mix (Λ₂ t) c₂ d) (mix (ρ ^ (t + 1)) c₁ y) ≤ -γ₂ * Λ₂ t) ∧
      (S + 1 < t → y = Pi.single b₁ 1) := by
    intro t
    rcases t with _ | s
    · obtain ⟨y, hy, hle⟩ := exists_common_punishment U₂ c₂ c₁ hm₂ hs₂ hsm₂ h.mem₂
        zero_le_one le_rfl (p := 1) (q := ρ ^ (0 + 1)) (by rw [zero_add, pow_one]; exact hQ₂ρ.le)
        (hpow1 _)
      refine ⟨y, hy, fun d hd ↦ ?_, fun h' ↦ absurd h' (by omega)⟩
      rw [hΛ₂0]
      refine (hle d hd).trans ?_
      have : γ₂ ≤ m₂ * (ρ - Q₂ 1) := min_le_left _ _
      rw [zero_add, pow_one]; linarith
    by_cases hs : s ≤ S
    · have hqt : Λ₂ (s + 1) = max (lo s) (v s) := by rw [hΛ₂s]; simp only [q, if_pos hs]
      rcases le_total (v s) (lo s) with hvl | hlv
      · rw [max_eq_left hvl] at hqt
        have hQ : Q₂ (Λ₂ (s + 1)) ≤ ρ ^ (s + 1 + 1) := by
          rw [hqt]; exact (hεS s (Finset.mem_range.mpr (by omega))).le
        obtain ⟨y, hy, hle⟩ := exists_common_punishment U₂ c₂ c₁ hm₂ hs₂ hsm₂ h.mem₂
          (hpos _).le (hle1 _) hQ (hpow1 _)
        refine ⟨y, hy, fun d hd ↦ (hle d hd).trans ?_, fun h' ↦ absurd h' (by omega)⟩
        have e1 : γ₂ ≤ γS := (min_le_right _ _).trans (min_le_left _ _)
        have e2 : γS ≤ m₂ * (ρ ^ (s + 2) - Q₂ (lo s)) := hγSle s (by omega)
        have e3 : γ₂ * Λ₂ (s + 1) ≤ γ₂ := mul_le_of_le_one_right hγ₂.le (hle1 _)
        rw [hqt] at e3 ⊢
        linarith
      · rw [max_eq_right hlv] at hqt
        refine ⟨Pi.single b₁ 1, single_mem_stdSimplex ℝ b₁, hlin₂ s (by rw [hqt]; exact hvle s)
          ?_, fun _ ↦ rfl⟩
        rw [hqt]
        calc σ * v s ≤ σ * (ν * ρ ^ S) := mul_le_mul_of_nonneg_left (hvle s) hσ0
          _ = ρ ^ (S + 2) := by rw [← mul_assoc, hσν]; ring
          _ ≤ ρ ^ (s + 2) := hpow_le (by omega)
    · have hqt : Λ₂ (s + 1) = ν * ρ ^ s := by rw [hΛ₂s]; simp only [q, if_neg hs]
      refine ⟨Pi.single b₁ 1, single_mem_stdSimplex ℝ b₁, hlin₂ s ?_ ?_, fun _ ↦ rfl⟩
      · rw [hqt]; exact mul_le_mul_of_nonneg_left (hpow_le (by omega)) hν0.le
      · rw [hqt, ← mul_assoc, hσν]; ring_nf; exact le_rfl
  choose B₂ hB₂m hB₂le hB₂s using hB₂
  choose B₁ hB₁m hB₁le hB₁s using hB₁
  refine ⟨fun t ↦ ρ ^ t, Λ₂, B₁, B₂, γ₁, γ₂, hγ₁, hγ₂, pow_zero ρ, hΛ₂0,
    fun a b hab ↦ pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hab, hanti, hpow0, hpos, hρlim, hlim,
    hB₁m, hB₂m, hB₂le, hB₁le, ρ, ν, S, b₁, b₂, fun t ↦ rfl, fun t ht ↦ ⟨?_, hB₂s t ht,
    hB₁s (t + 1) (by omega)⟩⟩
  rw [hΛ₂s]; simp only [q, if_neg (show ¬ t ≤ S by omega)]

end Geom

variable {A₁ A₂ : Type*} [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂]
  [DecidableEq A₁] [DecidableEq A₂]
  {U₁ : A₁ → A₂ → ℝ} {U₂ : A₂ → A₁ → ℝ} {c₁ : A₁ → ℝ} {c₂ : A₂ → ℝ}

/-- **Section 5**, with finitely many constants: the tails of `exists_tails` can be taken
geometric, and the punishments pure, after finitely many steps. -/
theorem exists_tails_geom (h : Normalized U₁ U₂ c₁ c₂) :
    ∃ (Λ₁ Λ₂ : ℕ → ℝ) (B₁ : ℕ → A₁ → ℝ) (B₂ : ℕ → A₂ → ℝ) (γ₁ γ₂ : ℝ),
    0 < γ₁ ∧ 0 < γ₂ ∧ Λ₁ 0 = 1 ∧ Λ₂ 0 = 1 ∧ StrictAnti Λ₁ ∧ StrictAnti Λ₂ ∧
    (∀ t, 0 < Λ₁ t) ∧ (∀ t, 0 < Λ₂ t) ∧
    Filter.Tendsto Λ₁ Filter.atTop (nhds 0) ∧ Filter.Tendsto Λ₂ Filter.atTop (nhds 0) ∧
    (∀ t, B₁ t ∈ stdSimplex ℝ A₁) ∧ (∀ t, B₂ t ∈ stdSimplex ℝ A₂) ∧
    (∀ t, ∀ d ∈ stdSimplex ℝ A₁,
      pay U₁ (mix (Λ₁ t) c₁ d) (mix (Λ₂ (t + 1)) c₂ (B₂ t)) ≤ -γ₁ * Λ₁ t) ∧
    (∀ t, ∀ d ∈ stdSimplex ℝ A₂,
      pay U₂ (mix (Λ₂ t) c₂ d) (mix (Λ₁ (t + 1)) c₁ (B₁ t)) ≤ -γ₂ * Λ₂ t) ∧
    ∃ (ρ ν : ℝ) (S : ℕ) (b₁ : A₁) (b₂ : A₂), (∀ t, Λ₁ t = ρ ^ t) ∧
      ∀ t, S < t → Λ₂ (t + 1) = ν * ρ ^ t ∧ B₂ t = Pi.single b₂ 1 ∧
        B₁ (t + 1) = Pi.single b₁ 1 := by
  obtain ⟨s₁, hs₁, hneg₁⟩ := h.ir₁
  obtain ⟨s₂, hs₂, hneg₂⟩ := h.ir₂
  obtain ⟨m₁, hm₁, hsm₁⟩ := exists_margin hneg₁
  obtain ⟨m₂, hm₂, hsm₂⟩ := exists_margin hneg₂
  exact exists_tails_geom_aux h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂

end SimProgramEq
