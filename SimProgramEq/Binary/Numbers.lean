module

public import SimProgramEq.Binary.Bound
public import SimProgramEq.Margin.Main

@[expose] public section

/-!
# The numbers behind the 2x2 rule

If the deviator moves the mass `d` away from its action `W`, and the opponent moves the mass `z`
to its action `H`, then the payoff changes by `g d - h z + k d z`. The answer that makes this zero
is `z = g d / (h - k d)`.
-/

open Finset SimProgramEq

noncomputable section
namespace Simulationist

set_option linter.deprecated false

/-- The answer that makes the payoff zero. -/
def fair (g h k b : ℝ) : ℝ := g * b / (h - k * b)

section Fair

variable {g h k B : ℝ} (hg : 0 < g) (hh : 0 < h) (hB : 0 ≤ B) (hk : 0 < h - k * B)
include hg hh hk

omit hg in
lemma sub_pos_of_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ B) : 0 < h - k * x := by
  rcases le_total k 0 with hk' | hk'
  · nlinarith
  · nlinarith

lemma fair_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ B) : 0 ≤ fair g h k x :=
  div_nonneg (by positivity) (sub_pos_of_le hh hk h0 h1).le

/-- The slopes of `fair` are bounded above and below by positive numbers. -/
lemma fair_slope : ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ B →
    L₁ * (y - x) ≤ fair g h k y - fair g h k x ∧
      fair g h k y - fair g h k x ≤ L₂ * (y - x) := by
  set lo := min h (h - k * B)
  set hi := max h (h - k * B)
  have hlo : 0 < lo := lt_min hh hk
  have hhi : 0 < hi := hh.trans_le (le_max_left _ _)
  have hmem : ∀ x, 0 ≤ x → x ≤ B → lo ≤ h - k * x ∧ h - k * x ≤ hi := by
    intro x h0 h1
    rcases le_total k 0 with hk' | hk'
    · exact ⟨(min_le_left _ _).trans (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  refine ⟨g * h / (hi * hi), g * h / (lo * lo), by positivity, fun x y h0 hxy hy ↦ ?_⟩
  obtain ⟨x1, x2⟩ := hmem x h0 (hxy.trans hy)
  obtain ⟨y1, y2⟩ := hmem y (h0.trans hxy) hy
  have hx : 0 < h - k * x := hlo.trans_le x1
  have hy' : 0 < h - k * y := hlo.trans_le y1
  have e : fair g h k y - fair g h k x =
      g * h / ((h - k * x) * (h - k * y)) * (y - x) := by
    rw [fair, fair, div_sub_div _ _ hy'.ne' hx.ne', div_mul_eq_mul_div, mul_comm (h - k * x)]
    congr 1
    ring
  rw [e]
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
  constructor <;> refine mul_le_mul_of_nonneg_right ?_ hyx
  · exact div_le_div_of_nonneg_left (by positivity) (mul_pos hx hy')
      (mul_le_mul x2 y2 hy'.le hhi.le)
  · exact div_le_div_of_nonneg_left (by positivity) (mul_pos hlo hlo)
      (mul_le_mul x1 y1 hlo.le hx.le)

lemma fair_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ B) :
    fair g h k x ≤ fair g h k y := by
  obtain ⟨L₁, L₂, hL, h⟩ := fair_slope hg hh hk
  nlinarith [(h x y h0 hxy hy).1]

/-- An answer that is at least fair for the detected mass leaves nothing to gain. -/
lemma no_gain {m d z : ℝ} (hm0 : 0 ≤ m) (hmB : m ≤ B) (hd : d ≤ m) (hz : fair g h k m ≤ z)
    (hzB : z ≤ fair g h k B) : g * d - h * z + k * d * z ≤ 0 := by
  have hz0 : 0 ≤ z := (fair_nonneg hg hh hk hm0 hmB).trans hz
  rcases le_total 0 d with h0 | h0
  · have hp := sub_pos_of_le hh hk h0 (hd.trans hmB)
    have h1 : fair g h k d ≤ z := (fair_mono hg hh hk h0 hd hmB).trans hz
    have h2 : (h - k * d) * fair g h k d = g * d := by rw [fair]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
  · have h1 : 0 ≤ g + k * z := by
      rcases le_total 0 k with hk' | hk'
      · positivity
      · have h2 : g + k * fair g h k B = g * h / (h - k * B) := by rw [fair]; field_simp; ring
        have h3 : 0 < g * h / (h - k * B) := by positivity
        nlinarith [mul_le_mul_of_nonpos_left hzB hk']
    nlinarith

end Fair

/-! ## Payoffs for two actions each -/

section Pay

variable (U : Bool → Bool → ℝ)

lemma bool_not {X : Bool → ℝ} (hX : X ∈ stdSimplex ℝ Bool) (a : Bool) : X (!a) = 1 - X a := by
  have := hX.2
  rw [Fintype.sum_bool] at this
  cases a <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

/-- What the deviator gains per unit of mass moved away from `W`. -/
def gain (E : Bool → ℝ) (W : Bool) : ℝ := ∑ b, E b * (U (!W) b - U W b)

/-- What the deviator loses per unit of mass that the opponent moves to `H`. -/
def harm (C : Bool → ℝ) (H : Bool) : ℝ := ∑ a, C a * (U a (!H) - U a H)

/-- The interaction of both moves. -/
def cross (W H : Bool) : ℝ := U (!W) H - U W H - (U (!W) (!H) - U W (!H))

lemma pay_moves {C E X Y : Bool → ℝ} (hC : C ∈ stdSimplex ℝ Bool) (hE : E ∈ stdSimplex ℝ Bool)
    (hX : X ∈ stdSimplex ℝ Bool) (hY : Y ∈ stdSimplex ℝ Bool) (W H : Bool) :
    pay U X Y = pay U C E + gain U E W * (C W - X W) - harm U C H * (Y H - E H) +
      cross U W H * (C W - X W) * (Y H - E H) := by
  have c := bool_not hC false
  have e := bool_not hE false
  have x := bool_not hX false
  have y := bool_not hY false
  simp only [Bool.not_false] at c e x y
  cases W <;> cases H <;>
    simp only [pay, gain, harm, cross, Fintype.sum_bool, Bool.not_false, Bool.not_true, c, e, x, y]
    <;> ring

lemma single_mem (a : Bool) : (Pi.single a 1 : Bool → ℝ) ∈ stdSimplex ℝ Bool :=
  ⟨fun b ↦ by by_cases h : b = a <;> simp [h], by simp⟩

variable {U} {C E : Bool → ℝ} (hC : C ∈ stdSimplex ℝ Bool) (hE : E ∈ stdSimplex ℝ Bool)
  (h0 : pay U C E = 0)
include hC hE h0

lemma gain_pos {W : Bool} (h : 0 < pay U (Pi.single (!W) 1) E) : 0 < gain U E W := by
  have h1 := pay_moves U hC hE (single_mem (!W)) hE W true
  have h2 : (Pi.single (!W) 1 : Bool → ℝ) W = 0 := by cases W <;> simp
  rw [h0, h2, sub_self, sub_zero] at h1
  by_contra hn
  nlinarith [hC.1 W]

lemma harm_pos {H : Bool} (h : pay U C (Pi.single H 1) < 0) : 0 < harm U C H := by
  have h1 := pay_moves U hC hE hC (single_mem H) true H
  have h3 : E H ≤ 1 := by linarith [bool_not hE H, hE.1 (!H)]
  rw [h0, sub_self, Pi.single_eq_same] at h1
  by_contra hn
  nlinarith

omit hC hE h0 in
/-- If some answer hurts, some pure answer does. -/
lemma exists_hurt {s : Bool → ℝ} (hs : s ∈ stdSimplex ℝ Bool) (h : pay U C s < 0) :
    ∃ H, pay U C (Pi.single H 1) < 0 := by
  by_contra hn
  push Not at hn
  refine h.not_ge ?_
  rw [pay_eq_sum_right]
  refine sum_nonneg fun b _ ↦ mul_nonneg (hs.1 b) ?_
  have := hn b
  rwa [pay_single_right] at this

end Pay

/-! ## What Theorem 12 gives -/

section Test

variable {U : Bool → Bool → ℝ} {M M' : ℕ → ℝ} {c c' : ℕ → Bool → ℝ} (h : Sched M c)
  (h' : Sched M' c') (h0 : pay U (avg M c) (avg M' c') = 0) (hT : Margin U M c M' c' 0)
  {W H : Bool} (hg : 0 < gain U (avg M' c') W) (hh : 0 < harm U (avg M c) H)
include h h' h0 hT hg hh

lemma cross_lt : 0 < harm U (avg M c) H - cross U W H * avg M c W := by
  set C := avg M c
  set E := avg M' c'
  by_contra hn
  push Not at hn
  have hC : C ∈ stdSimplex ℝ Bool := h.avg_mem
  have hCW := hC.1 W
  have hk : 0 < cross U W H := by
    by_contra hk; push Not at hk; nlinarith
  set b := harm U C H / cross U W H
  have hb : 0 < b := div_pos hh hk
  have hbk : cross U W H * b = harm U C H := mul_div_cancel₀ _ hk.ne'
  have hbC : b ≤ C W := (div_le_iff₀ hk).mpr (by linarith)
  -- move exactly the mass `b` away from `W`
  set d : Bool → ℝ := fun a ↦ if a = W then C W - b else 1 - (C W - b)
  have hdW : d W = C W - b := if_pos rfl
  have hC1 : C W ≤ 1 := by linarith [bool_not hC W, hC.1 (!W)]
  have hd : d ∈ stdSimplex ℝ Bool := by
    refine ⟨fun a ↦ ?_, ?_⟩
    · by_cases ha : a = W <;> simp only [d, ha, ite_true, ite_false] <;> linarith
    · cases W <;> simp [d]
  obtain ⟨y, hy, hp⟩ := hT 0 d hd (gain U E W * b / 2) (by positivity)
  have hcut : cut M c 0 d = d := by funext a; simp [cut, h.zero]
  rw [hcut, pay_moves U hC h'.avg_mem hd
    (cut_mem h'.zero h'.anti h'.nonneg h'.mem _ hy) W H, h0, hdW, sub_sub_cancel, hbk] at hp
  have : 0 < gain U E W * b := by positivity
  linarith

/-- The opponent has enough mass left for the fair answer to the mass `W` from step `t` on. -/
lemma fair_le_rest (t : ℕ) : fair (gain U (avg M' c') W) (harm U (avg M c) H) (cross U W H)
    (rest M c t W) ≤ rest M' c' (t + 1) (!H) := by
  set C := avg M c
  set E := avg M' c'
  set b := rest M c t W
  have hC : C ∈ stdSimplex ℝ Bool := h.avg_mem
  have hE : E ∈ stdSimplex ℝ Bool := h'.avg_mem
  have hb0 : 0 ≤ b := h.rest_nonneg t W
  have hb1 : b ≤ C W := sub_le_self _ (sum_nonneg fun k _ ↦
    mul_nonneg (h.weight_nonneg k) ((h.mem k).1 W))
  have hp := sub_pos_of_le hh (cross_lt h h' h0 hT hg hh) hb0 hb1
  rw [fair, div_le_iff₀ hp]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hs := single_mem (!W)
  obtain ⟨y, hy, hpay⟩ := hT t _ hs ε hε
  have hX := cut_mem h.zero h.anti h.nonneg h.mem t hs
  have hY := cut_mem h'.zero h'.anti h'.nonneg h'.mem (t + 1) hy
  have e1 : C W - cut M c t (Pi.single (!W) 1) W = b := by
    have : (Pi.single (!W) 1 : Bool → ℝ) W = 0 := by cases W <;> simp
    simp only [cut, this, b, rest, C]; ring
  have e2 : cut M' c' (t + 1) y H - E H ≤ rest M' c' (t + 1) (!H) := by
    have h1 := bool_not hY H
    have h2 := bool_not hE H
    have h3 := mul_nonneg (h'.nonneg (t + 1)) (hy.1 (!H))
    have h4 : cut M' c' (t + 1) y (!H) = E (!H) - rest M' c' (t + 1) (!H) +
        M' (t + 1) * y (!H) := by simp only [cut, rest, E]; ring
    linarith
  rw [pay_moves U hC hE hX hY W H, h0, e1] at hpay
  nlinarith [mul_le_mul_of_nonneg_left e2 hp.le]

end Test

end Simulationist
