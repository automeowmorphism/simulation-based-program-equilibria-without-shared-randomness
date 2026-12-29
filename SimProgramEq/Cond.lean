module

public import SimProgramEq.Tapes

@[expose] public section

/-!
# Conditioning a tape on an interval for its first entry

Rescaling the first entry of a fresh tape into `[lo, hi)` gives a tape distributed as a fresh
tape conditioned on its first entry lying in `[lo, hi)`.
-/

open MeasureTheory Set
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

/-- `lo + (hi - lo) z`, with the endpoint `z = 1` sent to `lo`. -/
def affine (lo hi : ℝ) (z : I) : I :=
  projIcc 0 1 zero_le_one (lo + (hi - lo) * (if (z : ℝ) < 1 then (z : ℝ) else 0))

/-- `lo + (hi - lo) z` in the unit interval. -/
def affine₀ (lo hi : ℝ) (z : I) : I := projIcc 0 1 zero_le_one (lo + (hi - lo) * z)

lemma measurable_affine (lo hi : ℝ) : Measurable (affine lo hi) := by
  unfold affine
  refine continuous_projIcc.measurable.comp (measurable_const.add (measurable_const.mul ?_))
  exact Measurable.ite (measurableSet_lt measurable_subtypeVal measurable_const)
    measurable_subtypeVal measurable_const

lemma measurable_affine₀ (lo hi : ℝ) : Measurable (affine₀ lo hi) := by
  unfold affine₀; fun_prop

variable {lo hi : ℝ}

lemma coe_projIcc_of_mem {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    (projIcc 0 1 zero_le_one v : ℝ) = v := by
  rw [projIcc_of_mem _ ⟨h0, h1⟩]

lemma coe_affine (hlo : 0 ≤ lo) (hlh : lo < hi) (hhi : hi ≤ 1) (z : I) :
    (affine lo hi z : ℝ) = lo + (hi - lo) * (if (z : ℝ) < 1 then (z : ℝ) else 0) := by
  have hz0 := z.2.1
  have hz1 := z.2.2
  rw [affine]
  split_ifs
  · exact coe_projIcc_of_mem (by nlinarith) (by nlinarith)
  · exact coe_projIcc_of_mem (by linarith) (by linarith)

lemma affine_mem (hlo : 0 ≤ lo) (hlh : lo < hi) (hhi : hi ≤ 1) (z : I) :
    lo ≤ (affine lo hi z : ℝ) ∧ (affine lo hi z : ℝ) < hi := by
  rw [coe_affine hlo hlh hhi]
  split_ifs with h
  · constructor <;> nlinarith [z.2.1]
  · constructor <;> linarith

lemma map_affine (hlo : 0 ≤ lo) (hlh : lo < hi) (hhi : hi ≤ 1) :
    (volume : Measure I).map (affine lo hi) =
      (ENNReal.ofReal (hi - lo))⁻¹ •
        (volume : Measure I).restrict {u | lo ≤ (u : ℝ) ∧ (u : ℝ) < hi} := by
  have hδ : 0 < hi - lo := by linarith
  have hae : affine lo hi =ᵐ[volume] affine₀ lo hi := by
    have h1 : (volume : Measure I) {z | (z : ℝ) = 1} = 0 := by
      have : {z : I | (z : ℝ) = 1} = Icc 1 1 := by
        ext z; simp only [mem_ofPred_eq, mem_Icc]
        constructor
        · intro h; exact ⟨le_of_eq h.symm |>.trans' le_rfl |> fun _ ↦ by
            exact Subtype.coe_le_coe.mp (by rw [h]; rfl), Subtype.coe_le_coe.mp (by rw [h]; rfl)⟩
        · rintro ⟨h1, h2⟩; exact congrArg Subtype.val (le_antisymm h2 h1)
      rw [this, unitInterval.volume_Icc, sub_self, ENNReal.ofReal_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with z hz
    have hz' : (z : ℝ) < 1 := lt_of_le_of_ne z.2.2 hz
    simp only [affine, affine₀, hz', ↓reduceIte]
  rw [Measure.map_congr hae]
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (measurable_affine₀ lo hi) measurableSet_Iic, smul_apply,
    Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have hval : ∀ z : I, (affine₀ lo hi z : ℝ) = lo + (hi - lo) * z := fun z ↦ by
    rw [affine₀]
    exact coe_projIcc_of_mem (by nlinarith [z.2.1, z.2.2]) (by nlinarith [z.2.1, z.2.2])
  have key : affine₀ lo hi ⁻¹' Iic x = {z : I | lo + (hi - lo) * z ≤ x} := by
    ext z; simp only [mem_preimage, mem_Iic, mem_ofPred_eq, ← Subtype.coe_le_coe, hval]
  rw [key]
  rcases lt_or_ge (x : ℝ) lo with h1 | h1
  · have e1 : {z : I | lo + (hi - lo) * z ≤ x} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      nlinarith [z.2.1]
    have e2 : Iic x ∩ {u : I | lo ≤ (u : ℝ) ∧ (u : ℝ) < hi} = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hu, hu1, -⟩
      have : (u : ℝ) ≤ x := hu
      linarith
    rw [e1, e2, measure_empty, mul_zero]
  rcases lt_or_ge (x : ℝ) hi with h2 | h2
  · set y : I := ⟨(x - lo) / (hi - lo), div_nonneg (by linarith) hδ.le,
      (div_le_one hδ).mpr (by linarith)⟩
    have e1 : {z : I | lo + (hi - lo) * z ≤ x} = Iic y := by
      ext z; simp only [mem_ofPred_eq, mem_Iic, ← Subtype.coe_le_coe, y]
      rw [le_div_iff₀ hδ]; constructor <;> intro h <;> linarith
    set l : I := ⟨lo, hlo, by linarith⟩
    have e2 : Iic x ∩ {u : I | lo ≤ (u : ℝ) ∧ (u : ℝ) < hi} = Icc l x := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_ofPred_eq, mem_Icc, ← Subtype.coe_le_coe, l]
      constructor
      · rintro ⟨hu, hu1, -⟩; exact ⟨hu1, hu⟩
      · rintro ⟨hu1, hu⟩; exact ⟨hu, hu1, lt_of_le_of_lt hu h2⟩
    rw [e1, e2, unitInterval.volume_Iic, unitInterval.volume_Icc]
    simp only [y, l]
    rw [ENNReal.ofReal_div_of_pos hδ, div_eq_mul_inv, mul_comm]
  · have e1 : {z : I | lo + (hi - lo) * z ≤ x} = univ := by
      ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
      nlinarith [z.2.2]
    set l : I := ⟨lo, hlo, by linarith⟩
    set h' : I := ⟨hi, by linarith, hhi⟩
    have e2 : Iic x ∩ {u : I | lo ≤ (u : ℝ) ∧ (u : ℝ) < hi} = Ico l h' := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_ofPred_eq, mem_Ico, ← Subtype.coe_le_coe,
        ← Subtype.coe_lt_coe, l, h']
      constructor
      · rintro ⟨-, hu1, hu2⟩; exact ⟨hu1, hu2⟩
      · rintro ⟨hu1, hu2⟩; exact ⟨by linarith, hu1, hu2⟩
    rw [e1, e2, measure_univ, unitInterval.volume_Ico]
    simp only [l, h']
    rw [ENNReal.inv_mul_cancel (by simpa using hδ) ENNReal.ofReal_ne_top]

/-- A tape with its first entry rescaled into `[lo, hi)`. -/
def cond (lo hi : ℝ) (r : Tape) : Tape := Function.update r 0 (affine lo hi (r 0))

lemma cond_eq (lo hi : ℝ) :
    cond lo hi = headTail.symm ∘ Prod.map (affine lo hi) id ∘ headTail := by
  funext r n
  cases n with
  | zero => simp [cond, headTail]
  | succ n => simp [cond, headTail, Function.update]

lemma measurable_cond (lo hi : ℝ) : Measurable (cond lo hi) := by
  rw [cond_eq]
  exact headTail.symm.measurable.comp
    (((measurable_affine lo hi).prodMap measurable_id).comp headTail.measurable)

lemma cond_zero (lo hi : ℝ) (r : Tape) : cond lo hi r 0 = affine lo hi (r 0) := by
  simp [cond]

lemma cond_succ (lo hi : ℝ) (r : Tape) (n : ℕ) : cond lo hi r (n + 1) = r (n + 1) := by
  simp [cond, Function.update]

/-- The rescaled tape is a fresh tape conditioned on its first entry lying in `[lo, hi)`. -/
lemma map_cond (hlo : 0 ≤ lo) (hlh : lo < hi) (hhi : hi ≤ 1) :
    μ.map (cond lo hi) =
      (ENNReal.ofReal (hi - lo))⁻¹ • μ.restrict {r | lo ≤ (r 0 : ℝ) ∧ (r 0 : ℝ) < hi} := by
  have hm : Measurable (Prod.map (affine lo hi) (id : Tape → Tape)) :=
    (measurable_affine lo hi).prodMap measurable_id
  rw [cond_eq, ← Measure.map_map headTail.symm.measurable (hm.comp headTail.measurable),
    ← Measure.map_map hm headTail.measurable, measurePreserving_headTail.map_eq,
    ← Measure.map_prod_map _ _ (measurable_affine lo hi) measurable_id, Measure.map_id,
    map_affine hlo hlh hhi, Measure.prod_smul_left, Measure.map_smul,
    ← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.restrict_univ,
    ← measurePreserving_headTail.map_eq, headTail.measurableEmbedding.restrict_map,
    Measure.map_map headTail.symm.measurable headTail.measurable]
  simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  · congr 2
    ext r
    simp [headTail]
  · exact headTail.symm.measurable.aemeasurable

lemma cond_apply (hlo : 0 ≤ lo) (hlh : lo < hi) (hhi : hi ≤ 1) {E : Set Tape}
    (hE : MeasurableSet E) :
    μ (cond lo hi ⁻¹' E) =
      (ENNReal.ofReal (hi - lo))⁻¹ * μ (E ∩ {r | lo ≤ (r 0 : ℝ) ∧ (r 0 : ℝ) < hi}) := by
  rw [← Measure.map_apply (measurable_cond lo hi) hE, map_cond hlo hlh hhi, smul_apply,
    Measure.restrict_apply hE, smul_eq_mul]

end Simulationist
