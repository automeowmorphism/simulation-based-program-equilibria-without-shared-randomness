module

public import SimProgramEq.Defs

@[expose] public section

/-!
# Splitting a tape into independent parts

A tape is split into its first three entries and countably many blocks, indexed by pairs.
The parts are independent, each block distributed as a fresh tape.
-/

open MeasureTheory
open scoped Classical

noncomputable section
namespace Simulationist

section Sum

variable {α β X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- A product over a disjoint union splits into a product of two products. -/
lemma infinitePi_sum :
    ((Measure.infinitePi fun _ : α ↦ ν).prod (Measure.infinitePi fun _ : β ↦ ν)).map
      (MeasurableEquiv.sumPiEquivProdPi fun _ : α ⊕ β ↦ X).symm =
      Measure.infinitePi fun _ : α ⊕ β ↦ ν := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (MeasurableEquiv.measurable _)
    (.pi s.countable_toSet fun i hi ↦ ht i hi)]
  have hpre : (MeasurableEquiv.sumPiEquivProdPi fun _ : α ⊕ β ↦ X).symm ⁻¹' (Set.pi s t) =
      Set.pi s.toLeft (fun a ↦ t (.inl a)) ×ˢ Set.pi s.toRight (fun b ↦ t (.inr b)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
      Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · intro h
      exact ⟨fun a ha ↦ h _ ha, fun b hb ↦ h _ hb⟩
    · rintro ⟨h1, h2⟩ (a | b) hi
      · exact h1 a hi
      · exact h2 b hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun a ha ↦ ht _
      (Finset.mem_toLeft.mp ha)), Measure.infinitePi_pi _ (fun b hb ↦ ht _
      (Finset.mem_toRight.mp hb)), Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight s]

lemma infinitePi_sum' :
    (Measure.infinitePi fun _ : α ⊕ β ↦ ν).map
      (MeasurableEquiv.sumPiEquivProdPi fun _ : α ⊕ β ↦ X) =
      (Measure.infinitePi fun _ : α ↦ ν).prod (Measure.infinitePi fun _ : β ↦ ν) := by
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq, infinitePi_sum]

end Sum

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

/-- A tape as its first entry and the rest. -/
def headTail : Tape ≃ᵐ unitInterval × Tape where
  toFun r := (r 0, fun n ↦ r (n + 1))
  invFun p n := Nat.casesOn n p.1 p.2
  left_inv r := by funext n; cases n <;> rfl
  right_inv p := rfl
  measurable_toFun := by
    show Measurable fun r : Tape ↦ (r 0, fun n ↦ r (n + 1))
    fun_prop
  measurable_invFun := by
    show Measurable fun (p : unitInterval × Tape) (n : ℕ) ↦ (Nat.casesOn n p.1 p.2 : unitInterval)
    refine measurable_pi_iff.mpr fun n ↦ ?_
    cases n with
    | zero => exact measurable_fst
    | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- The first entry of a tape is independent of the rest. -/
lemma measurePreserving_headTail :
    MeasurePreserving headTail μ ((volume : Measure unitInterval).prod μ) := by
  let e : Unit ⊕ ℕ → ℕ := Sum.elim (fun _ ↦ 0) (· + 1)
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h <;> simp_all [e]
  have mp1 : MeasurePreserving (fun (r : Tape) i ↦ r (e i)) μ
      (Measure.infinitePi fun _ : Unit ⊕ ℕ ↦ (volume : Measure unitInterval)) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj he⟩
  have mp2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : Unit ⊕ ℕ ↦ unitInterval)
      _ _ := ⟨MeasurableEquiv.measurable _, infinitePi_sum' (volume : Measure unitInterval)⟩
  have mp3 : MeasurePreserving (Prod.map (fun f : Unit → unitInterval ↦ f ()) id)
      ((Measure.infinitePi fun _ : Unit ↦ (volume : Measure unitInterval)).prod μ)
      ((volume : Measure unitInterval).prod μ) :=
    (measurePreserving_eval_infinitePi _ ()).prod (MeasurePreserving.id μ)
  convert (mp3.comp mp2).comp mp1 using 1
  funext r
  rfl

/-- The parts of a tape: the first three entries, and the blocks indexed by pairs. -/
def split (r : Tape) : (Fin 3 → unitInterval) × (ℕ × ℕ → Tape) :=
  (fun i ↦ r i, fun p n ↦ r (3 + Nat.pair (Nat.pair p.1 p.2) n))

/-- The block of a tape at index `p`. -/
def block (r : Tape) (p : ℕ × ℕ) : Tape := (split r).2 p

lemma measurable_split : Measurable split := by unfold split; fun_prop

lemma measurable_block (p : ℕ × ℕ) : Measurable fun r ↦ block r p := by
  unfold block split; fun_prop

/-- The first three entries and the blocks are independent, each block a fresh tape. -/
lemma measurePreserving_split :
    MeasurePreserving split μ
      ((Measure.infinitePi fun _ : Fin 3 ↦ (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)) := by
  let e : Fin 3 ⊕ ((ℕ × ℕ) × ℕ) → ℕ :=
    Sum.elim (fun i ↦ i) (fun q ↦ 3 + Nat.pair (Nat.pair q.1.1 q.1.2) q.2)
  have he : Function.Injective e := by
    rintro (a | ⟨⟨a, b⟩, c⟩) (a' | ⟨⟨a', b'⟩, c'⟩) h
    · exact congrArg Sum.inl (Fin.ext h)
    · simp only [Sum.elim_inl, Sum.elim_inr, e] at h; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, e] at h; omega
    · simp only [Sum.elim_inr, e, Nat.add_left_cancel_iff] at h
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
      obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.mp h1
      subst h2 h3 h4; rfl
  have mp1 : MeasurePreserving (fun (r : Tape) i ↦ r (e i)) μ
      (Measure.infinitePi fun _ : Fin 3 ⊕ ((ℕ × ℕ) × ℕ) ↦ (volume : Measure unitInterval)) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj he⟩
  have mp2 := (⟨MeasurableEquiv.measurable _, infinitePi_sum' (volume : Measure unitInterval)⟩ :
    MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 3 ⊕ ((ℕ × ℕ) × ℕ) ↦ unitInterval) _ _)
  have mp3 : MeasurePreserving (Prod.map id (MeasurableEquiv.curry (ℕ × ℕ) ℕ unitInterval))
      ((Measure.infinitePi fun _ : Fin 3 ↦ (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : (ℕ × ℕ) × ℕ ↦ (volume : Measure unitInterval)))
      ((Measure.infinitePi fun _ : Fin 3 ↦ (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ ↦ μ)) :=
    (MeasurePreserving.id _).prod
      ⟨MeasurableEquiv.measurable _,
        Measure.infinitePi_map_curry (fun _ _ ↦ (volume : Measure unitInterval))⟩
  convert (mp3.comp mp2).comp mp1 using 1
  funext r
  rfl

/-- Each block of a fresh tape is a fresh tape. -/
lemma measurePreserving_block (p : ℕ × ℕ) : MeasurePreserving (fun r ↦ block r p) μ μ := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ) p).comp
    (measurePreserving_snd.comp measurePreserving_split)
  convert h using 1
  funext r
  rfl

end Simulationist
