import Feit.FiniteCyclicPair

/-! The outer even-order carrier used in the exceptional double covers.
The original character, its literal extension and representation are retained.
The precise field compositum is discharged by the separate arithmetic proof. -/
noncomputable section
namespace Feit.DoubleCoverOuterEvenR37
open FiniteCyclicCarrier

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal] (n : ℕ)

private theorem carrier_proper
    (hZT : Subgroup.centralizer (T : Set E) ≤ T)
    (x : E) (hx : x ∈ T) (hnoncomm : ¬ IsMulCommutative T) :
    carrier (Subgroup.centralizer (T : Set E)) x < T := by
  have hle : carrier (Subgroup.centralizer (T : Set E)) x ≤ T :=
    sup_le hZT (Subgroup.zpowers_le.mpr hx)
  refine lt_of_le_of_ne hle ?_
  intro he
  apply hnoncomm
  refine ⟨⟨fun a b => ?_⟩⟩
  apply Subtype.ext
  obtain ⟨z, i, hi⟩ := exists_zpow (Subgroup.centralizer (T : Set E)) x
    ⟨a, by rw [he]; exact a.property⟩
  obtain ⟨w, j, hj⟩ := exists_zpow (Subgroup.centralizer (T : Set E)) x
    ⟨b, by rw [he]; exact b.property⟩
  change (z : E) * x ^ i = (a : E) at hi
  change (w : E) * x ^ j = (b : E) at hj
  change (a : E) * (b : E) = (b : E) * (a : E)
  rw [← hi, ← hj]
  have hwi : Commute (x ^ i) (w : E) :=
    Subgroup.mem_centralizer_iff.mp w.property _ (T.zpow_mem hx i)
  have hzj : Commute (x ^ j) (z : E) :=
    Subgroup.mem_centralizer_iff.mp z.property _ (T.zpow_mem hx j)
  have hzw : (z : E) * w = (w : E) * z :=
    Subgroup.mem_centralizer_iff.mp w.property _ (hZT z.property)
  calc
    _ = (z : E) * w * (x ^ i * x ^ j) := hwi.mul_mul_mul_comm _ _
    _ = (w : E) * z * (x ^ j * x ^ i) := by
      rw [hzw, ← zpow_add, add_comm i j, zpow_add]
    _ = _ := (hzj.mul_mul_mul_comm _ _).symm

/-- Equal orders before and after quotienting force the original power law. -/
theorem power_compatible
    (hZT : Subgroup.centralizer (T : Set E) ≤ T)
    (rho : OrdinaryIrreducibleCharacter T) (h : E)
    (hh : orderOf h = 2 * n)
    (hq : orderOf (QuotientGroup.mk' (Subgroup.centralizer (T : Set E)) h) = 2 * n)
    (c : ℂˣ) (hc : IsPrimitiveRoot (c : ℂ) (2 * n)) :
    ∀ j : ℕ, ∀ hj : h ^ j ∈ Subgroup.centralizer (T : Set E),
      c ^ j = FiniteCyclicCentralCharacter.line T hZT rho ⟨h ^ j, hj⟩ := by
  intro j hj
  have hqj : QuotientGroup.mk' (Subgroup.centralizer (T : Set E)) h ^ j = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hj
  have hd : 2 * n ∣ j := by
    simpa only [hq] using orderOf_dvd_of_pow_eq_one hqj
  have hhj : h ^ j = 1 := orderOf_dvd_iff_pow_eq_one.mp (by simpa only [hh] using hd)
  have hcj : c ^ j = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      (hc.pow_eq_one_iff_dvd j).mpr hd
  have hsub : (⟨h ^ j, hj⟩ : Subgroup.centralizer (T : Set E)) = 1 := Subtype.ext hhj
  rw [hcj, hsub, map_one]

/-- The even-order branch keeps the same upper extension and literal carrier;
properness and matched returns follow from the supplied arithmetic compositum. -/
theorem original_outer_even
    (hZT : Subgroup.centralizer (T : Set E) ≤ T)
    (hn : 0 < n)
    (rho : OrdinaryIrreducibleCharacter T) (hrat : rho.field = ⊥)
    (hnoncomm : ¬ IsMulCommutative T)
    (X : CharacterExtensions T (Irr.ofOrdinary rho))
    {r : ℕ} (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
    (hR : ∀ e : E, (R.character e : ℂ) = X e)
    (h : E) (hh : orderOf h = 2 * n)
    (hq : orderOf (QuotientGroup.mk' (Subgroup.centralizer (T : Set E)) h) = 2 * n)
    (hindex : Nat.card (E ⧸ T) = 2) (hout : h ∉ T)
    (c : ℂˣ) (hc : IsPrimitiveRoot (c : ℂ) (2 * n))
    (hcompositum : cyclotomicField n ⊔ X.val.field = cyclotomicField (2 * n))
    (hBrauer : BrauerRealisationInput E) :
    ∃ P : CyclotomicMatchedPairData T (carrier (Subgroup.centralizer (T : Set E)) h)
      rho (conjugationImage T),
      P.alpha = alpha T (Subgroup.centralizer (T : Set E)) h
        (FiniteCyclicMatching.carrierLine T hZT rho X R hR h c
          (power_compatible T n hZT rho h hh hq c hc)) ∧
      P.alpha.field = cyclotomicField n ∧
      P.upperDimension = r ∧ HEq P.upper R ∧ P.lowerDimension = 1 ∧
      HEq P.lower (CyclotomicLinearCharacter.representation
        (FiniteCyclicMatching.carrierLine T hZT rho X R hR h c
          (power_compatible T n hZT rho h hh hq c hc))) ∧
      T ⊓ carrier (Subgroup.centralizer (T : Set E)) h =
        carrier (Subgroup.centralizer (T : Set E)) (h ^ 2) := by
  have hg := FiniteCyclicMatching.quotient_generator_of_index_two T h hindex hout
  have ho : orderOf (QuotientGroup.mk' T h) = 2 :=
    (orderOf_eq_card_of_zpowers_eq_top hg).trans hindex
  have hh2 : h ^ 2 ∈ T := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' T) (h ^ 2) = 1
    rw [map_pow, ← ho, pow_orderOf_eq_one]
  have hproper := carrier_proper T hZT (h ^ 2) hh2 hnoncomm
  have hnu : characterField (fun z =>
      (FiniteCyclicCentralCharacter.line T hZT rho z : ℂ)) = ⊥ :=
    le_bot_iff.mp (by simpa only [hrat] using FiniteCyclicCentralCharacter.line_field_le T hZT rho)
  have hc2 : IsPrimitiveRoot ((c : ℂ) ^ 2) n :=
    hc.pow (Nat.mul_pos (by decide) hn) rfl
  have hb : FiniteCyclicMatching.baseField T hZT rho h c = cyclotomicField n := by
    simp only [FiniteCyclicMatching.baseField, valueField, hnu, bot_sup_eq, ho,
      Units.val_pow_eq_pow_val]
    exact (cyclotomicField_eq_adjoin_primitiveRoot hn hc2).symm
  have hv : valueField (Subgroup.centralizer (T : Set E))
      (FiniteCyclicCentralCharacter.line T hZT rho) c = cyclotomicField (2 * n) := by
    rw [valueField, hnu, bot_sup_eq]
    exact (cyclotomicField_eq_adjoin_primitiveRoot (Nat.mul_pos (by decide) hn) hc).symm
  have hfield : FiniteCyclicMatching.baseField T hZT rho h c ⊔ X.val.field =
      valueField (Subgroup.centralizer (T : Set E))
        (FiniteCyclicCentralCharacter.line T hZT rho) c := by
    rw [hb, hv]
    exact hcompositum
  have hrho : rho.field ≤ FiniteCyclicMatching.baseField T hZT rho h c := by
    rw [hrat]; exact bot_le
  simpa only [hb] using
    FiniteCyclicMatching.exists_matched_pair_of_index_two T hZT rho X R hR h c
      (power_compatible T n hZT rho h hh hq c hc) hrho hBrauer hindex hout hproper hfield

end Feit.DoubleCoverOuterEvenR37
