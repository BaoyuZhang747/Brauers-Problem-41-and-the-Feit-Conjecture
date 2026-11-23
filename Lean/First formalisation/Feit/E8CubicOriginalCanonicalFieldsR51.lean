import Feit.E8NonsplitOriginalCensusR51
import Feit.E8RealOddOriginalEqualRealFieldsR50

/-! The SAME canonical ambient Jordan family for the two nonsplit cusps.
The order-three power calculation and the actual rational inverter reduce
SV coefficient covariance to the literal unipotent label action. The field
is then derived from the field of that unipotent character. SFTV covariance
and unipotent field fixation likewise derive ambient field invariance.
The final selection uses the original nonreal/cuspidal character in the
canonical census; the separately chosen HC ambient map is never used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalCanonicalFieldsR51

theorem original_order_three_power
    {D : Type*} [Group D] (s : D) (hs : orderOf s = 3)
    (k : ℕ) (hk : ¬ 3 ∣ k) : s ^ k = s ∨ s ^ k = s⁻¹ := by
  have hzero : k % 3 ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
  have hlt : k % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcases : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rw [← pow_mod_orderOf s k, hs]
  rcases hcases with h | h
  · exact Or.inl (by rw [h, pow_one])
  · apply Or.inr
    rw [h]
    apply (eq_inv_iff_mul_eq_one).mpr
    have hp : s ^ 3 = 1 := by rw [← hs, pow_orderOf_eq_one]
    simpa only [show 3 = 2 + 1 by decide, pow_succ] using hp

section Canonical
variable {G C D I A : Type} [Group G] [Finite G]
  [Group C] [Finite C] [Group D]
  (J : D → I → Irr G) (unipotent : I → Irr C)
  (s : D) (hs : orderOf s = 3)
  (hJ : Function.Injective (J s)) (hUnipotent : Function.Injective unipotent)
  (move : A → D → D) (act : A → I → I) (a : A)
  (horbit : ∀ t i, J (move a t) (act a i) = J t i)
  (hinverts : move a s = s⁻¹) (hlabels : ∀ i, act a i = i)

include horbit hinverts hlabels in
theorem original_inverse_parameter (i : I) : J s⁻¹ i = J s i := by
  simpa only [hinverts, hlabels] using horbit s i

variable (hG : BrauerRealisationInput G) (hC : BrauerRealisationInput C)
  (exponent : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → ℕ)
  (hexponent : ∀ sigma, ¬ 3 ∣ exponent sigma)
  (coefficientLabel : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → I → I)
  (hSV : ∀ sigma i, Irr.galoisConjugate hG sigma (J s i) =
    J (s ^ exponent sigma) (coefficientLabel sigma i))
  (hUnipotentCoefficient : ∀ sigma i,
    unipotent (coefficientLabel sigma i) = Irr.galoisConjugate hC sigma (unipotent i))

include hs horbit hinverts hlabels hexponent hSV in
theorem original_coefficient_action
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (i : I) :
    Irr.galoisConjugate hG sigma (J s i) = J s (coefficientLabel sigma i) := by
  rw [hSV]
  rcases original_order_three_power s hs (exponent sigma) (hexponent sigma) with h | h
  · rw [h]
  · rw [h]
    exact original_inverse_parameter J s move act a horbit hinverts hlabels _

include hs hJ hUnipotent horbit hinverts hlabels hexponent hSV
  hUnipotentCoefficient in
theorem original_coefficient_fixed_iff
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (i : I) :
    Irr.galoisConjugate hG sigma (J s i) = J s i ↔
      Irr.galoisConjugate hC sigma (unipotent i) = unipotent i := by
  rw [original_coefficient_action J s hs move act a horbit hinverts hlabels hG
    exponent hexponent coefficientLabel hSV sigma i, ← hUnipotentCoefficient]
  exact hJ.eq_iff.trans hUnipotent.eq_iff.symm

include hs hJ hUnipotent horbit hinverts hlabels hexponent hSV
  hUnipotentCoefficient in
theorem original_canonical_field (i : I) : (J s i).field = (unipotent i).field := by
  have he := E8RealOddOriginalEqualRealFieldsR50.original_equal_fields
    (J s i).realization (unipotent i).realization (fun sigma => by
      rw [← (J s i).realization.fixes_field_iff_fixes_closureCharacter,
        ← (unipotent i).realization.fixes_field_iff_fixes_closureCharacter,
        Irr.realization_field, Irr.realization_field,
        ← Irr.galoisConjugate_eq_self_iff hG sigma,
        ← Irr.galoisConjugate_eq_self_iff hC sigma]
      exact original_coefficient_fixed_iff J unipotent s hs hJ hUnipotent move act a
        horbit hinverts hlabels hG hC exponent hexponent coefficientLabel hSV
        hUnipotentCoefficient sigma i)
  simpa only [Irr.realization_field] using he.symm

variable (phi : MulAut G) (fieldC : ℕ → MulAut C)
  (fieldExponent : ℕ → ℕ) (hfieldExponent : ∀ k, ¬ 3 ∣ fieldExponent k)
  (fieldLabel : ℕ → I → I)
  (hField : ∀ k i, Irr.domainConjugate (phi ^ k) (J s i) =
    J (s ^ fieldExponent k) (fieldLabel k i))
  (hUnipotentField : ∀ k i x, unipotent (fieldLabel k i) x =
    unipotent i (fieldC k x))
  (hUnipotentFixed : ∀ k i x, unipotent i (fieldC k x) = unipotent i x)

include hs hUnipotent horbit hinverts hlabels hfieldExponent hField
  hUnipotentField hUnipotentFixed in
theorem original_all_field_fixed (k : ℕ) (i : I) (g : G) :
    J s i ((phi ^ k) g) = J s i g := by
  have hi : fieldLabel k i = i := by
    apply hUnipotent
    apply Irr.ext
    intro x
    exact (hUnipotentField k i x).trans (hUnipotentFixed k i x)
  have he := hField k i
  rw [hi] at he
  rcases original_order_three_power s hs (fieldExponent k) (hfieldExponent k) with h | h
  · rw [h] at he
    simpa only [Irr.domainConjugate_apply] using congrArg (fun chi : Irr G => chi g) he
  · rw [h, original_inverse_parameter J s move act a horbit hinverts hlabels] at he
    simpa only [Irr.domainConjugate_apply] using congrArg (fun chi : Irr G => chi g) he

end Canonical

section OriginalCusp
open E8NonsplitOriginalCensusR51
variable {G I : Type} [Group G]
  (series : Set (Irr G)) (e : (I × Fin 3) ≃ series)
  (conjLabel : I → I) (bad : Bool → I)
  (hconj : ∀ i j g, star ((e (i,j)).val g) = (e (conjLabel i,j)).val g)
  (hbad : ∀ i, conjLabel i ≠ i ↔ ∃ b, i = bad b)
  (cuspidal : Irr G → Prop) (cuspidalE6 : I → Prop)
  (hcusp : ∀ i j, cuspidal (e (i,j)).val ↔ cuspidalE6 i ∧ j = 1)

include hconj hbad hcusp in
theorem original_cusp_label (chi : series) (hn : ¬ IsReal chi.val)
    (hc : cuspidal chi.val) : ∃ b, chi.val = (e (bad b,1)).val := by
  obtain ⟨⟨i,j⟩, he⟩ := e.surjective chi
  have hnr : ¬ IsReal (e (i,j)).val := by simpa only [he] using hn
  obtain ⟨b,hb⟩ := (canonical_nonreal_iff series e conjLabel bad hconj hbad i j).mp hnr
  have hj : j = 1 := (hcusp i j).mp (by simpa only [he] using hc) |>.2
  exact ⟨b, by simpa only [hb, hj] using (congrArg Subtype.val he).symm⟩

end OriginalCusp
end Feit.E8CubicOriginalCanonicalFieldsR51
