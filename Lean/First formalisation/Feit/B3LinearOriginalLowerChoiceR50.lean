import Feit.B3OriginalPrimeFieldLowerPairR50
import Feit.FiniteFieldNormLine
import Feit.CyclicAutomorphismRepresentationR14

/-! The final literal lower-source choices.  Existing finite cyclic-unit
existence supplies i0 in the SAME prime field; the root pair's exact subgroup
is put into the normal factor of the SAME field semidirect product. Its
pointwise prime-field fixation supplies the required commuting generator.
No lower character, field, extension or matched outcome is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalLowerChoiceR50
open B3OriginalPrimeFieldLowerPairR50
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {F : Type*} [Field F] [Finite F]

theorem square_of_order_four (i : Fˣ) (hi : orderOf i=4) : (i:F)^2=-1 := by
  have h4 : i^4=1 := by rw [←hi]; exact pow_orderOf_eq_one i
  have h4F : (i:F)^4=1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun a : Fˣ => (a:F)) h4
  have hs : ((i:F)^2)^2=1 := by rw [←pow_mul]; exact h4F
  rcases sq_eq_one_iff.mp hs with he | he
  · have hu : i^2=1 := Units.ext (by
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using he)
    have hd := orderOf_dvd_of_pow_eq_one hu
    rw [hi] at hd
    exact False.elim ((show ¬(4:ℕ)∣2 by decide) hd)
  · exact he

theorem original_prime_field_choice (p : ℕ) (hcard : Nat.card F=p)
    (hp1 : p%4=1) : ∃ i : Fˣ, orderOf i=4 ∧ (i:F)^2=-1 := by
  have hd : 4∣Nat.card F-1 := by
    rw [hcard,Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨i,hi⟩ := FiniteFieldNormLine.exists_unit_order F hd
  exact ⟨i,hi,square_of_order_four i hi⟩

variable {G : Type*} [Group G]

def sourceEmbedding (phi : MulAut G) (i : Fˣ)
    (levi : Matrix.SpecialLinearGroup (Fin 3) F →* G) :
    Subgroup.zpowers i × Subgroup.zpowers (Multiplicative.ofAdd (1:F)) →* normal phi :=
  (normalEquiv phi).toMonoidHom.comp (originalFactors i levi)

theorem sourceEmbedding_injective (phi : MulAut G) (i : Fˣ)
    (levi : Matrix.SpecialLinearGroup (Fin 3) F →* G)
    (hinj : Function.Injective levi) : Function.Injective (sourceEmbedding phi i levi) :=
  (normalEquiv phi).injective.comp (originalFactors_injective i levi hinj)

theorem sourceEmbedding_fixed (phi : MulAut G) (i : Fˣ)
    (levi : Matrix.SpecialLinearGroup (Fin 3) F →* G)
    (hfixed : ∀ A,phi (levi A)=levi A)
    (x : Subgroup.zpowers i × Subgroup.zpowers (Multiplicative.ofAdd (1:F))) :
    Commute (generatorElement phi) (sourceEmbedding phi i levi x : Ambient phi) := by
  have h := congrArg (fun y : normal phi => (y:Ambient phi))
    (conjugation_generator phi (originalFactors i levi x))
  change generatorElement phi * (sourceEmbedding phi i levi x : Ambient phi) *
    (generatorElement phi)⁻¹=SemidirectProduct.inl (phi (originalFactors i levi x)) at h
  rw [originalFactors_fixed i levi phi hfixed x] at h
  exact mul_inv_eq_iff_eq_mul.mp h

set_option pp.maxSteps 20000 in
#check original_prime_field_choice
set_option pp.maxSteps 20000 in
#check sourceEmbedding_injective
set_option pp.maxSteps 20000 in
#check sourceEmbedding_fixed
end Feit.B3LinearOriginalLowerChoiceR50
