import Feit.NormalBaseCorrespondenceFixednessR33
import Feit.NormalBaseCompositum
import Feit.CyclotomicRealisationOfTrace

/-! The induced field deduction for an arbitrary chosen compositum bijection.
The actual subgroup identifications and the same common conjugator are explicit;
the original ambient geometry will supply them without changing the bijection. -/
noncomputable section
set_option Elab.async false
namespace Feit.NormalBaseArbitraryInducedFieldR33
open NormalInductionCriterion NormalBaseCorrespondenceFixednessR33
universe u

/-- Transport the existing normal-induction criterion along the literal subgroup identification. -/
theorem induced_fixed_iff {G J Z : Type u} [Group G] [Finite G]
    [Group J] [Finite J] [Group Z]
    (H : Subgroup G) [H.Normal] (e : H ≃* J)
    (zmap : Z →* G)
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * zmap z)
    (a : Z → MulAut J)
    (ha : ∀ z h, e (normalConjugation H (zmap z) h) = a z (e h))
    (chi : OrdinaryIrreducibleCharacter J) (R : CyclotomicCharacterRealisation chi)
    (Xi : OrdinaryIrreducibleCharacter G)
    (hXi : Xi.character = inducedCharacterFunction H (chi.pullbackOfEquiv e).character)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∀ g, sigma (Xi.closureCharacter g) = Xi.closureCharacter g) ↔
      ∃ z : Z, ∀ j, sigma (chi.closureCharacter j) = chi.closureCharacter (a z j) := by
  have hc := NormalBaseCompositum.closure_induction_affords H (chi.pullbackOfEquiv e) Xi hXi
  have hp (h : H) : (chi.pullbackOfEquiv e).closureCharacter h =
      chi.closureCharacter (e h) := by
    apply Subtype.ext
    rfl
  simp_rw [hc]
  rw [NormalBaseCompositum.induced_fixed_iff_common_conjugator H zmap cover
    (chi.pullbackOfEquiv e) (R.pullbackEquiv e) sigma]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, fun j => ?_⟩
    have h := hz (e.symm j)
    simpa only [hp, ha, e.apply_symm_apply] using h
  · rintro ⟨z, hz⟩
    refine ⟨z, fun h => ?_⟩
    simpa only [hp, ha] using hz (e h)

variable {A D J L Z N : Type u}
  [Group A] [Finite A] [Group D] [Finite D]
  [Group J] [Finite J] [Group L] [Finite L] [Group Z]
  [Group N] [Finite N]
  (V : Subgroup A) [V.Normal] (U : Subgroup D) [U.Normal]
  (eV : V ≃* J) (eU : U ≃* L)
  (zA : Z →* A) (zD : Z →* D)
  (coverA : ∀ g : A, ∃ h : V, ∃ z : Z, g = (h : A) * zA z)
  (coverD : ∀ g : D, ∃ h : U, ∃ z : Z, g = (h : D) * zD z)
  (a : Z → MulAut J) (b : Z → MulAut L)
  (ha : ∀ z h, eV (normalConjugation V (zA z) h) = a z (eV h))
  (hb : ∀ z h, eU (normalConjugation U (zD z) h) = b z (eU h))
  (j : N →* J) (theta : Irr N)
  (M : Subgroup L) [M.Normal] (alpha : OrdinaryIrreducibleCharacter M)
  (E : IrrAbove j theta ≃ IrrAbove M.subtype (Irr.ofOrdinary alpha))
  (hJ : BrauerRealisationInput J) (hL : BrauerRealisationInput L)

include zA zD coverA coverD ha hb in
/-- The original induced-field conclusion follows for every actual chosen equivariant bijection. -/
theorem field_compositum
    (hinv : ∀ g : L, ∀ n : M,
      alpha.character (normalConjugation M g n) = alpha.character n)
    (hM : ∀ z n, b z (n : M) = (n : L))
    (hg : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure alpha.field sigma →
      ∀ x : IrrAbove j theta, ∃ y : IrrAbove j theta,
        y.val = Irr.galoisConjugate hJ sigma x.val ∧
        (E y).val = Irr.galoisConjugate hL sigma (E x).val)
    (hd : ∀ z : Z, ∀ x : IrrAbove j theta, ∃ y : IrrAbove j theta,
      y.val = Irr.domainConjugate (a z) x.val ∧
      (E y).val = Irr.domainConjugate (b z) (E x).val)
    (x : IrrAbove j theta)
    (Xi : OrdinaryIrreducibleCharacter A) (Psi : OrdinaryIrreducibleCharacter D)
    (hXi : Xi.character = inducedCharacterFunction V
      (x.val.realization.pullbackOfEquiv eV).character)
    (hPsi : Psi.character = inducedCharacterFunction U
      ((E x).val.realization.pullbackOfEquiv eU).character) :
    Psi.field = alpha.field ⊔ Xi.field := by
  have upper (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :=
    induced_fixed_iff V eV zA coverA a ha x.val.realization
      (hJ.realise x.val.realization) Xi hXi sigma
  have lower (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :=
    induced_fixed_iff U eU zD coverD b hb (E x).val.realization
      (hL.realise (E x).val.realization) Psi hPsi sigma
  have above : ∃ f : Representation.IntertwiningMap alpha.representation
      ((E x).val.realization.representation.comp M.subtype), f ≠ 0 :=
    (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations M.subtype
      (Irr.ofOrdinary alpha) (E x).val alpha.representation
      (E x).val.realization.representation rfl (E x).val.realization_character).mp (E x).property
  have forces (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : ∀ g, sigma (Psi.closureCharacter g) = Psi.closureCharacter g) :
      FixesFieldInCyclotomicClosure alpha.field sigma := by
    obtain ⟨z, hz⟩ := (lower sigma).mp hfix
    exact mixed_forces_normal_field M (E x).val.realization alpha above hinv
      (b z) (hM z) sigma hz
  have relative (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : FixesFieldInCyclotomicClosure alpha.field sigma) :
      (∀ g, sigma (Psi.closureCharacter g) = Psi.closureCharacter g) ↔
        ∀ g, sigma (Xi.closureCharacter g) = Xi.closureCharacter g := by
    rw [lower sigma, upper sigma]
    apply exists_congr
    intro z
    have hm := mixed_iff j M.subtype theta (Irr.ofOrdinary alpha)
      E hJ hL sigma (a z) (b z) (hg sigma hfix) (hd z) x
    simpa only [Irr.closureValue] using
      ((galois_domain_iff hL sigma (b z) (E x).val).symm.trans hm).trans
        (galois_domain_iff hJ sigma (a z) x.val)
  obtain ⟨r, hr, hXiPsi, hAlpha⟩ := exists_common_cyclotomicField
    (Xi.hasCyclotomicConductor.sup Psi.hasCyclotomicConductor) alpha.hasCyclotomicConductor
  have hXir : Xi.field ≤ cyclotomicField r := le_sup_left.trans hXiPsi
  have hPsir : Psi.field ≤ cyclotomicField r := le_sup_right.trans hXiPsi
  apply characterField_eq_sup_of_closure_fixedness
    Xi.character Psi.character alpha.character hr hXir hPsir hAlpha
  · intro sigma hfix
    have hp : ∀ g, sigma (Psi.closureCharacter g) = Psi.closureCharacter g := by
      simpa only [OrdinaryIrreducibleCharacter.closureCharacter] using hfix
    exact (alpha.fixes_field_iff_fixes_closureCharacter sigma).mp (forces sigma hp)
  · intro sigma hfix
    have hf := (alpha.fixes_field_iff_fixes_closureCharacter sigma).mpr hfix
    simpa only [OrdinaryIrreducibleCharacter.closureCharacter] using relative sigma hf

end Feit.NormalBaseArbitraryInducedFieldR33
