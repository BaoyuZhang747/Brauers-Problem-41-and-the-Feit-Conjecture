import Feit.QuotientCharacterCommonReturnR11
import Feit.CyclotomicLinearCharacter
import Feit.CyclotomicMatchedConstructor

/-! Preserve the actual E8 upper character and product-carrier line through
their common quotient returns. The lower subgroup need not be cyclic and
the line need not be faithful. No coefficient fixedness of the upper or
of the whole lower line is required. -/
noncomputable section
namespace Feit.E8CommonReturnPairR37

/-- The same upper and lower line give a matched pair from their native
common quotient returns, on the actual original ambient and subgroups. -/
theorem exists_same_pair
    {A : Type*} [Group A] [Finite A] (N U : Subgroup A) [N.Normal]
    (chi : OrdinaryIrreducibleCharacter N) (X : OrdinaryIrreducibleCharacter A)
    (hX : ∀ n : N, X.character n.val = chi.character n)
    (mu : U →* ℂˣ) (alpha : OrdinaryIrreducibleCharacter (N ⊓ U : Subgroup A))
    (hmu : ∀ m : (N ⊓ U : Subgroup A),
      (mu ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m)
    (hC : Subgroup.centralizer (N : Set A) = ⊥)
    (hcover : N ⊔ U = ⊤) (hproper : N ⊓ U < N)
    (hB : BrauerRealisationInput A)
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure alpha.field sigma →
      ∃ ell : A ⧸ N →* ℂˣ,
        Irr.galoisConjugate hB sigma (Irr.ofOrdinary X) =
          (Irr.ofOrdinary X).twist (ell.comp (QuotientGroup.mk' N)) ∧
        LinearCharacterGalois.coefficient sigma mu =
          (ell.comp ((QuotientGroup.mk' N).comp U.subtype)) * mu) :
    ∃ P : CyclotomicMatchedPairData N U chi (conjugationImage N),
      P.alpha = alpha ∧ P.lowerDimension = 1 ∧
      (∀ a : A, (P.upper.character a : ℂ) = X.character a) ∧
      (∀ u : U, (P.lower.character u : ℂ) = (mu u : ℂ)) := by
  let geo : MatchedPairGeometry N U := {
    normal := inferInstance
    centralizer_le := by rw [hC]; exact bot_le
    factor := by
      intro a
      have ha : a ∈ N ⊔ U := by rw [hcover]; trivial
      obtain ⟨n, hn, u, hu, he⟩ := Subgroup.mem_sup_of_normal_left.mp ha
      exact ⟨⟨n, hn⟩, ⟨u, hu⟩, he.symm⟩
    lower_proper := hproper }
  have hc (c : Subgroup.centralizer (N : Set A)) : c.val = 1 := by
    have hm : c.val ∈ (⊥ : Subgroup A) := by rw [← hC]; exact c.property
    simpa only [Subgroup.mem_bot] using hm
  let R := (hB.realise X).representation
  let S := CyclotomicLinearCharacter.representation mu
  let P := cyclotomicMatchedPairOfRepresentations N U chi alpha geo R S
    (fun n => ((hB.realise X).affords n.val).trans (hX n))
    (fun m => (CyclotomicLinearCharacter.character_coe mu _).trans (hmu m))
    (1 : Subgroup.centralizer (N : Set A) →* cyclotomicClosureˣ)
    (by
      intro c v
      change R c.val v = (1 : cyclotomicClosure) • v
      rw [hc c, map_one]
      simp)
    (by
      intro c v
      have hcu : (⟨c.val, geo.centralizer_le c.property⟩ : U) = 1 := Subtype.ext (hc c)
      change S ⟨c.val, geo.centralizer_le c.property⟩ v = (1 : cyclotomicClosure) • v
      rw [hcu, map_one]
      simp)
    (by
      intro sigma hsigma
      obtain ⟨ell, hupper, hlower⟩ := hreturns sigma hsigma
      obtain ⟨T, hT⟩ := OrdinaryFixedRealizationR2.matrix_return X hB sigma
        (ell.comp (QuotientGroup.mk' N)) hupper
      refine ⟨{
        returnCharacter := LinearCharacterGalois.closure ell
        upperConjugator := T
        lowerConjugator := 1
        upper_return := ?_
        lower_return := ?_ }⟩
      · intro a
        simpa only [QuotientCharacterCommonReturnR11.closure_comp, MonoidHom.comp_apply]
          using hT a
      · intro u
        have hu := CyclotomicLinearCharacter.coefficient_return mu sigma
          (ell.comp ((QuotientGroup.mk' N).comp U.subtype)) hlower u
        simpa only [Units.val_one, Matrix.one_mul, Matrix.mul_one,
          QuotientCharacterCommonReturnR11.closure_comp, MonoidHom.comp_apply,
          Subgroup.subtype_apply] using hu)
  exact ⟨P, rfl, rfl, (hB.realise X).affords, CyclotomicLinearCharacter.character_coe mu⟩

end Feit.E8CommonReturnPairR37
