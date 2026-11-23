import Feit.E6OriginalBorelAmbientR44
import Feit.E6LiteralNormalRestrictionR44
import Feit.E6KFixedOriginalInflationR38

/-! Rational split E6: the SAME upper character is paired with the trivial
character of the actual Borel-by-actors subgroup. Ambient cover and properness
are derived from the original base Borel data. The upper comes from the native
Hecke construction; original covering character and natural actor identification
remain explicit. The upper field bound is a prior native output; no lower
supplement, lower extension, or lower value-field conclusion is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6RationalBorelMatchedR44
open E6OriginalBorelAmbientR44 E6LiteralNormalRestrictionR44
open CentralInflationGeometryR11 CentralInflationTransportR34
universe u
variable {G O N : Type u} [Group G] [Group O] [Group N] [Finite N]

theorem same_upper_matched (a : O →* MulAut G) [Finite (G ⋊[a] O)]
    (S B : Subgroup G) [(embedded a S).Normal]
    (hB : ∀ o b, b ∈ B → a o b ∈ B)
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ b ∈ B, s * b = g)
    (hproper : S ⊓ B < S)
    (X : Irr (G ⋊[a] O)) (rho : OrdinaryIrreducibleCharacter S)
    (hX : ∀ x : S, X (SemidirectProduct.inl (x : G)) = rho.character x)
    (hXfield : X.field ≤ ⊥)
    (C : Subgroup (MulAut N)) (hC : ∀ n : N, MulAut.conj n ∈ C)
    (e : (G ⋊[a] O) ≃* C)
    (hS : (embedded a S).map e.toMonoidHom = innerSubgroup C hC)
    (chi : OrdinaryIrreducibleCharacter N)
    (hchi : ∀ n, X (e.symm (innerMap C hC n)) = chi.character n)
    (hA : BrauerRealisationInput (G ⋊[a] O))
    (hCC : BrauerRealisationInput C)
    (hSub : ∀ U : Subgroup (G ⋊[a] O), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup C, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chi C,
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 1 := by
  let H := lower a B hB
  let Y : Irr H := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter (1 : H →* ℂˣ))
  have hYval (h : H) : Y h = 1 := by simp [Y]
  let j : (embedded a S ⊓ H : Subgroup (G ⋊[a] O)) →* H :=
    Subgroup.inclusion inf_le_right
  have hYirr : Representation.IsIrreducible (Y.realization.representation.comp j) := by
    let R := OrdinaryIrreducibleCharacter.ofLinearCharacter
      (1 : (embedded a S ⊓ H : Subgroup (G ⋊[a] O)) →* ℂˣ)
    letI := R.irreducible
    apply MatchedTensorNormal.isIrreducible_of_character_eq R.representation
      (Y.realization.representation.comp j)
    funext x
    change R.character x = Y.realization.character (j x)
    rw [Irr.realization_character, hYval]
    simp [R]
  have hYfield : Y.field ≤ ⊥ := by
    apply characterField_le_iff.mpr
    intro x
    rw [hYval]
    exact one_mem _
  have hLower : (originalLower (embedded a S) H Y hYirr).field = ⊥ := by
    change characterField (Y.realization.character ∘ j) = ⊥
    rw [Irr.realization_character]
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro x
    change Y (j x) ∈ (⊥ : IntermediateField ℚ ℂ)
    rw [hYval]
    exact one_mem _
  exact E6KFixedOriginalInflationR38.exists_original_realization C hC e
    (embedded a S) H hS X Y (upper_restriction_irreducible a S X rho hX) hYirr
    ⊥ hXfield hYfield hLower (by simp [Y])
    hA (hSub H) hCC (hCSub (transportedLower C e H))
    (cover a S B hB hcover) (proper a S B hB hproper) chi hchi

end Feit.E6RationalBorelMatchedR44
