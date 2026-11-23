import Feit.E7DiagonalUpperExponentR38
import Feit.E7DiagonalNormalizedCarrierLineR38
import Feit.E7DiagonalCarrierReturnsR38
import Feit.E8CommonReturnPairR37

/-!
# The original diagonal-field same-witness composition

Choose the upper phase from the given X, construct the lower extension from
the literal normalized carrier, and inflate its common return from A/D to
A/S before making the matched pair. A/S is never assumed cyclic.
The raw carrier record contains group/line relations and original lower
character identification; it contains no lower extension, coefficient-return
or matched-pair conclusion. Its E7 geometric construction remains separate.
-/

noncomputable section
namespace Feit.E7DiagonalSamePairR43
open CyclicNormCarrier

variable {A : Type} [Group A] [Finite A]

/-- Literal carrier data supplied by the product-line and torus construction. -/
structure RawCarrier (S D : Subgroup A) [D.Normal] (phi : A)
    (K : IntermediateField ℚ ℂ) (t : cyclotomicClosureˣ) where
  base : Subgroup A
  generator : A
  base_le : base ≤ D
  normalizes : generator ∈ Subgroup.normalizer (base : Set A)
  power_mem : generator ^ period D generator ∈ base
  beta : base →* ℂˣ
  beta_invariant : ∀ b : base, ∀ hb : generator * (b : A) * generator⁻¹ ∈ base,
    beta ⟨generator * (b : A) * generator⁻¹, hb⟩ = beta b
  power_value : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period D generator =
    beta ⟨generator ^ period D generator, power_mem⟩
  generator_coset : QuotientGroup.mk' D generator = QuotientGroup.mk' D phi
  beta_field : characterField (fun b => (beta b : ℂ)) ≤ K
  intersection_le : S ⊓ carrier base generator ≤ base
  alpha : OrdinaryIrreducibleCharacter (S ⊓ carrier base generator : Subgroup A)
  alpha_trace : ∀ x, alpha.character x = (beta ⟨x.val, intersection_le x.property⟩ : ℂ)
  alpha_field : alpha.field = K
  covers : S ⊔ carrier base generator = ⊤
  proper : S ⊓ carrier base generator < S

/-- Same X, selected phase and constructed lower line give the actual pair. -/
theorem exists_same_pair
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (rho : Irr S) (X : CharacterExtensions S rho) (hA : BrauerRealisationInput A)
    (phi : A) (a B m p : ℕ) [NeZero B] [NeZero p]
    (hgen : ∀ q : A ⧸ D, q ∈ Subgroup.zpowers (QuotientGroup.mk' D phi))
    (hcard : Nat.card (A ⧸ D) = 2 ^ a * m)
    (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (hX : X.val.field ≤ cyclotomicField (B * 2 ^ a * p))
    (hvalues : ∀ d : (D ⊔ Subgroup.zpowers (phi ^ (2 ^ a)) : Subgroup A),
      X (d : A) ∈ cyclotomicField (B * p))
    (hcentralizer : Subgroup.centralizer (S : Set A) = ⊥)
    (raw : ∀ j : Fin (2 ^ a), RawCarrier S D phi (cyclotomicField (B * p))
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (B * 2 ^ a)) ^ (j : ℕ))) :
    ∃ U : Subgroup A, ∃ P : CyclotomicMatchedPairData S U rho.realization (conjugationImage S),
      P.alpha.field = cyclotomicField (B * p) ∧ P.lowerDimension = 1 ∧
      ∀ g : A, (P.upper.character g : ℂ) = X.val g := by
  obtain ⟨j, hj⟩ := E7DiagonalUpperExponentR38.exists_same_upper_exponent
    S D hSD rho X hA phi a B m p hgen hcard hfour hp hBp hX hvalues
  let R := raw j
  obtain ⟨_hinter, Y, hYB, hYh⟩ := E7DiagonalNormalizedCarrierLineR38.exists_line
    D R.base R.generator R.base_le R.normalizes R.power_mem R.beta
      (Units.map cyclotomicClosure.subtype.toMonoidHom _) R.beta_invariant R.power_value
  have hmu (x : (S ⊓ carrier R.base R.generator : Subgroup A)) :
      (Y ⟨x.val, x.property.2⟩ : ℂ) = R.alpha.character x := by
    let b : R.base := ⟨x.val, R.intersection_le x.property⟩
    have he : Subgroup.inclusion (le_carrier R.base R.generator) b =
        (⟨x.val, x.property.2⟩ : carrier R.base R.generator) := Subtype.ext rfl
    rw [← he, hYB]
    exact (R.alpha_trace x).symm
  have hreturns (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : FixesFieldInCyclotomicClosure R.alpha.field sigma) :
      ∃ ell : A ⧸ S →* ℂˣ,
        Irr.galoisConjugate hA sigma (Irr.ofOrdinary X.val.realization) =
          (Irr.ofOrdinary X.val.realization).twist (ell.comp (QuotientGroup.mk' S)) ∧
        LinearCharacterGalois.coefficient sigma Y =
          (ell.comp ((QuotientGroup.mk' S).comp (carrier R.base R.generator).subtype)) * Y := by
    have hK : FixesFieldInCyclotomicClosure (cyclotomicField (B * p)) sigma :=
      R.alpha_field ▸ hfix
    obtain ⟨ell, hupper, hphase⟩ := hj sigma hK
    have hbeta : LinearCharacterGalois.coefficient sigma R.beta = R.beta := by
      apply MonoidHom.ext
      intro b
      apply Units.ext
      rw [LinearCharacterGalois.coefficient_coe]
      have he := hK (LinearCharacterGalois.closure R.beta b : cyclotomicClosure)
        (by rw [LinearCharacterGalois.closure_coe]; exact R.beta_field (mem_characterField _ b))
      simpa only [LinearCharacterGalois.closure_coe] using
        congrArg (fun z : cyclotomicClosure => (z : ℂ)) he
    have hlower := E7DiagonalCarrierReturnsR38.coefficient_return D R.base R.generator
      R.base_le R.beta _ Y hYB hYh sigma ell hbeta
        (by rw [R.generator_coset]; exact hphase)
    let q : A ⧸ S →* A ⧸ D := QuotientGroup.map S D (MonoidHom.id A) hSD
    have heq : (ell.comp q).comp (QuotientGroup.mk' S) = ell.comp (QuotientGroup.mk' D) := by
      ext g
      rfl
    have heqU : (ell.comp q).comp ((QuotientGroup.mk' S).comp
        (carrier R.base R.generator).subtype) =
        ell.comp ((QuotientGroup.mk' D).comp (carrier R.base R.generator).subtype) := by
      ext g
      rfl
    refine ⟨ell.comp q, ?_, ?_⟩
    · simpa only [Irr.ofOrdinary_realization, heq] using hupper
    · rw [heqU]
      exact hlower
  obtain ⟨P, hPalpha, hPdim, hPupper, _hPlower⟩ :=
    E8CommonReturnPairR37.exists_same_pair S (carrier R.base R.generator)
      rho.realization X.val.realization
      (fun n => by simpa only [Irr.realization_character] using X.property n)
      Y R.alpha hmu hcentralizer R.covers R.proper hA hreturns
  refine ⟨carrier R.base R.generator, P, ?_, hPdim, ?_⟩
  · rw [hPalpha, R.alpha_field]
  · intro g
    exact (hPupper g).trans (congrFun X.val.realization_character g)

end Feit.E7DiagonalSamePairR43
