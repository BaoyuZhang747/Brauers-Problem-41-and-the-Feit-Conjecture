import Feit.FiniteCyclicPair

/-! The fixed-field case of the finite cyclic construction. Actual matrix
returns use the trivial quotient line. They are derived from the two literal
character fields and preserve the original upper coefficient representation;
no Brauer-realization input or precomputed common return is needed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicFixedReturns

variable {E : Type*} [Group E] [Finite E] (N : Subgroup E) [N.Normal]
  (θ : Irr N) (X : CharacterExtensions N θ)
  {r : ℕ} (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
  (hR : ∀ g : E, (R.character g : ℂ) = X g)
  (H : Subgroup E) (Y : H →* ℂˣ) (K : IntermediateField ℚ ℂ)

include hR in
/-- Both fixed characters give the same trivial quotient return, realized
by actual invertible matrices over the original coefficient field. -/
theorem commonReturn (hX : X.val.field ≤ K)
    (hY : characterField (fun g => (Y g : ℂ)) ≤ K)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure K σ) :
    ∃ P : CyclotomicCommonReturn N H R (CyclotomicLinearCharacter.representation Y) σ,
      P.returnCharacter = 1 := by
  let : Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype R) :=
    CyclicNormCommonReturn.upper_irreducible N θ X R hR
  have htrace (g : E) : σ (R.character g) =
      ((1 : E →* cyclotomicClosureˣ) g : cyclotomicClosure) * R.character g := by
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
    apply hσ
    rw [hR]
    exact hX (mem_characterField _ g)
  obtain ⟨Q, hQ⟩ := exists_cyclotomic_matrix_return R σ 1 htrace
  have hcoeff : LinearCharacterGalois.coefficient σ Y = (1 : H →* ℂˣ) * Y := by
    have he : LinearCharacterGalois.coefficient σ Y = Y :=
      (FiniteCyclicReturnKernel.coefficient_eq_self_iff Y σ).mpr
        (fun x hx => hσ x (hY hx))
    rw [he]
    ext g
    simp only [MonoidHom.mul_apply, MonoidHom.one_apply, one_mul]
  refine ⟨{ returnCharacter := 1
            upperConjugator := Q
            lowerConjugator := 1
            upper_return := fun g => hQ g
            lower_return := ?_ }, rfl⟩
  intro g
  have hc : LinearCharacterGalois.closure (1 : H →* ℂˣ) g = 1 := by
    apply Units.ext
    apply Subtype.ext
    simp only [LinearCharacterGalois.closure_coe, MonoidHom.one_apply, Units.val_one,
      IntermediateField.coe_one]
  have hy := CyclotomicLinearCharacter.coefficient_return Y σ 1 hcoeff g
  simpa only [Units.val_one, one_mul, mul_one, MonoidHom.one_apply, hc, one_smul] using hy

end Feit.CyclotomicFixedReturns

namespace Feit.FiniteCyclicMatching
open FiniteCyclicCarrier

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)
  (X : CharacterExtensions T (Irr.ofOrdinary ρ))
  {r : ℕ} (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
  (hR : ∀ e : E, (R.character e : ℂ) = X e)
  (h : E) (c : ℂˣ)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Subgroup.centralizer (T : Set E),
    c ^ j = FiniteCyclicCentralCharacter.line T hZT ρ ⟨h ^ j, hj⟩)

/-- Both fields lying in the lower normal field suffice. Scalar agreement,
the nonsplit carrier and full matched-pair data are all derived. -/
theorem exists_matched_pair_of_fixed_fields
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (hproper : carrier (Subgroup.centralizer (T : Set E))
      (h ^ orderOf (QuotientGroup.mk' T h)) < T)
    (hX : X.val.field ≤ baseField T hZT ρ h c)
    (hY : valueField (Subgroup.centralizer (T : Set E))
      (FiniteCyclicCentralCharacter.line T hZT ρ) c ≤ baseField T hZT ρ h c) :
    ∃ P : CyclotomicMatchedPairData T (carrier (Subgroup.centralizer (T : Set E)) h)
        ρ (conjugationImage T),
      P.alpha = alpha T (Subgroup.centralizer (T : Set E)) h
        (carrierLine T hZT ρ X R hR h c hpower) ∧
      P.alpha.field = baseField T hZT ρ h c ∧
      P.upperDimension = r ∧ HEq P.upper R ∧ P.lowerDimension = 1 ∧
      HEq P.lower (CyclotomicLinearCharacter.representation
        (carrierLine T hZT ρ X R hR h c hpower)) ∧
      T ⊓ carrier (Subgroup.centralizer (T : Set E)) h =
        carrier (Subgroup.centralizer (T : Set E)) (h ^ orderOf (QuotientGroup.mk' T h)) := by
  let Y := carrierLine T hZT ρ X R hR h c hpower
  have hYfield : characterField (fun g => (Y g : ℂ)) ≤ baseField T hZT ρ h c := by
    rw [show characterField (fun g => (Y g : ℂ)) = valueField
      (Subgroup.centralizer (T : Set E)) (FiniteCyclicCentralCharacter.line T hZT ρ) c
      from line_field _ _ _ _ _ _]
    exact hY
  let geom := geometry T (Subgroup.centralizer (T : Set E)) h hZT hgen hproper le_rfl
  have hreturns (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hσ : FixesFieldInCyclotomicClosure (alpha T (Subgroup.centralizer (T : Set E)) h Y).field σ) :
      Nonempty (CyclotomicCommonReturn T (carrier (Subgroup.centralizer (T : Set E)) h)
        R (CyclotomicLinearCharacter.representation Y) σ) := by
    have hfix : FixesFieldInCyclotomicClosure (baseField T hZT ρ h c) σ := by
      change FixesFieldInCyclotomicClosure (alpha T (Subgroup.centralizer (T : Set E)) h
        (carrierLine T hZT ρ X R hR h c hpower)).field σ at hσ
      rw [normal_field T hZT ρ X R hR h c hpower] at hσ
      exact hσ
    obtain ⟨Q, _⟩ := CyclotomicFixedReturns.commonReturn T (Irr.ofOrdinary ρ) X R hR
      (carrier (Subgroup.centralizer (T : Set E)) h) Y (baseField T hZT ρ h c)
      hX hYfield σ hfix
    exact ⟨Q⟩
  let P := cyclotomicMatchedPairOfRepresentations T
    (carrier (Subgroup.centralizer (T : Set E)) h) ρ
    (alpha T (Subgroup.centralizer (T : Set E)) h Y) geom R
    (CyclotomicLinearCharacter.representation Y)
    (normal_trace T ρ X R hR) (lower_affords T (Subgroup.centralizer (T : Set E)) h Y)
    (LinearCharacterGalois.closure (FiniteCyclicCentralCharacter.line T hZT ρ))
    (FiniteCyclicCentralCharacter.scalar T hZT ρ R (normal_trace T ρ X R hR))
    (lower_scalar (Subgroup.centralizer (T : Set E)) h
      (FiniteCyclicCentralCharacter.line T hZT ρ) c _ hpower) hreturns
  refine ⟨P, rfl, normal_field T hZT ρ X R hR h c hpower,
    rfl, HEq.rfl, rfl, HEq.rfl, ?_⟩
  rw [inf_comm]
  exact intersection (Subgroup.centralizer (T : Set E)) h T hZT

end Feit.FiniteCyclicMatching
