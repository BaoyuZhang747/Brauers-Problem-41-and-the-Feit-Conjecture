import Feit.E7OddSameLowerReturnR39
import Feit.CentralInflationMatchedPairR11

/-! The missing literal same-X/Y composition for the odd E7 unipotent branch.
The retained upper theorem supplies its quotient-D return; the retained lower
carrier theorem supplies triviality of the SAME Y ratio on H intersect D.
The same-quotient theorem joins these, and fixed Brauer models then produce
the actual matrix returns. No common-return, matched-pair or source conclusion
is an input. Actual upper/lower and group-geometric population remains the
original E7 application; this intermediate does not assert a whole family. -/

noncomputable section
set_option Elab.async false
namespace Feit.E7OddSameCharactersMatchedR54
open CyclicNormCarrier G2OriginalOddMatchedPairR28

variable {A : Type*} [Group A] [Finite A]

/-- The lower character is the restriction of the prescribed actual line. -/
def lowerCharacter (S B : Subgroup A) (h : A)
    (Y : carrier B h →* ℂˣ) :
    OrdinaryIrreducibleCharacter (S ⊓ carrier B h : Subgroup A) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter
    (Y.comp (Subgroup.inclusion (inf_le_right : S ⊓ carrier B h ≤ carrier B h)))

/-- Construct one literal matched pair, retaining the SAME upper and lower
models fixed before any coefficient automorphism. This is the original
quotient-to-matched join, not a new character or branching theorem. -/
theorem matched_of_same_characters
    (D S B : Subgroup A) [D.Normal] [S.Normal]
    (hSD : S ≤ D) (hBD : B ≤ D) (h phi : A)
    (hcoset : QuotientGroup.mk' S h = QuotientGroup.mk' S phi)
    (alpha : cyclotomicClosureˣ) (Y : carrier B h →* ℂˣ)
    (hYh : Y (generator B h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha)
    (X : Irr A) (theta : OrdinaryIrreducibleCharacter S)
    (hXtheta : ∀ s : S, X (s : A) = theta.character s)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput (carrier B h))
    (hSup : S ⊔ carrier B h = ⊤) (hProper : carrier B h < ⊤)
    (hCentral : Subgroup.centralizer (S : Set A) = ⊥)
    (hUpper : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (lowerCharacter S B h Y).field sigma →
        ∃ ellD : A ⧸ D →* ℂˣ,
          Irr.galoisConjugate hA sigma X = X.twist (ellD.comp (QuotientGroup.mk' D)) ∧
          ellD (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio alpha sigma)
    (hLower : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (lowerCharacter S B h Y).field sigma →
        ∀ x : carrier B h, (x : A) ∈ D →
          (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) x = 1) :
    ∃ P : CyclotomicMatchedPairData S (carrier B h) theta (conjugationImage S),
      P.alpha = lowerCharacter S B h Y ∧
      P.upperDimension = X.realization.degree ∧ P.lowerDimension = 1 ∧
      HEq P.upper (hA.realise X.realization).representation ∧
      HEq P.lower (hH.realise (linearIrr Y).realization).representation := by
  let H := carrier B h
  let R := (hA.realise X.realization).representation
  let T := (hH.realise (linearIrr Y).realization).representation
  have hIntersection : S ⊓ H < S := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    have hs : S ≤ H := by
      rw [← he]
      exact inf_le_right
    have ht : H = ⊤ := (sup_eq_right.mpr hs).symm.trans hSup
    exact (ne_of_lt hProper) ht
  let geo : MatchedPairGeometry S H := {
    normal := inferInstance
    centralizer_le := by rw [hCentral]; exact bot_le
    factor := CentralInflationSourceR11.factor_of_sup_top S H hSup
    lower_proper := hIntersection
  }
  have hR : ∀ s : S, (R.character (s : A) : ℂ) = theta.character s := by
    intro s
    exact ((hA.realise X.realization).affords _).trans
      ((congrFun X.realization_character _).trans (hXtheta s))
  have hT : ∀ x : (S ⊓ H : Subgroup A),
      (T.character ⟨(x : A), x.property.2⟩ : ℂ) = (lowerCharacter S B h Y).character x := by
    intro x
    exact ((hH.realise (linearIrr Y).realization).affords _).trans
      ((congrFun (linearIrr Y).realization_character _).trans
        ((linearIrr_value Y _).trans
          (OrdinaryIrreducibleCharacter.ofLinearCharacter_character
            (Y.comp (Subgroup.inclusion
              (inf_le_right : S ⊓ carrier B h ≤ carrier B h))) x).symm))
  have hc (d : Subgroup.centralizer (S : Set A)) : (d : A) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← hCentral]
    exact d.property
  let P : CyclotomicMatchedPairData S H theta (conjugationImage S) :=
    cyclotomicMatchedPairOfRepresentations S H theta (lowerCharacter S B h Y) geo R T hR hT
      (1 : Subgroup.centralizer (S : Set A) →* cyclotomicClosureˣ)
      (by intro d v; rw [hc d, map_one]; simp)
      (by
        intro d v
        have hd : (⟨(d : A), geo.centralizer_le d.property⟩ : H) = 1 := Subtype.ext (hc d)
        rw [hd, map_one]
        simp)
      (by
        intro sigma hfix
        obtain ⟨ellD, hX, hphi⟩ := hUpper sigma hfix
        obtain ⟨ellS, _, hSX, hSY⟩ := E7OddSameLowerReturnR39.same_quotient_return
          D S B hSD hBD h phi hcoset alpha Y hYh sigma ellD
          (hLower sigma hfix) hphi X hA hH hX
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          S H X (linearIrr Y) hA hH sigma ellS hSX hSY
        exact ⟨Q⟩)
  refine ⟨P, rfl, rfl, ?_, HEq.rfl, HEq.rfl⟩
  change (linearIrr Y).degree = 1
  simp only [linearIrr, Irr.degree_ofOrdinary,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_degree]

end Feit.E7OddSameCharactersMatchedR54
