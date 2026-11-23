import Feit.HigherBSingletonSymplecticCharactersR57
import Feit.HigherBSingletonSymplecticFieldR57

/-! The SAME Jordan source with its centralizer characters constructed from
the actual two paired-form factors. The two label families, their rational
values and coefficient fixation are explicit source data. Their product
supplies the unipotent map, injectivity, rationality and field fixation.
The actual conjugation/coefficient/field-label dictionaries, ordinary
covariance and SV clause are retained, with no identity-label replacement.
Original unipotent classification, rational-form/basis, Spin/series/trace
interpretation remains a separate application obligation. -/
noncomputable section
set_option Elab.async false
open scoped MatrixGroups Classical
namespace Feit.HigherBSingletonProductJordanR57
open HigherBSingletonDualSymplecticR56 HigherBSingletonSymplecticFieldR57
open HigherBSingletonSymplecticFactorsR57 HigherBSingletonSymplecticCharactersR57

variable (K : Type) [Field K] [Finite K] (u v : ℕ) (h2 : (2 : K) ≠ 0)

/-- The literal product family on the same parameter centralizer. -/
def productFamily {I J : Type}
    (left : I → Irr (factorGroup K u v false))
    (right : J → Irr (factorGroup K u v true)) :
    I × J → Irr (Subgroup.centralizer
      ({originalParameter K u v} : Set (symplectic K u v))) :=
  fun i => centralizerCharacter K u v h2 (left i.1) (right i.2)

theorem productFamily_injective {I J : Type}
    (left : I → Irr (factorGroup K u v false))
    (right : J → Irr (factorGroup K u v true))
    (hleft : Function.Injective left) (hright : Function.Injective right) :
    Function.Injective (productFamily K u v h2 left right) := by
  intro i j hij
  have he := (centralizerCharacter_eq_iff K u v h2
    (left i.1) (left j.1) (right i.2) (right j.2)).mp hij
  exact Prod.ext (hleft he.1) (hright he.2)

/-- Populate the retained source on the same ordinary characters and actual
label actions; only its centralizer-character data is newly constructed. -/
def toSource {T I J : Type} [Group T]
    (sigma : K ≃+* K) (phi : MulAut T)
    (left : I → Irr (factorGroup K u v false))
    (right : J → Irr (factorGroup K u v true))
    (hleft : Function.Injective left) (hright : Function.Injective right)
    (hleftRat : ∀ i x, ∃ c : ℚ, left i x = (c : ℂ))
    (hrightRat : ∀ i x, ∃ c : ℚ, right i x = (c : ℂ))
    (hleftField : ∀ i x, left i (factorField K u v sigma false x) = left i x)
    (hrightField : ∀ i x, right i (factorField K u v sigma true x) = right i x)
    (character : I × J → Irr T)
    (conjugationLabel : symplectic K u v → Equiv.Perm (I × J))
    (coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm (I × J))
    (conjugation_character : ∀ (w : Subgroup.centralizer
      ({originalParameter K u v} : Set (symplectic K u v))) i x,
      productFamily K u v h2 left right (conjugationLabel w.val i) x =
        productFamily K u v h2 left right i (w*x*w⁻¹))
    (coefficient_character : ∀ tau i x,
      productFamily K u v h2 left right (coefficientLabel tau i) x =
        tau (productFamily K u v h2 left right i x))
    (fieldLabel : Equiv.Perm (I × J))
    (field_character : ∀ i x,
      productFamily K u v h2 left right (fieldLabel i) x =
        productFamily K u v h2 left right i (centralizerField K u v sigma x))
    (ordinary_covariance : ∀ i g,
      character i g = character (fieldLabel i) (phi.symm g))
    (sv_criterion : ∀ i,
      (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
        Nat.Coprime r (Monoid.exponent T) ∧
        G2IsolatedJordanAdapterR30.RootPower (Monoid.exponent T) tau r ∧
        (∃ w : symplectic K u v,
          w * originalParameter K u v * w⁻¹ = (originalParameter K u v)^r) ∧
        ∀ w : symplectic K u v,
          w * originalParameter K u v * w⁻¹ = (originalParameter K u v)^r →
            conjugationLabel w i = coefficientLabel tau i) →
        (character i).field ≤ ⊥) :
    B3ConnectedOriginalJordanR50.Source (I := I × J) (originalParameter K u v) phi :=
  HigherBSingletonSymplecticFieldR57.toSource K u v sigma phi character
    (productFamily K u v h2 left right)
    (productFamily_injective K u v h2 left right hleft hright)
    (fun i => centralizerCharacter_rational K u v h2
      (left i.1) (right i.2) (hleftRat i.1) (hrightRat i.2))
    conjugationLabel coefficientLabel conjugation_character coefficient_character fieldLabel
    (fun i => centralizerCharacter_field K u v h2 sigma
      (left i.1) (right i.2) (hleftField i.1) (hrightField i.2))
    field_character ordinary_covariance sv_criterion

end Feit.HigherBSingletonProductJordanR57
