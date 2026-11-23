import Feit.HigherBSymplecticUnipotentSourceR57
import Feit.HigherBSingletonProductJordanR57

/-! The actual unipotent subtypes of the SAME two symplectic factors replace
arbitrary factor character families. Their membership is the literal
torus-indexed R_T(1) occurrence predicate. Precise GM clauses give rational
values and coefficient-automorphism fixation. One retained ProductJordan
constructor keeps the original ordinary character and label dictionaries.
No rational realization, model inhabitant, Spin/series/trace or full original
population is inferred. Both precise input clauses require their source gates. -/
noncomputable section
set_option Elab.async false
open scoped MatrixGroups Classical
namespace Feit.HigherBSingletonUnipotentJordanR57
open HigherBSymplecticUnipotentSourceR57
open HigherBSingletonDualSymplecticR56 HigherBSingletonSymplecticFieldR57
open HigherBSingletonSymplecticFactorsR57 HigherBSingletonSymplecticCharactersR57
open ClassicalCompactSupportInterfaceR8

variable (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
  [IsAlgClosed K] [Algebra.IsAlgebraic F K] (u v : ℕ)
  (h2 : (2 : F) ≠ 0) (hu : 1 ≤ u) (huv : u < v)
  (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
  (M : ∀ s : Bool, Model F K u v s) (D : ∀ s : Bool, TorusModels (M s))

abbrev Labels {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {u v : ℕ} (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
    (M : ∀ s : Bool, Model F K u v s) (D : ∀ s : Bool, TorusModels (M s)) := UnipotentCharacter P (M false) (D false) ×
  UnipotentCharacter P (M true) (D true)

def family (s : Bool) : UnipotentCharacter P (M s) (D s) → Irr (factorGroup F u v s) :=
  Subtype.val

theorem family_injective (s : Bool) : Function.Injective (family F K u v P M D s) :=
  Subtype.val_injective

variable (p : ℕ) [CharP K p] (hp : p.Prime) (C : PublishedCompactSupport K p)
  (hConstruction : GeneralReductiveDLSourceR57.ConstructionInput P)
  (hOrdinary : GeneralReductiveDLSourceR57.OrdinaryInput P C)

include h2 hu huv p hp C hConstruction hOrdinary in
theorem family_rational (hRat : RationalValueInput F K P p C) (s : Bool)
    (i : UnipotentCharacter P (M s) (D s)) (x : factorGroup F u v s) :
    ∃ c : ℚ, family F K u v P M D s i x = (c : ℂ) :=
  hRat u v h2 hu huv s (M s) (D s) hp hConstruction hOrdinary
    i.val i.property x

include h2 hu huv p hp C hConstruction hOrdinary in
theorem family_field (hAut : AutomorphismInput F K P p C) (sigma : F ≃+* F) (s : Bool)
    (i : UnipotentCharacter P (M s) (D s)) (x : factorGroup F u v s) :
    family F K u v P M D s i (factorField F u v sigma s x) =
      family F K u v P M D s i x :=
  hAut u v h2 hu huv s (M s) (D s) hp hConstruction hOrdinary
    i.val i.property (factorField F u v sigma s) x

def productFamily : Labels P M D → Irr (Subgroup.centralizer
    ({originalParameter F u v} : Set (symplectic F u v))) :=
  HigherBSingletonProductJordanR57.productFamily F u v h2
    (family F K u v P M D false) (family F K u v P M D true)

/-- The same original Jordan source on the actual occurrence-subtype labels. -/
def toSource {T : Type} [Group T]
    (hRat : RationalValueInput F K P p C) (hAut : AutomorphismInput F K P p C)
    (sigma : F ≃+* F) (phi : MulAut T)
    (character : Labels P M D → Irr T)
    (conjugationLabel : symplectic F u v → Equiv.Perm (Labels P M D))
    (coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm (Labels P M D))
    (conjugation_character : ∀ (w : Subgroup.centralizer
      ({originalParameter F u v} : Set (symplectic F u v))) i x,
      productFamily F K u v h2 P M D (conjugationLabel w.val i) x =
        productFamily F K u v h2 P M D i (w*x*w⁻¹))
    (coefficient_character : ∀ tau i x,
      productFamily F K u v h2 P M D (coefficientLabel tau i) x =
        tau (productFamily F K u v h2 P M D i x))
    (fieldLabel : Equiv.Perm (Labels P M D))
    (field_character : ∀ i x,
      productFamily F K u v h2 P M D (fieldLabel i) x =
        productFamily F K u v h2 P M D i (centralizerField F u v sigma x))
    (ordinary_covariance : ∀ i g,
      character i g = character (fieldLabel i) (phi.symm g))
    (sv_criterion : ∀ i,
      (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
        Nat.Coprime r (Monoid.exponent T) ∧
        G2IsolatedJordanAdapterR30.RootPower (Monoid.exponent T) tau r ∧
        (∃ w : symplectic F u v,
          w * originalParameter F u v * w⁻¹ = (originalParameter F u v)^r) ∧
        ∀ w : symplectic F u v,
          w * originalParameter F u v * w⁻¹ = (originalParameter F u v)^r →
            conjugationLabel w i = coefficientLabel tau i) →
        (character i).field ≤ ⊥) :
    B3ConnectedOriginalJordanR50.Source (I := Labels P M D) (originalParameter F u v) phi :=
  HigherBSingletonProductJordanR57.toSource F u v h2 sigma phi
    (family F K u v P M D false) (family F K u v P M D true)
    (family_injective F K u v P M D false) (family_injective F K u v P M D true)
    (family_rational F K u v h2 hu huv P M D p hp C hConstruction hOrdinary hRat false)
    (family_rational F K u v h2 hu huv P M D p hp C hConstruction hOrdinary hRat true)
    (family_field F K u v h2 hu huv P M D p hp C hConstruction hOrdinary hAut sigma false)
    (family_field F K u v h2 hu huv P M D p hp C hConstruction hOrdinary hAut sigma true)
    character conjugationLabel coefficientLabel conjugation_character coefficient_character
    fieldLabel field_character ordinary_covariance sv_criterion

end Feit.HigherBSingletonUnipotentJordanR57
