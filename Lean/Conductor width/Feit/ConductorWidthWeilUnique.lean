import Feit.ConductorWidthWeilExists
import Feit.ConductorWidthUnitaryRootConsequences
import Mathlib.GroupTheory.IsPerfect

/-! The ambiguity between two actual Heisenberg linearizations is a genuine
linear character. On a perfect subgroup their operators therefore agree.
This proves normalization independence without assuming a Weil trace. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open CyclicIrreducibleExtension InvariantCharacterIntertwiners

section General
variable {H A V : Type*} [Group H] [Finite H] [Group A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
  (a : A →* MulAut H)
  (R S : A →* (Module.End ℂ V)ˣ)
  (hR : ∀ x, (x, R x) ∈ actionImplementers ρ a)
  (hS : ∀ x, (x, S x) ∈ actionImplementers ρ a)

def differenceScalar (x : A) : ℂˣ :=
  Classical.choose (action_implementers_scalar ρ a (hR x) (hS x))

theorem differenceScalar_spec (x : A) :
    R x = scalarUnit (differenceScalar ρ a R S hR hS x) * S x :=
  Classical.choose_spec (action_implementers_scalar ρ a (hR x) (hS x))

def differenceCharacter : A →* ℂˣ where
  toFun := differenceScalar ρ a R S hR hS
  map_one' := by
    apply scalarUnit_injective (V := V)
    apply mul_right_cancel (b := S 1)
    rw [← differenceScalar_spec, map_one, map_one, map_one, mul_one]
  map_mul' x y := by
    apply scalarUnit_injective (V := V)
    apply mul_right_cancel (b := S (x * y))
    calc
      _ = R (x * y) := (differenceScalar_spec ρ a R S hR hS _).symm
      _ = R x * R y := R.map_mul x y
      _ = (scalarUnit (differenceScalar ρ a R S hR hS x) * S x) *
          (scalarUnit (differenceScalar ρ a R S hR hS y) * S y) := by
        rw [differenceScalar_spec ρ a R S hR hS x, differenceScalar_spec ρ a R S hR hS y]
      _ = scalarUnit (differenceScalar ρ a R S hR hS x * differenceScalar ρ a R S hR hS y) *
          S (x * y) := by
        rw [map_mul, S.map_mul]
        have hc := (scalarUnit_commute (differenceScalar ρ a R S hR hS y) (S x)).eq
        calc
          _ = scalarUnit (differenceScalar ρ a R S hR hS x) *
              (S x * scalarUnit (differenceScalar ρ a R S hR hS y)) * S y := by group
          _ = _ := by rw [← hc]; group

theorem scalarCharacter_on_perfect {P : Type*} [Group P] [Group.IsPerfect P]
    (χ : P →* ℂˣ) (x : P) : χ x = 1 := by
  letI : Group.IsPerfect χ.range := Group.IsPerfect.range χ
  letI : Subsingleton χ.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact congrArg Subtype.val (Subsingleton.elim (χ.rangeRestrict x) 1)

include ρ a hR hS in
theorem implementers_eq_on_perfect {P : Type*} [Group P] [Group.IsPerfect P]
    (j : P →* A) (x : P) : R (j x) = S (j x) := by
  have hc := scalarCharacter_on_perfect ((differenceCharacter ρ a R S hR hS).comp j) x
  change differenceScalar ρ a R S hR hS (j x) = 1 at hc
  rw [differenceScalar_spec ρ a R S hR hS, hc, map_one, one_mul]

theorem representation_implements (T : Representation ℂ A V)
    (hT : ∀ x h, T x * ρ h = ρ (a x h) * T x) (x : A) :
    (x, T.asGroupHom x) ∈ actionImplementers ρ a := by
  intro h
  have hc : T.asGroupHom x * ρ.asGroupHom h =
      ρ.asGroupHom (a x h) * T.asGroupHom x := Units.ext (hT x h)
  change ρ.asGroupHom (a x h) = T.asGroupHom x * ρ.asGroupHom h * (T.asGroupHom x)⁻¹
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]

theorem linearizations_eq_on_perfect (T U : Representation ℂ A V)
    (hT : ∀ x h, T x * ρ h = ρ (a x h) * T x)
    (hU : ∀ x h, U x * ρ h = ρ (a x h) * U x)
    {P : Type*} [Group P] [Group.IsPerfect P] (j : P →* A) (x : P) :
    T (j x) = U (j x) :=
  congrArg Units.val (implementers_eq_on_perfect ρ a T.asGroupHom U.asGroupHom
    (representation_implements ρ a T hT) (representation_implements ρ a U hU) j x)

end General

open ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]

theorem unitary_linearization_restriction_unique (hq : Admissible q)
    (R : Representation ℂ (GU3 q) (RepresentationSpace q hq))
    (hR : ∀ g h, R g * heisenbergRepresentation q hq h =
      heisenbergRepresentation q hq (unitaryAction q g h) * R g) (s : SU3 q) :
    R (specialInclusion q s) = unitaryLinearRepresentation q hq (specialInclusion q s) := by
  letI : Group.IsPerfect (SU3 q) := specialUnitary_perfect q hq
  letI : Nonempty (Fin (heisenbergCharacter q hq).realization.dimension) :=
    ⟨⟨0, (heisenbergCharacter q hq).realization.degree_pos⟩⟩
  letI : Representation.IsIrreducible (heisenbergRepresentation q hq) :=
    (heisenbergCharacter q hq).realization.irreducible
  exact linearizations_eq_on_perfect (heisenbergRepresentation q hq) (unitaryAction q)
    R (unitaryLinearRepresentation q hq) hR (unitaryLinearRepresentation_covariance q hq)
    (specialInclusion q) s

end Feit.ConductorWidthWeil
