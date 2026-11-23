import Feit.Ordinary
import Feit.Conductor
import Feit.ElementOrders
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# The concrete linear-character step

The finite image of a complex linear character is cyclic. Its cardinality is
therefore the order of a character value and divides an element order in the
original group. Every character value lies in the corresponding cyclotomic
field. These are the representation-theoretic steps of the linear case.
-/

noncomputable section

namespace Feit

variable {G : Type*} [Group G]

/-- The one-dimensional complex representation afforded by a unit-valued
linear character. -/
def linearCharacterRepresentation (ell : G →* ℂˣ) :
    Representation ℂ G (Fin 1 → ℂ) :=
  (Algebra.lsmul ℂ ℂ (Fin 1 → ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp ell)

theorem linearCharacterRepresentation_irreducible (ell : G →* ℂˣ) :
    Representation.IsIrreducible (linearCharacterRepresentation ell) := by
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  apply (isSimpleModule_iff _ _).mpr
  apply is_simple_module_of_finrank_eq_one (K := ℂ)
  rw [(linearCharacterRepresentation ell).asModuleEquiv.finrank_eq]
  simp

/-- A linear character is realised as an actual ordinary irreducible character. -/
def OrdinaryIrreducibleCharacter.ofLinearCharacter (ell : G →* ℂˣ) :
    OrdinaryIrreducibleCharacter G where
  dimension := 1
  representation := linearCharacterRepresentation ell
  irreducible := linearCharacterRepresentation_irreducible ell

@[simp]
theorem OrdinaryIrreducibleCharacter.ofLinearCharacter_degree (ell : G →* ℂˣ) :
    (ofLinearCharacter ell).degree = 1 := rfl

@[simp]
theorem OrdinaryIrreducibleCharacter.ofLinearCharacter_character
    (ell : G →* ℂˣ) (g : G) : (ofLinearCharacter ell).character g = (ell g : ℂ) := by
  change LinearMap.trace ℂ (Fin 1 → ℂ)
    ((ell g : ℂ) • (1 : Module.End ℂ (Fin 1 → ℂ))) = (ell g : ℂ)
  simp

variable [Finite G]

/-- Every eigenvalue of a finite-group representation is a group-order-th
root of unity. -/
theorem OrdinaryIrreducibleCharacter.charpoly_root_pow_card
    (χ : OrdinaryIrreducibleCharacter G) (g : G) {z : ℂ}
    (hz : (χ.representation g).charpoly.IsRoot z) : z ^ Nat.card G = 1 := by
  have heigen :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (χ.representation g) z).mpr hz
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heigen
  have hpower : (χ.representation g) ^ Nat.card G = 1 := by
    rw [← map_pow, pow_card_eq_one', map_one]
  have hvector := hv.pow_apply (Nat.card G)
  rw [hpower, Module.End.one_apply] at hvector
  apply smul_left_injective ℂ hv.2
  simpa only [one_smul] using hvector.symm

/-- A finite-group ordinary character has all values in the group-order
cyclotomic field. -/
theorem OrdinaryIrreducibleCharacter.field_le_cyclotomic_card
    (χ : OrdinaryIrreducibleCharacter G) : χ.field ≤ cyclotomicField (Nat.card G) := by
  apply characterField_le_iff.mpr
  intro g
  change LinearMap.trace ℂ _ (χ.representation g) ∈ cyclotomicField (Nat.card G)
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IntermediateField.multiset_sum_mem
  intro z hz
  apply mem_cyclotomicField_of_pow_eq_one
  exact χ.charpoly_root_pow_card g
    ((Polynomial.mem_roots (χ.representation g).charpoly_monic.ne_zero).mp hz)

/-- The least positive conductor is defined for every ordinary irreducible
character of a finite group. -/
theorem OrdinaryIrreducibleCharacter.hasCyclotomicConductor
    (χ : OrdinaryIrreducibleCharacter G) : HasCyclotomicConductor χ.field :=
  ⟨Nat.card G, Nat.card_pos, χ.field_le_cyclotomic_card⟩

/-- An ordinary irreducible character of a commutative group is linear. -/
theorem OrdinaryIrreducibleCharacter.degree_eq_one_of_isMulCommutative
    [IsMulCommutative G] (χ : OrdinaryIrreducibleCharacter G) : χ.degree = 1 := by
  letI : Representation.IsIrreducible χ.representation := χ.irreducible
  simpa [OrdinaryIrreducibleCharacter.degree] using
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative χ.representation

/-- The image of a linear character of a finite group is finite. -/
theorem linearCharacter_range_finite (ell : G →* ℂˣ) : Finite ell.range :=
  Finite.of_surjective ell.rangeRestrict ell.rangeRestrict_surjective

/-- A complex linear character has cyclic image. -/
theorem linearCharacter_range_cyclic (ell : G →* ℂˣ) : IsCyclic ell.range := by
  letI : Finite ell.range := linearCharacter_range_finite ell
  infer_instance

/-- The finite image is nonempty, so its cardinality is positive. -/
theorem linearCharacter_imageOrder_pos (ell : G →* ℂˣ) :
    0 < Nat.card ell.range := by
  letI : Finite ell.range := linearCharacter_range_finite ell
  exact Nat.card_pos

/-- A generator of the image lifts to an element of the original group;
the image cardinality divides that element's order. -/
theorem linearCharacter_exists_image_generator (ell : G →* ℂˣ) :
    ∃ g : G, orderOf (ell g) = Nat.card ell.range ∧
      Nat.card ell.range ∣ orderOf g := by
  letI : Finite ell.range := linearCharacter_range_finite ell
  letI : IsCyclic ell.range := linearCharacter_range_cyclic ell
  obtain ⟨x, hx⟩ :=
    (isCyclic_iff_exists_orderOf_eq_natCard (α := ell.range)).mp inferInstance
  obtain ⟨g, hg⟩ := ell.rangeRestrict_surjective x
  have hord : orderOf (ell g) = Nat.card ell.range := by
    calc
      orderOf (ell g) = orderOf (ell.rangeRestrict g) :=
        orderOf_injective ell.range.subtype Subtype.val_injective (ell.rangeRestrict g)
      _ = orderOf x := congrArg orderOf hg
      _ = Nat.card ell.range := hx
  refine ⟨g, hord, ?_⟩
  rw [← hord]
  exact orderOf_map_dvd ell g

/-- The image order itself occurs as an element order in the original group. -/
theorem linearCharacter_hasElementOrder_imageOrder (ell : G →* ℂˣ) :
    HasElementOrder G (Nat.card ell.range) := by
  obtain ⟨g, _, hg⟩ := linearCharacter_exists_image_generator ell
  exact (show HasElementOrder G (orderOf g) from ⟨g, rfl⟩).of_dvd hg

/-- Every linear-character value is an image-order-th root of unity. -/
theorem linearCharacter_value_pow_imageOrder (ell : G →* ℂˣ) (g : G) :
    (ell g : ℂ) ^ Nat.card ell.range = 1 := by
  have h := congrArg (fun x : ell.range => ((x : ℂˣ) : ℂ))
    (pow_card_eq_one' (x := ell.rangeRestrict g))
  simpa using h

/-- The value field is contained in the cyclotomic field of the image order. -/
theorem linearCharacter_field_le_cyclotomic (ell : G →* ℂˣ) :
    characterField (fun g => (ell g : ℂ)) ≤ cyclotomicField (Nat.card ell.range) := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨g, rfl⟩
  exact IntermediateField.subset_adjoin ℚ _
    (linearCharacter_value_pow_imageOrder ell g)

/-- A generator value is a primitive root, so the value field is exactly the
cyclotomic field of the image order, as in the manuscript's linear argument. -/
theorem linearCharacter_field_eq_cyclotomic (ell : G →* ℂˣ) :
    characterField (fun g => (ell g : ℂ)) = cyclotomicField (Nat.card ell.range) := by
  apply le_antisymm (linearCharacter_field_le_cyclotomic ell)
  obtain ⟨g, hg, _⟩ := linearCharacter_exists_image_generator ell
  have hroot : IsPrimitiveRoot (ell g : ℂ) (Nat.card ell.range) :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans hg)
  rw [cyclotomicField_eq_adjoin_primitiveRoot (linearCharacter_imageOrder_pos ell) hroot]
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  rcases Set.mem_singleton_iff.mp hz with rfl
  exact mem_characterField (fun g => (ell g : ℂ)) g

/-- Every finite cyclic group has a faithful complex linear character. -/
theorem exists_faithful_linearCharacter [IsCyclic G] :
    ∃ ell : G →* ℂˣ, Function.Injective ell := by
  letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let e : G ≃* rootsOfUnity (Nat.card G) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card G)).symm
  exact ⟨(rootsOfUnity (Nat.card G) ℂ).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective⟩

/-- The faithful cyclic linear character is packaged as an actual ordinary
irreducible character, with its degree and value field identified. -/
theorem exists_faithful_ordinaryCharacter_of_isCyclic [IsCyclic G] :
    ∃ χ : OrdinaryIrreducibleCharacter G, χ.degree = 1 ∧
      Function.Injective χ.character ∧ χ.field = cyclotomicField (Nat.card G) := by
  obtain ⟨ell, hell⟩ := exists_faithful_linearCharacter (G := G)
  refine ⟨OrdinaryIrreducibleCharacter.ofLinearCharacter ell, rfl, ?_, ?_⟩
  · intro x y h
    apply hell
    apply Units.ext
    simpa only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using h
  · have hinj : Function.Injective ell.rangeRestrict := by
      intro x y h
      exact hell (congrArg Subtype.val h)
    have hcard : Nat.card ell.range = Nat.card G :=
      (Nat.card_congr (Equiv.ofBijective ell.rangeRestrict
        ⟨hinj, ell.rangeRestrict_surjective⟩)).symm
    have heq : (OrdinaryIrreducibleCharacter.ofLinearCharacter ell).character =
        fun g => (ell g : ℂ) :=
      funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character ell)
    rw [OrdinaryIrreducibleCharacter.field, heq,
      linearCharacter_field_eq_cyclotomic, hcard]

/-- The converse observation in the longer revision's introduction: an element
of conductor order supplies a proper cyclic subgroup and an actual ordinary
irreducible character whose value field contains the original field. -/
theorem OrdinaryIrreducibleCharacter.proper_subgroup_of_conductor_element
    (χ : OrdinaryIrreducibleCharacter G) (hχ : 1 < χ.degree)
    (horder : HasElementOrder G (characterConductor χ.character)) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧
      ∃ ψ : OrdinaryIrreducibleCharacter H, χ.field ≤ ψ.field := by
  obtain ⟨g, hg⟩ := horder
  let H : Subgroup G := Subgroup.zpowers g
  have hproper : H ≠ ⊤ := by
    intro hH
    letI : IsCyclic G :=
      isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hH⟩
    exact (ne_of_gt hχ) χ.degree_eq_one_of_isMulCommutative
  obtain ⟨ψ, _, _, hψ⟩ := exists_faithful_ordinaryCharacter_of_isCyclic (G := H)
  refine ⟨H, hproper, ψ, ?_⟩
  have hcard : Nat.card H = characterConductor χ.character := by
    change Nat.card (Subgroup.zpowers g) = _
    rw [Nat.card_zpowers, hg]
  rw [hψ, hcard]
  exact le_cyclotomicField_conductor χ.hasCyclotomicConductor

/-- A finite-group linear character has its conductor as an element order. -/
theorem linearCharacter_hasElementOrder_conductor (ell : G →* ℂˣ) :
    HasElementOrder G (characterConductor (fun g => (ell g : ℂ))) := by
  apply (linearCharacter_hasElementOrder_imageOrder ell).of_dvd
  exact conductor_dvd_cyclotomic_index
    (linearCharacter_imageOrder_pos ell) (linearCharacter_field_le_cyclotomic ell)

/-- A degree-one ordinary irreducible character has a cyclotomic value field,
with the concrete positive image order as a witness. -/
theorem OrdinaryIrreducibleCharacter.hasCyclotomicConductor_of_degree_one
    (χ : OrdinaryIrreducibleCharacter G) (hχ : χ.degree = 1) :
    HasCyclotomicConductor χ.field := by
  refine ⟨Nat.card χ.determinantCharacter.range,
    linearCharacter_imageOrder_pos χ.determinantCharacter, ?_⟩
  have heq : χ.character = fun g => (χ.determinantCharacter g : ℂ) :=
    funext (χ.character_eq_determinant_of_degree_one hχ)
  simpa [OrdinaryIrreducibleCharacter.field, heq] using
    linearCharacter_field_le_cyclotomic χ.determinantCharacter

/-- The elementary linear case for an actual ordinary irreducible character. -/
theorem OrdinaryIrreducibleCharacter.hasElementOrder_conductor_of_degree_one
    (χ : OrdinaryIrreducibleCharacter G) (hχ : χ.degree = 1) :
    HasElementOrder G (characterConductor χ.character) := by
  have heq : χ.character = fun g => (χ.determinantCharacter g : ℂ) :=
    funext (χ.character_eq_determinant_of_degree_one hχ)
  rw [heq]
  exact linearCharacter_hasElementOrder_conductor χ.determinantCharacter

end Feit
