import Feit.IsotypicCharacter
import Feit.SimpleRepresentationClasses
import Feit.VirtualMultiplicityCharacter

/-! Every finite-dimensional ordinary representation has an actual integral
virtual character. The finite simple-module decomposition is constructed by
semisimplicity, and its trace is calculated using the literal inclusions and
projections. Orthogonality identifies its coefficients with actual character
pairings and hence actual intertwiner dimensions. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryVirtualExpansionR2

variable {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Finite G] in
/-- Trace of a genuine finite direct sum of possibly different modules. -/
theorem character_sum_of_moduleEquiv {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (R : Representation ℂ G V) (S : ∀ i, Representation ℂ G (W i))
    (E : R.asModule ≃ₗ[MonoidAlgebra ℂ G] (∀ i, (S i).asModule)) :
    R.character = fun g => ∑ i, (S i).character g := by
  let f (i : ι) : Representation.IntertwiningMap (S i) R :=
    (Representation.IntertwiningMap.equivLinearMapAsModule (S i) R).symm
      (E.symm.toLinearMap.comp (LinearMap.single (MonoidAlgebra ℂ G)
        (fun i => (S i).asModule) i))
  let p (i : ι) : Representation.IntertwiningMap R (S i) :=
    (Representation.IntertwiningMap.equivLinearMapAsModule R (S i)).symm
      ((LinearMap.proj i).comp E.toLinearMap)
  have hf (i : ι) (v : W i) : f i v =
      R.asModuleEquiv (E.symm (Pi.single i ((S i).asModuleEquiv.symm v))) := rfl
  have hp (i : ι) (v : V) : p i v =
      (S i).asModuleEquiv (E (R.asModuleEquiv.symm v) i) := rfl
  have hpf (i : ι) : (p i).toLinearMap.comp (f i).toLinearMap = 1 := by
    ext v
    simp [hf, hp]
  have hsum : ∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap = 1 := by
    ext v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply,
      Representation.IntertwiningMap.toLinearMap_apply, hf, hp, LinearEquiv.symm_apply_apply]
    rw [← map_sum, ← map_sum, LinearMap.sum_single_apply]
    simp
  funext g
  change LinearMap.trace ℂ V (R g) = ∑ i, LinearMap.trace ℂ (W i) (S i g)
  calc
    _ = LinearMap.trace ℂ V ((R g).comp
        (∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap)) := by rw [hsum]; rfl
    _ = ∑ i : ι, LinearMap.trace ℂ V
        ((R g).comp ((f i).toLinearMap.comp (p i).toLinearMap)) := by
      change LinearMap.trace ℂ V ((R g) *
        (∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap)) = _
      rw [Finset.mul_sum, map_sum]
      rfl
    _ = ∑ i : ι, LinearMap.trace ℂ (W i)
        ((p i).toLinearMap.comp ((R g).comp (f i).toLinearMap)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← (f i).isIntertwining' g, ← LinearMap.comp_assoc, hpf]
      rfl

/-- Construct the integral trace expansion, without a supplied decomposition
or character-lattice membership hypothesis. -/
theorem exists_virtual_character (R : Representation ℂ G V) :
    ∃ v : VirtualCharacter G, VirtualCharacter.character v = R.character := by
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : Module.Finite (MonoidAlgebra ℂ G) R.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ (MonoidAlgebra ℂ G) R.asModule
  obtain ⟨n, S, E, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (MonoidAlgebra ℂ G) R.asModule
  let (i : Fin n) : IsSimpleModule (MonoidAlgebra ℂ G) (S i) := hS i
  let (i : Fin n) : FiniteDimensional ℂ (S i) :=
    Module.Finite.of_injective ((S i).subtype.restrictScalars ℂ) (S i).subtype_injective
  let P (i : Fin n) : Representation ℂ G (S i) :=
    GroupAlgebraRepresentation.representation
  let (i : Fin n) : Representation.IsIrreducible (P i) := inferInstanceAs
    (Representation.IsIrreducible (GroupAlgebraRepresentation.representation
      (K := ℂ) (G := G) (M := S i)))
  let E' : R.asModule ≃ₗ[MonoidAlgebra ℂ G] (∀ i, (P i).asModule) :=
    (E.trans (DFinsupp.linearEquivFunOnFintype (R := MonoidAlgebra ℂ G))).trans
      (LinearEquiv.piCongrRight fun i =>
        (GroupAlgebraRepresentation.moduleEquiv (K := ℂ) (G := G) (M := S i)).symm)
  let χ (i : Fin n) : Irr G := Irr.ofOrdinary
    (OrdinaryIrreducibleCharacter.ofRepresentation (P i) inferInstance)
  refine ⟨∑ i : Fin n, Finsupp.single (χ i) 1, ?_⟩
  have hc (i : Fin n) : (χ i : G → ℂ) = (P i).character :=
    OrdinaryIrreducibleCharacter.ofRepresentation_character _ _
  change VirtualCharacter.characterAddHom (∑ i : Fin n, Finsupp.single (χ i) 1) = _
  rw [map_sum, character_sum_of_moduleEquiv R P E']
  funext g
  simp only [Finset.sum_apply, VirtualCharacter.characterAddHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, VirtualCharacter.character_single,
    Int.cast_one, one_mul, hc]

/-- The actual integral ordinary character afforded by the fixed representation. -/
def character (R : Representation ℂ G V) : VirtualCharacter G :=
  (exists_virtual_character R).choose

@[simp] theorem character_values (R : Representation ℂ G V) :
    VirtualCharacter.character (character R) = R.character :=
  (exists_virtual_character R).choose_spec

/-- Its coefficient is the literal ordinary restriction/multiplicity pairing. -/
theorem coefficient_pairing (R : Representation ℂ G V) (χ : Irr G) :
    ((character R) χ : ℂ) = characterInnerProduct (χ : G → ℂ) R.character := by
  rw [← character_values R, VirtualCharacter.coefficient_eq_pairing]

/-- The same coefficient is the genuine intertwiner dimension, hence an
ordinary nonnegative multiplicity, not a freely chosen integral coefficient. -/
theorem coefficient_eq_hom_finrank (R : Representation ℂ G V) (χ : Irr G) :
    (character R) χ = (Module.finrank ℂ
      (Representation.IntertwiningMap χ.realization.representation R) : ℤ) := by
  let : Fintype G := Fintype.ofFinite G
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have he := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    χ.realization.representation R
  change characterInnerProduct χ.realization.character R.character = _ at he
  rw [Irr.realization_character, ← coefficient_pairing R χ] at he
  exact_mod_cast he

theorem coefficient_nonnegative (R : Representation ℂ G V) (χ : Irr G) :
    0 ≤ (character R) χ := by rw [coefficient_eq_hom_finrank]; exact Int.natCast_nonneg _

end Feit.OrdinaryVirtualExpansionR2
