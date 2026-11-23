import Feit.SchurScalar
import Feit.CharacterTransport
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Actual central characters and kernels of central inflations

Schur's lemma gives the unit-valued scalar character on the center of an
ordinary irreducible representation. Its kernel and faithfulness are related
to the actual representation, and to inflation along an actual surjection.
The final result isolates the group/representation kernel calculation in
`red:central-kernel`; it does not construct a tensor decomposition.
-/

noncomputable section

namespace Feit

namespace OrdinaryIrreducibleCharacter

variable {G : Type*} [Group G]

private theorem scalar_end_injective (χ : OrdinaryIrreducibleCharacter G) :
    Function.Injective (fun a : ℂ => a • (1 : Module.End ℂ (Fin χ.dimension → ℂ))) := by
  intro a b h
  have hval := congrArg
    (fun A : Module.End ℂ (Fin χ.dimension → ℂ) =>
      A (fun _ => 1) ⟨0, χ.degree_pos⟩) h
  simpa using hval

theorem exists_central_scalar (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) :
    ∃ a : ℂ, χ.representation z = a • (1 : Module.End ℂ (Fin χ.dimension → ℂ)) := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  apply scalar_linearMap_of_commutes χ.representation
  intro g
  change χ.representation z * χ.representation g =
    χ.representation g * χ.representation z
  rw [← map_mul, ← map_mul]
  exact congrArg χ.representation ((Subgroup.mem_center_iff.mp z.property g).symm)

/-- The scalar afforded by a central element, before packaging it as a unit. -/
def centralScalar (χ : OrdinaryIrreducibleCharacter G) (z : Subgroup.center G) : ℂ :=
  Classical.choose (χ.exists_central_scalar z)

theorem centralScalar_spec (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) :
    χ.representation z = χ.centralScalar z • (1 : Module.End ℂ (Fin χ.dimension → ℂ)) :=
  Classical.choose_spec (χ.exists_central_scalar z)

/-- Scalar multiplication on the center is an actual monoid homomorphism. -/
def centralScalarHom (χ : OrdinaryIrreducibleCharacter G) : Subgroup.center G →* ℂ where
  toFun := χ.centralScalar
  map_one' := by
    apply χ.scalar_end_injective
    dsimp only
    rw [← χ.centralScalar_spec]
    simp
  map_mul' z w := by
    apply χ.scalar_end_injective
    dsimp only
    rw [← χ.centralScalar_spec]
    change χ.representation ((z : G) * w) = _
    rw [map_mul, χ.centralScalar_spec z, χ.centralScalar_spec w]
    simp [smul_smul, mul_comm]

/-- The actual unit-valued central character of an ordinary irreducible
representation. The units are constructed using inverses in the center. -/
def centralCharacter (χ : OrdinaryIrreducibleCharacter G) : Subgroup.center G →* ℂˣ :=
  χ.centralScalarHom.toHomUnits

@[simp]
theorem centralCharacter_coe (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) : (χ.centralCharacter z : ℂ) = χ.centralScalar z := rfl

/-- Every central element acts by its central-character scalar. -/
theorem representation_center (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) :
    χ.representation z = (χ.centralCharacter z : ℂ) •
      (1 : Module.End ℂ (Fin χ.dimension → ℂ)) := χ.centralScalar_spec z

theorem representation_center_matrix (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) :
    LinearMap.toMatrixAlgEquiv' (χ.representation z) =
      (χ.centralCharacter z : ℂ) • (1 : Matrix (Fin χ.dimension) (Fin χ.dimension) ℂ) := by
  rw [χ.representation_center]
  simp

/-- Any unit-valued scalar action on the center is the actual central
character. This can identify a scalar action calculated from tensor factors. -/
theorem centralCharacter_eq_of_scalar_action (χ : OrdinaryIrreducibleCharacter G)
    (ω : Subgroup.center G →* ℂˣ)
    (hω : ∀ z : Subgroup.center G, χ.representation z =
      (ω z : ℂ) • (1 : Module.End ℂ (Fin χ.dimension → ℂ))) :
    χ.centralCharacter = ω := by
  ext z
  apply χ.scalar_end_injective
  exact (χ.representation_center z).symm.trans (hω z)

/-- On the center the trace is the degree times the central character. -/
theorem character_center (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) :
    χ.character z = (χ.degree : ℂ) * (χ.centralCharacter z : ℂ) := by
  unfold character
  change LinearMap.trace ℂ _ (χ.representation z) = _
  rw [χ.representation_center]
  simp [mul_comm]

/-- The central scalar is recovered from the trace function itself. -/
theorem centralCharacter_coe_eq_character_div_degree (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) :
    (χ.centralCharacter z : ℂ) = χ.character z / (χ.degree : ℂ) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr χ.degree_pos.ne')).mpr
  simpa [mul_comm] using (χ.character_center z).symm

/-- Central-character values lie in the actual character value field;
this does not require a realization over that field. -/
theorem centralCharacter_mem_field (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) : (χ.centralCharacter z : ℂ) ∈ χ.field := by
  rw [χ.centralCharacter_coe_eq_character_div_degree]
  exact χ.field.div_mem (mem_characterField χ.character z) (χ.field.natCast_mem χ.degree)

/-- The scalar central character is independent of the chosen matrix realization. -/
theorem centralCharacter_eq_of_character_eq {χ ψ : OrdinaryIrreducibleCharacter G}
    (hchar : χ.character = ψ.character) : χ.centralCharacter = ψ.centralCharacter := by
  have hdegree := degree_eq_of_character_eq hchar
  ext z
  rw [χ.centralCharacter_coe_eq_character_div_degree,
    ψ.centralCharacter_coe_eq_character_div_degree, hchar, hdegree]

theorem centralCharacter_eq_one_iff (χ : OrdinaryIrreducibleCharacter G)
    (z : Subgroup.center G) :
    χ.centralCharacter z = 1 ↔ χ.representation z = 1 := by
  constructor
  · intro h
    rw [χ.representation_center, h]
    simp
  · intro h
    apply Units.ext
    apply χ.scalar_end_injective
    dsimp only
    rw [← χ.representation_center, h]
    simp

/-- The central-character kernel is the actual representation kernel
restricted to the center. -/
theorem centralCharacter_ker (χ : OrdinaryIrreducibleCharacter G) :
    χ.centralCharacter.ker = χ.representation.ker.comap (Subgroup.center G).subtype := by
  ext z
  exact χ.centralCharacter_eq_one_iff z

/-- The same kernel identity as an equality of subgroups of the ambient group. -/
theorem centralCharacter_ker_map (χ : OrdinaryIrreducibleCharacter G) :
    χ.centralCharacter.ker.map (Subgroup.center G).subtype =
      χ.representation.ker ⊓ Subgroup.center G := by
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(χ.centralCharacter_eq_one_iff z).mp hz, z.property⟩
  · rintro ⟨hg, hz⟩
    exact ⟨⟨g, hz⟩, (χ.centralCharacter_eq_one_iff ⟨g, hz⟩).mpr hg, rfl⟩

/-- Faithfulness of the central character means injectivity of the actual
representation restricted to the center. -/
theorem centralCharacter_injective_iff (χ : OrdinaryIrreducibleCharacter G) :
    Function.Injective χ.centralCharacter ↔
      Function.Injective (χ.representation.comp (Subgroup.center G).subtype) := by
  rw [← MonoidHom.ker_eq_bot_iff, χ.centralCharacter_ker,
    MonoidHom.comap_ker, MonoidHom.ker_eq_bot_iff]

end OrdinaryIrreducibleCharacter

/-- A surjection takes central elements to central elements. -/
def centerMapOfSurjective {H G : Type*} [Group H] [Group G]
    (π : H →* G) (hπ : Function.Surjective π) : Subgroup.center H →* Subgroup.center G where
  toFun z := ⟨π z, by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨h, rfl⟩ := hπ g
    rw [← map_mul, ← map_mul]
    exact congrArg π (Subgroup.mem_center_iff.mp z.property h)⟩
  map_one' := Subtype.ext (map_one π)
  map_mul' z w := Subtype.ext (map_mul π (z : H) (w : H))

@[simp]
theorem centerMapOfSurjective_coe {H G : Type*} [Group H] [Group G]
    (π : H →* G) (hπ : Function.Surjective π) (z : Subgroup.center H) :
    (centerMapOfSurjective π hπ z : G) = π z := rfl

namespace OrdinaryIrreducibleCharacter

variable {H G : Type*} [Group H] [Group G]

/-- Inflation transports the actual central scalar character along the
induced homomorphism of centers. -/
theorem centralCharacter_pullback (χ : OrdinaryIrreducibleCharacter G)
    (π : H →* G) (hπ : Function.Surjective π) :
    (χ.pullback π hπ).centralCharacter =
      χ.centralCharacter.comp (centerMapOfSurjective π hπ) := by
  ext z
  apply χ.scalar_end_injective
  change (χ.pullback π hπ).centralScalar z •
    (1 : Module.End ℂ (Fin χ.dimension → ℂ)) =
    χ.centralScalar (centerMapOfSurjective π hπ z) • 1
  exact ((χ.pullback π hπ).centralScalar_spec z).symm.trans
    (χ.centralScalar_spec (centerMapOfSurjective π hπ z))

/-- If the central character downstairs is faithful, the scalar kernel of
its inflation is exactly the kernel of the surjection restricted to the center. -/
theorem centralCharacter_pullback_ker (χ : OrdinaryIrreducibleCharacter G)
    (π : H →* G) (hπ : Function.Surjective π)
    (hχ : Function.Injective χ.centralCharacter) :
    (χ.pullback π hπ).centralCharacter.ker = π.ker.comap (Subgroup.center H).subtype := by
  ext z
  change (χ.pullback π hπ).centralCharacter z = 1 ↔ π (z : H) = 1
  rw [χ.centralCharacter_pullback π hπ]
  change χ.centralCharacter (centerMapOfSurjective π hπ z) = 1 ↔ _
  rw [← map_one χ.centralCharacter, hχ.eq_iff]
  exact Subtype.ext_iff

/-- For a central surjection and a faithful central character downstairs,
the kernel `W` is precisely the inflated scalar kernel, viewed in the source
group. This is the kernel calculation used after a tensor realization has
been identified in `red:central-kernel`. -/
theorem centralCharacter_pullback_ker_map_eq (χ : OrdinaryIrreducibleCharacter G)
    (π : H →* G) (hπ : Function.Surjective π)
    (hχ : Function.Injective χ.centralCharacter) (hker : π.ker ≤ Subgroup.center H) :
    (χ.pullback π hπ).centralCharacter.ker.map (Subgroup.center H).subtype = π.ker := by
  rw [χ.centralCharacter_pullback_ker π hπ hχ]
  ext h
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hh
    exact ⟨⟨h, hker hh⟩, hh, rfl⟩

/-- A separately computed central scalar action on an inflated representation
has precisely the central covering kernel when the character downstairs has
faithful central character. -/
theorem scalar_action_ker_map_eq_of_faithful_central_character
    (χ : OrdinaryIrreducibleCharacter G) (π : H →* G) (hπ : Function.Surjective π)
    (hχ : Function.Injective χ.centralCharacter) (hker : π.ker ≤ Subgroup.center H)
    (ω : Subgroup.center H →* ℂˣ)
    (hω : ∀ z : Subgroup.center H, χ.representation (π z) =
      (ω z : ℂ) • (1 : Module.End ℂ (Fin χ.dimension → ℂ))) :
    ω.ker.map (Subgroup.center H).subtype = π.ker := by
  have heq := (χ.pullback π hπ).centralCharacter_eq_of_scalar_action ω hω
  rw [← heq]
  exact χ.centralCharacter_pullback_ker_map_eq π hπ hχ hker

end OrdinaryIrreducibleCharacter

end Feit
