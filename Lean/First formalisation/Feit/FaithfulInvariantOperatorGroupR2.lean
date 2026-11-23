import Feit.SourceSelectorCoverR2

/-! The actual finite operator image of the constructed invariant cover.
For faithful original R, the normal group is still the original group under
an explicit equivalence. Its action image is the full character stabilizer,
its operators have determinant one, and its full centralizer is central.
This removes the possible kernel of the auxiliary cocycle cover. -/

noncomputable section
namespace Feit.FaithfulInvariantOperatorGroupR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t)

abbrev Raw := SourceSelectorCoverR2.Cover χ R hχ
abbrev rawRepresentation := SourceSelectorCoverR2.representation χ R hχ
abbrev Operators : Subgroup (Module.End ℂ V)ˣ := (rawRepresentation χ R hχ).asGroupHom.range

instance : Finite (Operators χ R hχ) :=
  Finite.of_surjective (rawRepresentation χ R hχ).asGroupHom.rangeRestrict
    (rawRepresentation χ R hχ).asGroupHom.rangeRestrict_surjective

def projection : Raw χ R hχ →* Operators χ R hχ :=
  (rawRepresentation χ R hχ).asGroupHom.rangeRestrict

theorem projection_surjective : Function.Surjective (projection χ R hχ) :=
  (rawRepresentation χ R hχ).asGroupHom.rangeRestrict_surjective

/-- The faithful representation is the literal inclusion of operators. -/
def representation : Representation ℂ (Operators χ R hχ) V :=
  (Units.coeHom (Module.End ℂ V)).comp (Operators χ R hχ).subtype

theorem representation_injective : Function.Injective (representation χ R hχ) := by
  intro x y h
  exact Subtype.ext (Units.ext h)

@[simp] theorem representation_projection (x : Raw χ R hχ) :
    representation χ R hχ (projection χ R hχ x) = rawRepresentation χ R hχ x := rfl

def embedding : T →* Operators χ R hχ :=
  (projection χ R hχ).comp (SourceSelectorCoverR2.embedding χ R hχ)

@[simp] theorem representation_embedding (t : T) :
    representation χ R hχ (embedding χ R hχ t) = R t :=
  SourceSelectorCoverR2.representation_embedding χ R hχ t

theorem embedding_injective (hfaithful : Function.Injective R) :
    Function.Injective (embedding χ R hχ) := by
  intro t u h
  apply hfaithful
  simpa only [representation_embedding] using congrArg (representation χ R hχ) h

theorem conjugation_embedding (x : Raw χ R hχ) (t : T) :
    projection χ R hχ x * embedding χ R hχ t * (projection χ R hχ x)⁻¹ =
      embedding χ R hχ (SourceSelectorCoverR2.action χ R hχ x t) := by
  change projection χ R hχ x * projection χ R hχ (SourceSelectorCoverR2.embedding χ R hχ t) *
    (projection χ R hχ x)⁻¹ = projection χ R hχ _
  rw [← map_inv, ← map_mul, ← map_mul, SourceSelectorCoverR2.conjugation_embedding]

abbrev normal : Subgroup (Operators χ R hχ) := (embedding χ R hχ).range

instance normal_normal : (normal χ R hχ).Normal where
  conj_mem x hx g := by
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := projection_surjective χ R hχ g
    exact ⟨SourceSelectorCoverR2.action χ R hχ c t,
      (conjugation_embedding χ R hχ c t).symm⟩

def normalEquiv (hfaithful : Function.Injective R) : T ≃* normal χ R hχ :=
  MonoidHom.ofInjective (embedding_injective χ R hχ hfaithful)

def action (hfaithful : Function.Injective R) : Operators χ R hχ →* MulAut T :=
  (MulAut.congr (normalEquiv χ R hχ hfaithful).symm).toMonoidHom.comp
    (conjugationAction (normal χ R hχ))

theorem action_projection (hfaithful : Function.Injective R) (x : Raw χ R hχ) :
    action χ R hχ hfaithful (projection χ R hχ x) = SourceSelectorCoverR2.action χ R hχ x := by
  apply MulEquiv.ext
  intro t
  change (normalEquiv χ R hχ hfaithful).symm
    (conjugationAction (normal χ R hχ) (projection χ R hχ x)
      (normalEquiv χ R hχ hfaithful t)) = _
  apply (normalEquiv χ R hχ hfaithful).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  exact conjugation_embedding χ R hχ x t

theorem action_range (hfaithful : Function.Injective R) :
    (action χ R hχ hfaithful).range = SelectorStabilizerGeometryR2.automorphisms χ := by
  rw [← SourceSelectorCoverR2.action_range χ R hχ]
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := projection_surjective χ R hχ x
    exact ⟨c, (action_projection χ R hχ hfaithful c).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨projection χ R hχ c, action_projection χ R hχ hfaithful c⟩

@[simp] theorem action_embedding (hfaithful : Function.Injective R) (t : T) :
    action χ R hχ hfaithful (embedding χ R hχ t) = MulAut.conj t := by
  rw [embedding, MonoidHom.comp_apply, action_projection, SourceSelectorCoverR2.action_embedding]

theorem determinant_one (x : Operators χ R hχ) :
    InvariantCharacterIntertwiners.determinant x.val = 1 := by
  obtain ⟨c, rfl⟩ := projection_surjective χ R hχ x
  have he : (projection χ R hχ c).val =
      CyclicIrreducibleExtension.scalarUnit (c.scalar : ℂˣ) *
        InvariantCharacterIntertwiners.projective (SourceSelectorCoverR2.baseNormal χ)
          (SourceSelectorCoverR2.normalRepresentation χ R)
          (SourceSelectorCoverR2.normalRepresentation_invariant χ R hχ) c.base := by
    apply Units.ext
    rfl
  rw [he, map_mul, InvariantCharacterIntertwiners.determinant_scalarUnit,
    PerfectInvariantCoverR2.projective_determinant_one, mul_one]
  exact (mem_rootsOfUnity _ _).mp c.scalar.property

theorem normal_restriction_irreducible (hfaithful : Function.Injective R) :
    Representation.IsIrreducible
      ((representation χ R hχ).comp (normal χ R hχ).subtype) := by
  let e := normalEquiv χ R hχ hfaithful
  have he : (((representation χ R hχ).comp (normal χ R hχ).subtype).comp e.toMonoidHom) = R := by
    apply MonoidHom.ext
    intro t
    exact representation_embedding χ R hχ t
  let : Representation.IsIrreducible
    (((representation χ R hχ).comp (normal χ R hχ).subtype).comp e.toMonoidHom) :=
    he.symm ▸ inferInstance
  exact WreathTensor.irreducible_of_comp _ e.toMonoidHom

/-- The full centralizer consists of scalar operators and is therefore
central in the actual operator group. -/
theorem centralizer_le_center (hfaithful : Function.Injective R) :
    Subgroup.centralizer (normal χ R hχ : Set (Operators χ R hχ)) ≤
      Subgroup.center (Operators χ R hχ) := by
  let := normal_restriction_irreducible χ R hχ hfaithful
  intro c hc
  have hs := CentralizerScalar.representation_eq_scalar
    (normal χ R hχ) (representation χ R hχ) ⟨c, hc⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply representation_injective χ R hχ
  rw [map_mul, map_mul, hs]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

end Feit.FaithfulInvariantOperatorGroupR2
