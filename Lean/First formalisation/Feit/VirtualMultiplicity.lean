import Feit.CliffordIrreducibility
import Feit.OrdinaryCoordinates
import Feit.VirtualDeterminant

/-!
# Genuine quotient multiplicity representations

For two actual representations of a group and a normal subgroup, a genuine
extension has factor one. Its Clifford Hom action is therefore a genuine
representation of the quotient. For an irreducible input and an irreducible
normal restriction, its nonzero multiplicity space is irreducible. This is
the actual representation underlying the virtual multiplicity construction
in `exc:virtual-determinant`; no quotient action or irreducibility is assumed.
-/

noncomputable section
namespace Feit.VirtualMultiplicity

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal]

/-- A genuine representation, regarded as a projective extension with factor one. -/
def genuineExtension (R : Representation K G V) :
    CliffordHom.Extension N (R.comp N.subtype) where
  projective g := LinearMap.GeneralLinearGroup.toLinearEquiv (R.asGroupHom g)
  factor _ _ := 1
  normalized := ⟨fun _ => rfl, fun _ => rfl⟩
  mul g h v := by
    change R g (R h v) = (1 : K) • R (g * h) v
    simp only [one_smul, map_mul, Module.End.mul_apply]
  normal _ _ := rfl

/-- The genuine normal intertwiner space, including the zero multiplicity case. -/
abbrev Space (R : Representation K G V) (S : Representation K G W) :=
  Representation.IntertwiningMap (R.comp N.subtype) (S.comp N.subtype)

/-- The Hom action descends to an actual ordinary quotient representation. -/
def representation (R : Representation K G V) (S : Representation K G W) :
    Representation K (G ⧸ N) (Space N R S) where
  toFun := (genuineExtension N R).quotientAction S
  map_one' := (genuineExtension N R).quotientAction_one S
  map_mul' q r := by
    have h := (genuineExtension N R).quotientAction_mul S q r
    simpa [genuineExtension] using h.symm

/-- Inflating the quotient representation gives exactly the source Hom action. -/
theorem representation_mk (R : Representation K G V) (S : Representation K G W)
    (g : G) (f : Space N R S) (v : V) :
    representation N R S (QuotientGroup.mk' N g) f v = S g (f (R g⁻¹ v)) := by
  change (genuineExtension N R).quotientAction S (QuotientGroup.mk' N g) f v = _
  rw [CliffordHom.Extension.quotientAction_mk]
  rfl

section Complex

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Finite G]
  (R : Representation ℂ G V) (S : Representation ℂ G W)

/-- A nonzero quotient multiplicity space for an irreducible input is irreducible. -/
theorem representation_irreducible [Representation.IsIrreducible (R.comp N.subtype)]
    [Representation.IsIrreducible S]
    (h : ∃ f : Space N R S, f ≠ 0) :
    Representation.IsIrreducible (representation N R S) := by
  have hP := (genuineExtension N R).quotientUnit_irreducible S h
  let : Nontrivial (Space N R S) := hP.1
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := ?_ }
  · refine ⟨⊥, ⊤, ?_⟩
    intro heq
    have := congrArg Subrepresentation.toSubmodule heq
    exact bot_ne_top this
  · intro T
    have hT := hP.2 T.toSubmodule (fun q f hf => T.apply_mem_toSubmodule q hf)
    exact hT.imp (Subrepresentation.toSubmodule_injective ·)
      (Subrepresentation.toSubmodule_injective ·)

omit [N.Normal] in
/-- The quotient multiplicity dimension is the literal character pairing. -/
theorem finrank_eq_pairing :
    (Module.finrank ℂ (Space N R S) : ℂ) =
      characterInnerProduct (Representation.character (R.comp N.subtype))
        (Representation.character (S.comp N.subtype)) :=
  (characterInnerProduct_eq_finrank (R.comp N.subtype) (S.comp N.subtype)).symm

@[simp] theorem character_one :
    (representation N R S).character 1 =
      characterInnerProduct (Representation.character (R.comp N.subtype))
        (Representation.character (S.comp N.subtype)) := by
  rw [Representation.char_one, finrank_eq_pairing]

end Complex
end Feit.VirtualMultiplicity
