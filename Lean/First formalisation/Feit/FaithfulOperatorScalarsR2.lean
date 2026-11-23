import Feit.FaithfulInvariantOperatorGroupR2

/-! The full scalar subgroup of the actual determinant-one operator group
is exactly the group of roots of unity of order dividing the dimension.
The scalar subgroup and its cardinality are constructed, not assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FaithfulOperatorScalarsR2
open FaithfulInvariantOperatorGroupR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t)

def scalarEmbedding : PerfectInvariantCoverR2.Coefficients V →* Operators χ R hχ :=
  (projection χ R hχ).comp
    (CentralCocycleExtension.centralInclusion (SourceSelectorCoverR2.baseNormal χ)
      (SourceSelectorCoverR2.cocycle χ R hχ))

@[simp] theorem representation_scalar (z : PerfectInvariantCoverR2.Coefficients V) :
    representation χ R hχ (scalarEmbedding χ R hχ z) =
      ((z : ℂˣ) : ℂ) • (1 : Module.End ℂ V) := by
  exact CocycleLinearization.representation_central _ _ _ _
    (InvariantCharacterIntertwiners.projective_one (SourceSelectorCoverR2.baseNormal χ)
      (SourceSelectorCoverR2.normalRepresentation χ R)
      (SourceSelectorCoverR2.normalRepresentation_invariant χ R hχ))
    (InvariantCharacterIntertwiners.projective_mul (SourceSelectorCoverR2.baseNormal χ)
      (SourceSelectorCoverR2.normalRepresentation χ R)
      (SourceSelectorCoverR2.normalRepresentation_invariant χ R hχ)) z

theorem scalarEmbedding_injective : Function.Injective (scalarEmbedding χ R hχ) := by
  intro z w he
  apply Subtype.ext
  apply Units.ext
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply smul_left_injective ℂ hv
  have hh := congrArg (fun x => representation χ R hχ x v) he
  simpa only [representation_scalar, LinearMap.smul_apply, Module.End.one_apply] using hh

theorem scalar_mem_centralizer (z : PerfectInvariantCoverR2.Coefficients V) :
    scalarEmbedding χ R hχ z ∈ Subgroup.centralizer
      (normal χ R hχ : Set (Operators χ R hχ)) := by
  intro n _
  apply representation_injective χ R hχ
  rw [map_mul, map_mul, representation_scalar]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem action_scalar (hfaithful : Function.Injective R)
    (z : PerfectInvariantCoverR2.Coefficients V) :
    action χ R hχ hfaithful (scalarEmbedding χ R hχ z) = 1 := by
  rw [scalarEmbedding, MonoidHom.comp_apply, action_projection]
  change SelectorAutomorphismGeometryR2.action
    (SelectorStabilizerGeometryR2.automorphisms χ) 1 = 1
  exact map_one _

variable (hfaithful : Function.Injective R)

def scalarCharacter : Subgroup.centralizer
    (normal χ R hχ : Set (Operators χ R hχ)) →* ℂˣ := by
  let := normal_restriction_irreducible χ R hχ hfaithful
  exact CentralizerScalar.character (normal χ R hχ) (representation χ R hχ)

theorem scalarCharacter_pow (c : Subgroup.centralizer
    (normal χ R hχ : Set (Operators χ R hχ))) :
    scalarCharacter χ R hχ hfaithful c ^ Module.finrank ℂ V = 1 := by
  let := normal_restriction_irreducible χ R hχ hfaithful
  have hs : c.val.val = CyclicIrreducibleExtension.scalarUnit
      (scalarCharacter χ R hχ hfaithful c) := by
    apply Units.ext
    exact CentralizerScalar.representation_eq_scalar
      (normal χ R hχ) (representation χ R hχ) c
  have hd := determinant_one χ R hχ c.val
  rw [hs, InvariantCharacterIntertwiners.determinant_scalarUnit] at hd
  exact hd

def scalarRoots : Subgroup.centralizer
    (normal χ R hχ : Set (Operators χ R hχ)) →* PerfectInvariantCoverR2.Coefficients V :=
  (scalarCharacter χ R hχ hfaithful).codRestrict _
    (fun c => (mem_rootsOfUnity _ _).mpr (scalarCharacter_pow χ R hχ hfaithful c))

theorem scalarRoots_spec (c : Subgroup.centralizer
    (normal χ R hχ : Set (Operators χ R hχ))) :
    scalarEmbedding χ R hχ (scalarRoots χ R hχ hfaithful c) = c.val := by
  let := normal_restriction_irreducible χ R hχ hfaithful
  apply representation_injective χ R hχ
  rw [representation_scalar]
  exact (CentralizerScalar.representation_eq_scalar
    (normal χ R hχ) (representation χ R hχ) c).symm

def scalarEquiv : PerfectInvariantCoverR2.Coefficients V ≃*
    Subgroup.centralizer (normal χ R hχ : Set (Operators χ R hχ)) :=
  MulEquiv.ofBijective
    ((scalarEmbedding χ R hχ).codRestrict _ (scalar_mem_centralizer χ R hχ))
    ⟨fun _ _ he => scalarEmbedding_injective χ R hχ (congrArg Subtype.val he),
      fun c => ⟨scalarRoots χ R hχ hfaithful c, Subtype.ext (scalarRoots_spec χ R hχ hfaithful c)⟩⟩

include hfaithful in
theorem card_centralizer : Nat.card (Subgroup.centralizer
    (normal χ R hχ : Set (Operators χ R hχ))) = Module.finrank ℂ V := by
  let : NeZero (Module.finrank ℂ V) := ⟨Module.finrank_pos.ne'⟩
  rw [← Nat.card_congr (scalarEquiv χ R hχ hfaithful).toEquiv]
  exact Complex.card_rootsOfUnity _

end Feit.FaithfulOperatorScalarsR2
