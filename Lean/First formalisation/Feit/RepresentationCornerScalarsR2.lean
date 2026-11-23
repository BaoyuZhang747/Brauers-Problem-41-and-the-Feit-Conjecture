import Feit.RepresentationIdempotentCornerR2
import Feit.IdempotentCornerScalarsR2

/-! Literal scalar endomorphisms of the actual range representation follow
from literal scalar multiples of e in its original intertwiner corner.
No scalar-corner fact, split-algebra decomposition or irreducibility result
is asserted; this is the direct proved comparison used by those later steps.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.RepresentationIdempotentCornerR2

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (e : Representation.IntertwiningMap ρ ρ)
  (he : IsIdempotentElem e)

/-- Scalar multiplication is respected by the actual group-algebra
coordinate comparison, so a scalar original corner gives scalar range ends. -/
theorem rangeEnd_scalar_of_corner_scalar
    (hscalar : ∀ c : he.Corner, ∃ a : K, c.val = a • e) :
    ∀ f : Module.End (MonoidAlgebra K G) (Range ρ e), ∃ a : K, f = a • 1 := by
  apply (IdempotentCornerScalarsR2.scalar_corner_iff (K := K)
    (moduleEnd ρ e) (moduleEnd_idempotent ρ e he)).mp
  intro c
  let φ := Representation.IntertwiningMap.equivAlgEnd ρ
  let E := cornerCongr φ.toRingEquiv e he
  obtain ⟨a, ha⟩ := hscalar (E.symm c)
  refine ⟨a, ?_⟩
  calc
    c.val = φ (E.symm c).val := (congrArg Subtype.val (E.apply_symm_apply c)).symm
    _ = φ (a • e) := congrArg φ ha
    _ = a • moduleEnd ρ e := φ.toLinearEquiv.map_smul a e

/-- Express the conclusion as literal self-intertwiners of the actual
restricted group representation, the scalar-End hypothesis for the
independent absolute-irreducibility argument. -/
theorem rangeIntertwiner_scalar_of_corner_scalar
    (hscalar : ∀ c : he.Corner, ∃ a : K, c.val = a • e) :
    ∀ f : Representation.IntertwiningMap (rangeRepresentation ρ e) (rangeRepresentation ρ e),
      ∃ a : K, f = a • 1 := by
  intro f
  let E := GroupAlgebraRepresentation.moduleEquiv
    (K := K) (G := G) (M := Range ρ e)
  let g : Module.End (MonoidAlgebra K G) (Range ρ e) :=
    E.conjRingEquiv (Representation.IntertwiningMap.equivAlgEnd (rangeRepresentation ρ e) f)
  obtain ⟨a, ha⟩ := rangeEnd_scalar_of_corner_scalar ρ e he hscalar g
  refine ⟨a, ?_⟩
  ext x
  exact congrArg Subtype.val (LinearMap.congr_fun ha x)

/-- Finite dimensionality of the original space passes through the actual
injective range inclusion, independently of any corner dimension claim. -/
theorem range_finiteDimensional [FiniteDimensional K V] : FiniteDimensional K (Range ρ e) :=
  FiniteDimensional.of_injective (rangeEmbedding ρ e) (rangeEmbedding_injective ρ e)

/-- A nonzero original intertwiner has a nonzero actual range. -/
theorem range_nontrivial (hne : e ≠ 0) : Nontrivial (Range ρ e) := by
  apply Submodule.nontrivial_iff_ne_bot.mpr
  intro hz
  have hz' : moduleEnd ρ e = 0 := (LinearMap.range_eq_bot (f := moduleEnd ρ e)).mp hz
  exact hne ((Representation.IntertwiningMap.equivAlgEnd ρ).injective
    (hz'.trans (map_zero (Representation.IntertwiningMap.equivAlgEnd ρ)).symm))

end Feit.RepresentationIdempotentCornerR2
