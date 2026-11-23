import Feit.ConductorWidthSimpleAction
import Feit.ConductorWidthUnitaryCentralNormalizer
import Feit.ConductorWidthUnitaryPointFaithful
import Feit.ConductorWidthUnitaryRootConsequences

/-! Simplicity of the actual SU3 for the manuscript primes, from explicit
root generation and the literal faithful doubly transitive action. -/
noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg
variable (q : ℕ) [Fact q.Prime]

theorem reversing_simple (hq : Admissible q) : IsSimpleGroup (reversingSU3 q) := by
  letI : FaithfulSMul (reversingSU3 q) (ProjectivePoint q) := projective_faithful q hq
  letI : Group.IsPerfect (reversingSU3 q) := reversing_perfect q hq
  have hn : reversingHeisenberg q hq (centralGenerator q).val ≠ 1 := by
    intro h
    apply centralGenerator_ne_one q
    apply reversingHeisenberg_injective q hq
    simpa using h
  letI : Nontrivial (reversingSU3 q) :=
    ⟨⟨reversingHeisenberg q hq (centralGenerator q).val, 1, hn⟩⟩
  apply ConductorWidth.simple_of_double_transitive_roots
    (none : ProjectivePoint q)
    (exists_projective_base_transporter q hq)
    (exists_projective_stabilizer_transporter q hq)
    (centralRootImage q hq) (centralRootImage_isMulCommutative q hq)
    (infinity_stabilizer_le_normalizer q hq)
  · apply normal_eq_top_of_central_generator q hq
    exact Subgroup.subset_normalClosure (central_generator_mem_image q hq)
  · exact Group.IsPerfect.commutator_eq_top

theorem specialUnitary_simple (hq : Admissible q) : IsSimpleGroup (SU3 q) := by
  letI := reversing_simple q hq
  exact (reversingEquiv q).symm.isSimpleGroup

end Feit.ConductorWidthUnitary
