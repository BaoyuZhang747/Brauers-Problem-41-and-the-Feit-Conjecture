import Feit.NormalPSubgroupFixedSpaceR6
import Feit.StandardUnitaryNaturalIrreducibilityR6
import Feit.MatrixGeneralLinearPCoreR6
import Feit.NormalPCoreR6

/-! The defining-characteristic p-core of the literal identity-Gram GU is
trivial, in every dimension and over every finite base field. The natural
module fixed-space argument uses the proved concrete unitary irreducibility;
there is no simplicity or group-classification input. -/

noncomputable section
namespace Feit.StandardUnitaryPCoreR6
open CenteredStandardUnitaryGroupR3 StandardUnitaryNaturalIrreducibilityR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)
  (p : ℕ) [Fact p.Prime] [CharP F p]

theorem normal_p_subgroup_eq_bot (P : Subgroup (standardGU F K hquad n))
    [P.Normal] (hP : IsPGroup p P) : P=⊥ := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  by_cases hn : Nonempty (Fin n)
  · letI : Nonempty (Fin n) := hn
    exact NormalPSubgroupFixedSpaceR6.normal_p_subgroup_eq_bot
      (natural F K hquad n) p (natural_injective F K hquad n)
      (natural_irreducible F K hquad n) P hP
      (MatrixGeneralLinearPCoreR6.natural_module_card_dvd K (Fin n) p)
  · letI : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    apply (Subgroup.eq_bot_iff_forall P).mpr
    intro a _
    exact Subsingleton.elim a 1

theorem pCore_eq_bot : NormalPCoreR6.pCore p (standardGU F K hquad n)=⊥ :=
  normal_p_subgroup_eq_bot F K hquad n p _ (NormalPCoreR6.pCore_isPGroup p _)

end Feit.StandardUnitaryPCoreR6
