import Feit.JordanStringMatrixReindexR3
import Feit.CenteredUnipotentHeisenbergR2
import Feit.InductionTransport

/-! Reordering actual equal-length strings transports the literal linear
U1/U2, their trace character, the constructed unique Heisenberg irreducible,
and its genuine finite induced character. No character equality is assumed. -/

noncomputable section
namespace Feit.JordanStringLinearCharactersR3
open CenteredJordanSumR2 JordanStringMatrixReindexR3 CenteredUnipotentHeisenbergR2

variable (K : Type*) [Field K] [Finite K]
    {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (lengths : S → ℕ) (lengths' : T → ℕ) (e : T ≃ S)
    (hlen : ∀ t, lengths' t = lengths (e t))

abbrev upperEquiv : upper K lengths' ≃* upper K lengths :=
  filtrationEquiv K lengths lengths' e hlen 1 (by decide)

theorem normal_mem_iff (u : upper K lengths') :
    upperEquiv K lengths lengths' e hlen u ∈ normal K lengths ↔ u ∈ normal K lengths' :=
  unit_mem_iff K lengths lengths' e hlen 2 (by decide) u.val

def normalEquiv : normal K lengths' ≃* normal K lengths :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (upperEquiv K lengths lengths' e hlen)
    (normal_mem_iff K lengths lengths' e hlen)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem theta_transport (v : normal K lengths') :
    theta K lengths p (normalEquiv K lengths lengths' e hlen v) = theta K lengths' p v := by
  apply Units.ext
  change (WeightedUnipotentThetaInvarianceR2.normalTheta p (weights lengths)
      (shiftOperator lengths K) (shiftOperator_mem_grade lengths K)
      (normalEquiv K lengths lengths' e hlen v) : ℂ) =
    (WeightedUnipotentThetaInvarianceR2.normalTheta p (weights lengths')
      (shiftOperator lengths' K) (shiftOperator_mem_grade lengths' K) v : ℂ)
  rw [WeightedUnipotentThetaInvarianceR2.normalTheta_apply,
    WeightedUnipotentThetaInvarianceR2.normalTheta_apply]
  congr 2
  exact trace_shift_sub_one K lengths lengths' e hlen v.val.val

theorem eta_transport (u : upper K lengths') :
    eta K lengths p (upperEquiv K lengths lengths' e hlen u) = eta K lengths' p u :=
  FiniteHeisenbergIsomorphismR3.compatible_characters_apply
    (normal K lengths') (normal K lengths) (upperEquiv K lengths lengths' e hlen)
    (normal_mem_iff K lengths lengths' e hlen)
    (theta K lengths' p) (theta K lengths p) (theta_transport K lengths lengths' e hlen p)
    (theta_invariant K lengths' p) (commutator_mem_normal K lengths') (theta_radical K lengths' p)
    (theta_invariant K lengths p) (commutator_mem_normal K lengths) (theta_radical K lengths p) u

theorem induced_transport (g : (Matrix (Index lengths') (Index lengths') K)ˣ) :
    inducedCharacterFunction (upper K lengths) (eta K lengths p)
        (unitEquiv K lengths lengths' e hlen g) =
      inducedCharacterFunction (upper K lengths') (eta K lengths' p) g := by
  have h := InductionTransport.induced (unitEquiv K lengths lengths' e hlen)
    (upper K lengths') (upper K lengths) (unit_mem_iff K lengths lengths' e hlen 1 (by decide))
    (eta K lengths p) g
  have hh : (fun u => eta K lengths p
      (InductionTransport.subgroupEquiv (unitEquiv K lengths lengths' e hlen)
        (upper K lengths') (upper K lengths) (unit_mem_iff K lengths lengths' e hlen 1 (by decide)) u)) =
      (eta K lengths' p : upper K lengths' → ℂ) := by
    funext u
    exact eta_transport K lengths lengths' e hlen p u
  rw [hh] at h
  exact h.symm

end Feit.JordanStringLinearCharactersR3
