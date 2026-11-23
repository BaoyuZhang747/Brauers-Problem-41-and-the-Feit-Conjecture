import Feit.TrialityTrivialKernelSupportLineR56
import Feit.CoinducedSupportBasisR17

/-! A full basis of the SAME literal trivial-source endomorphism space,
indexed by every actual subgroup double coset. Retained decomposition supplies
spanning; the new proved delta support lines supply its generators. No dimension,
spanning or abstract support-presentation hypothesis is supplied. The original
triality relative Weyl/Tits dictionary and normalization remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialKernelFullBasisR56
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open TrialityTrivialKernelCoordinatesR56 TrialityTrivialKernelSupportLineR56
open CoinducedDoubleCosetDecompositionR16
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {G : Type*} [Group G] (P : Subgroup G) [P.FiniteIndex] [Finite G]
local notation "V" => Fin 1 → ℂ
local notation "X" => Representation.trivial ℂ P V
local notation "R" => coind P.subtype X
local notation "End" => IntertwiningMap R R

def cellGenerator (c : Cell P) : End := deltaOperator P c.out

theorem cellGenerator_ne_zero (c : Cell P) : cellGenerator P c ≠ 0 :=
  delta_ne_zero P c.out

theorem cellGenerator_support (c : Cell P) (x : G) (v : V)
    (hx : cellOf P x ≠ c) : kernel P X (cellGenerator P c) x v = 0 := by
  change kernel P X (deltaOperator P c.out) x v = 0
  rw [kernel_delta]
  have hc : cellOf P c.out = c := Quotient.out_eq c
  rw [hc, if_neg hx, zero_smul]

theorem cellGenerator_line (c : Cell P) (A : End)
    (hA : ∀ x v, cellOf P x ≠ c → kernel P X A x v = 0) :
    A = (scalarKernel P A).val c.out • cellGenerator P c := by
  apply support_line P c.out A
  intro v x hx
  apply hA x v
  intro hxc
  apply hx
  apply (cell_eq_iff P x c.out).mp
  exact hxc.trans (Quotient.out_eq c).symm

/-- All actual cells, with no discarded components and no supplied basis. -/
def basis : Module.Basis (Cell P) ℂ End := by
  classical
  let s := (Finset.univ : Finset (Cell P))
  let B : s → End := fun c => cellGenerator P c.val
  let b := CoinducedSupportBasisR17.basis P X s B
    (fun c => cellGenerator_ne_zero P c.val)
    (fun c => cellGenerator_support P c.val)
    (fun c A hA => ⟨(scalarKernel P A).val c.val.out, cellGenerator_line P c.val A hA⟩)
    (by intro c hc; exact False.elim (hc (Finset.mem_univ c)))
  exact b.reindex (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))

theorem basis_apply (c : Cell P) : basis P c = cellGenerator P c := by
  unfold basis
  rw [Module.Basis.reindex_apply, CoinducedSupportBasisR17.basis_apply]
  rfl

theorem reconstruction (A : End) :
    ∑ c : Cell P, (basis P).equivFun A c • cellGenerator P c = A := by
  simpa only [basis_apply] using Module.Basis.sum_equivFun (basis P) A

end Feit.TrialityTrivialKernelFullBasisR56
