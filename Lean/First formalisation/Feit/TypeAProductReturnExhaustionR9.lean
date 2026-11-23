import Feit.TypeAProductNativeExhaustionR9

/-! The native source cokernel exhausts all diagonal points fixed by the
literal reversed return of the actual LEFT matrix word. Reconstruction uses
only forward arrows, each preserving the actual diagonal subgroup. No old
source-return, all-stable-torus or published-character recognition is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductReturnExhaustionR9
open Matrix CycleFactorReversalR9 TypeAProjectiveOppositeCycleR8
open TypeAProjectiveFactorReversalR9 TypeAProjectiveLeftParameterR9
open TypeAProjectiveDiagonalEmbeddingR8 TypeAProductNativeMatrixR9
open TypeAProductNativeExhaustionR9 TypeAProductLatticePointsR9
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem forward_diagonal (A : ℕ→MulAut (ProjGenLinGroup I L))
    (hA : ∀i g,g∈diagonalSubgroup I L→A i g∈diagonalSubgroup I L)
    (n : ℕ) (s : ProjGenLinGroup I L) (hs : s∈diagonalSubgroup I L) :
    forwardAction I L A n s∈diagonalSubgroup I L := by
  induction n with
  | zero => exact hs
  | succ n ih => exact hA n _ ih

theorem reversed_step_diagonal (r : ℕ) (A : Index r→MulAut (ProjGenLinGroup I L))
    (hA : ∀j g,g∈diagonalSubgroup I L→A j g∈diagonalSubgroup I L)
    (i : ℕ) (s : ProjGenLinGroup I L) (hs : s∈diagonalSubgroup I L) :
    rightSteps r I L (reverse r A) i s∈diagonalSubgroup I L := by
  unfold rightSteps
  split_ifs with hi
  · exact hA _ s hs
  · exact hs

theorem parameter_diagonal (r : ℕ) (A : Index r→MulAut (ProjGenLinGroup I L))
    (hA : ∀j g,g∈diagonalSubgroup I L→A j g∈diagonalSubgroup I L)
    (s : ProjGenLinGroup I L)
    (hfix : returnAction I L (rightSteps r I L (reverse r A)) (A 0) r s=s)
    (hs : s∈diagonalSubgroup I L) (j : Index r) :
    (parameter r I L A s hfix).val j∈diagonalSubgroup I L := by
  rw [parameter_coordinate]
  exact forward_diagonal I L _ (reversed_step_diagonal I L r A hA) _ s hs

variable [IsAlgClosed L]
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k) (b : Bool)
variable (psi : SourceFiniteFieldConventionR5.Convention L p)
variable (r : ℕ) (a : Index r→Equiv.Perm I)
local notation "A" => leftArrows I p k b L r a
local notation "H" => LangFixedTransporterR3.fixedSubgroup
  (returnAction I L (rightSteps r I L (reverse r A)) (A 0) r)

theorem returnPoint_diagonal (i₀ : I)
    (x : Cokernel (Index r) I (TypeAProjectiveDualWordR9.successor r) a p k b) :
    (returnPoint I p k hk b L psi r a i₀ x).val∈diagonalSubgroup I L :=
  matrixPoint_diagonal (Index r) I (TypeAProjectiveDualWordR9.successor r) a
    p k hk b L psi i₀ x 0

theorem returnPoint_exhaustive (i₀ : I) (s : H)
    (hs : s.val∈diagonalSubgroup I L) :
    ∃x,returnPoint I p k hk b L psi r a i₀ x=s := by
  let z := (TypeAProjectiveLeftFixedR9.fixedEquiv r I L A).symm s
  have hz (j : Index r) : z.val j∈diagonalSubgroup I L := by
    change (parameter r I L A s.val s.property).val j∈diagonalSubgroup I L
    exact parameter_diagonal I L r A
      (fun j g hg=>action_preserves_diagonal I L (a j).symm b (iterateFrobeniusEquiv L p k) g hg)
      s.val s.property hs j
  obtain ⟨x,hx⟩ := leftPoint_exhaustive I p k hk b L psi r a i₀ z hz
  refine ⟨x,?_⟩
  change TypeAProjectiveLeftFixedR9.fixedEquiv r I L A (leftPoint I p k hk b L psi r a i₀ x)=s
  rw [hx]
  exact (TypeAProjectiveLeftFixedR9.fixedEquiv r I L A).apply_symm_apply s

def returnFixedEquiv (i₀ : I) :
    Cokernel (Index r) I (TypeAProjectiveDualWordR9.successor r) a p k b ≃
      {s : H // s.val∈diagonalSubgroup I L} :=
  Equiv.ofBijective
    (fun x=>⟨returnPoint I p k hk b L psi r a i₀ x,
      returnPoint_diagonal I L p k hk b psi r a i₀ x⟩)
    ⟨fun _ _ h=>returnPoint_injective I p k hk b L psi r a i₀ (congrArg Subtype.val h),by
      intro s
      obtain ⟨x,hx⟩ := returnPoint_exhaustive I L p k hk b psi r a i₀ s.val s.property
      exact ⟨x,Subtype.ext hx⟩⟩

end Feit.TypeAProductReturnExhaustionR9
