import Feit.ProjectiveDiagonalMultiplicityR8
import Feit.FiniteTorusDualOrbitsR3

/-! An actual finite eigenvalue multiset invariant under a scalar automorphism
has a genuine matching permutation. Its positive finite order supplies one
common fixed torus containing every eigenvalue. No character or rational
conjugacy classification is used. -/
noncomputable section
open scoped Classical
namespace Feit.SpectralMultiplicityCommonLevelR8
open ProjectiveDiagonalCentralizerR6 ProjectiveDiagonalMultiplicityR8
open FiniteTorusCharacterFourierR3
variable (L I : Type*) [Field L] [Fintype I] [DecidableEq I]
  (phi : MulAut Lˣ) (lam : I→Lˣ)
  (hmu : ∀x,multiplicity L I lam (phi x)=multiplicity L I lam x)

def matching : Equiv.Perm I :=
  Equiv.ofFiberEquiv (fun x : Lˣ => Fintype.equivOfCardEq (show
    Fintype.card {i:I // phi (lam i)=x}=Fintype.card {i:I // lam i=x} from by
    change multiplicity L I (phi ∘ lam) x=multiplicity L I lam x
    calc
      _ = multiplicity L I lam (phi.symm x) := by
        have h := multiplicity_map L I lam phi.toEquiv (phi.symm x)
        change multiplicity L I (phi ∘ lam) (phi (phi.symm x))=_ at h
        rwa [MulEquiv.apply_symm_apply] at h
      _ = multiplicity L I lam x := by
        simpa only [MulEquiv.apply_symm_apply] using (hmu (phi.symm x)).symm))

theorem matching_spec (i : I) :
    lam (matching L I phi lam hmu i)=phi (lam i) :=
  Equiv.ofFiberEquiv_map _ i

theorem matching_power (r : ℕ) (i : I) :
    lam (((matching L I phi lam hmu)^r) i)=phi^[r] (lam i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,matching_spec L I phi lam hmu,ih,Function.iterate_succ_apply']

def commonLevel : ℕ := orderOf (matching L I phi lam hmu)

theorem commonLevel_pos : 0<commonLevel L I phi lam hmu := orderOf_pos _

theorem eigenvalue_mem (i : I) :
    lam i∈fixedTorus phi (commonLevel L I phi lam hmu) := by
  change phi^[commonLevel L I phi lam hmu] (lam i)=lam i
  rw [← matching_power L I phi lam hmu]
  simp only [commonLevel,pow_orderOf_eq_one,Equiv.Perm.one_apply]

include hmu in
theorem exists_commonLevel : ∃d:ℕ,0<d ∧ ∀i,lam i∈fixedTorus phi d :=
  ⟨commonLevel L I phi lam hmu,commonLevel_pos L I phi lam hmu,
    eigenvalue_mem L I phi lam hmu⟩

end Feit.SpectralMultiplicityCommonLevelR8
