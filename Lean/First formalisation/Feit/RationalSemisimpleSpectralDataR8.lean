import Feit.SpectralMultiplicityScalarLabelsR8
import Feit.ProjectiveMatrixFixedFiniteR7
import Feit.SourceOptionalWordMatrixR8
import Feit.ScalarLabelSemilinearMatchingR7

/-! A rational semisimple projective matrix has an actual Frobenius-fixed
semisimple GL lift. Its genuine diagonal eigenvalue multiset is invariant
under the original signed scalar Frobenius. The common-level and scalar-label
construction is consequently applicable without Green or Jordan inputs.
No rational transporter between different fixed matrices is assumed here. -/
noncomputable section
open scoped Classical
namespace Feit.RationalSemisimpleSpectralDataR8
open Matrix ProjectiveDiagonalCentralizerR6 MatrixPermutationConjugationR3
open StandardUnitaryMatrixActionsR7 WeightCentralizerFrobeniusPowerR6
open WeightCentralizerFixedDeterminantR7 SourceOptionalWordMatrixR8
open ScalarLabelSemilinearMatchingR7 ProjectiveMatrixFrobeniusR7
open FiniteFieldFixedMatricesR3 FiniteTorusCharacterFourierR3

variable (L I : Type*) [Field L] [Fintype I] [DecidableEq I]

theorem diagonal_mul_scalar (lam : I→Lˣ) (a : Lˣ) :
    diagonalUnit L I (fun i => lam i*a)=diagonalUnit L I lam*GeneralLinearGroup.scalar I a := by
  apply Units.ext
  ext i j
  change (Matrix.diagonal (fun i => ((lam i*a:Lˣ):L))) i j=
    (Matrix.diagonal (fun i => (lam i:L))*Matrix.diagonal (fun _ : I => (a:L))) i j
  rw [Matrix.diagonal_mul_diagonal]
  rfl

theorem fixed_conjugate_matching (e : Equiv.Perm I) (b : Bool) (sigma : L≃+*L)
    (k : GeneralLinearGroup I L) (lam : I→Lˣ)
    (hfixed : ambient I L e b sigma (k*diagonalUnit L I lam*k⁻¹)=k*diagonalUnit L I lam*k⁻¹) :
    ∃p : Equiv.Perm I,∀i,lam (p i)=scalarAction L b sigma (lam i) := by
  let t := k⁻¹*permutationUnit L e*matrixAction L sigma b k
  have ht : t*matrixAction L sigma b (diagonalUnit L I lam)*t⁻¹=
      GeneralLinearGroup.scalar I (1:Lˣ)*diagonalUnit L I lam := by
    have hh := congrArg (fun g : GeneralLinearGroup I L => k⁻¹*g*k) hfixed
    rw [ambient_eq,map_mul,map_mul,map_inv] at hh
    simpa only [map_one,one_mul] using (show
      t*matrixAction L sigma b (diagonalUnit L I lam)*t⁻¹=diagonalUnit L I lam from by
        calc
          _=k⁻¹*(permutationUnit L e*
              (matrixAction L sigma b k*matrixAction L sigma b (diagonalUnit L I lam)*
                (matrixAction L sigma b k)⁻¹)*(permutationUnit L e)⁻¹)*k := by
            dsimp only [t]; group
          _=k⁻¹*(k*diagonalUnit L I lam*k⁻¹)*k := hh
          _=diagonalUnit L I lam := by group)
  obtain ⟨p,hp⟩ := exists_matching L I lam sigma b t 1 ht
  exact ⟨p,fun i => by simpa using hp i⟩

theorem fixed_conjugate_multiplicity (e : Equiv.Perm I) (b : Bool) (sigma : L≃+*L)
    (k : GeneralLinearGroup I L) (lam : I→Lˣ)
    (hfixed : ambient I L e b sigma (k*diagonalUnit L I lam*k⁻¹)=k*diagonalUnit L I lam*k⁻¹) :
    ∀x,multiplicity L I lam (scalarAction L b sigma x)=multiplicity L I lam x := by
  obtain ⟨p,hp⟩ := fixed_conjugate_matching L I e b sigma k lam hfixed
  exact matching_multiplicity L I lam (scalarAction L b sigma).toEquiv p hp

variable (F : Type*) [Field F] [Finite F] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem exists_fixed_diagonal_lift (e : Equiv.Perm I) (b : Bool)
    (s : ProjGenLinGroup I L)
    (hs : action I L e b (qFrobeniusEquiv F L) s=s)
    (hsemisimple : ∃k : GeneralLinearGroup I L,∃lam : I→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L I lam*k⁻¹)) :
    ∃k : GeneralLinearGroup I L,∃lam : I→Lˣ,
      ambient I L e b (qFrobeniusEquiv F L) (k*diagonalUnit L I lam*k⁻¹)=k*diagonalUnit L I lam*k⁻¹ ∧
      ProjGenLinGroup.mk (k*diagonalUnit L I lam*k⁻¹)=s ∧
      ∀x,multiplicity L I lam (scalarAction L b (qFrobeniusEquiv F L) x)=multiplicity L I lam x := by
  obtain ⟨k,lam,hk⟩ := hsemisimple
  obtain ⟨g,hg,hgs⟩ := ProjectiveMatrixFixedFiniteR7.exists_fixed_lift I L F e b s hs
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (hgs.trans hk)
  let mu : I→Lˣ := fun i => lam i*a⁻¹
  have hm : k*diagonalUnit L I mu*k⁻¹=g := by
    rw [show mu=(fun i => lam i*a⁻¹) from rfl,diagonal_mul_scalar]
    calc
      k*(diagonalUnit L I lam*GeneralLinearGroup.scalar I a⁻¹)*k⁻¹=
          k*diagonalUnit L I lam*(GeneralLinearGroup.scalar I a⁻¹*k⁻¹) := by group
      _=k*diagonalUnit L I lam*(k⁻¹*GeneralLinearGroup.scalar I a⁻¹) := by
        rw [GeneralLinearGroup.scalar_commute]
      _=(k*diagonalUnit L I lam*k⁻¹)*GeneralLinearGroup.scalar I a⁻¹ := by group
      _=g := by rw [←ha,map_inv]; group
  have hfix : ambient I L e b (qFrobeniusEquiv F L) (k*diagonalUnit L I mu*k⁻¹)=
      k*diagonalUnit L I mu*k⁻¹ := by rw [hm]; exact hg
  exact ⟨k,mu,hfix,(congrArg ProjGenLinGroup.mk hm).trans hgs,
    fixed_conjugate_multiplicity L I e b (qFrobeniusEquiv F L) k mu hfix⟩

end Feit.RationalSemisimpleSpectralDataR8
