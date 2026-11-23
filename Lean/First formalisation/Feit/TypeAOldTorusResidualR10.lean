import Feit.ClassicalDiagonalTorusCoordinatesR7
import Feit.TypeAMonomialTorusChartsR9
import Feit.TypeARecursiveLeviFramesR9

/-! WORK ONLY. An arbitrary old torus pair determines a genuine monomial
frame residual, including its possible diagonal factor. The proof uses every
algebraic-closure unit tuple in the old torus equation. It does not replace
that equation by a stronger frame equation with diagonal factor equal to1,
or assert exhaustive paired-domain/source recognition. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldTorusResidualR10
open Matrix ProjectiveDiagonalCentralizerR6 MatrixPermutationConjugationR3
open ClassicalBlockRationalDLInterfaceR7 GeneralLinearWeightCentralizerR6
open StandardUnitaryMatrixActionsR7 WeightCentralizerFrobeniusPowerR6

variable (L : Type) [Field L] [IsAlgClosed L] (n : ℕ)

private theorem exists_unit_ne_one : ∃u : Lˣ, u≠1 := by
  obtain ⟨a,ha⟩ := (show Finset L from {0,1}).exists_notMem
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  refine ⟨Units.mk0 a ha.1,?_⟩
  intro h
  exact ha.2 (congrArg (fun u : Lˣ=>(u:L)) h)

/-- Commuting with all geometric diagonal points forces literal diagonal coordinates. -/
theorem exists_diagonal_of_commutes (g : GeneralLinearGroup (Fin n) L)
    (hg : ∀t : Fin n→Lˣ, g*diagonalUnit L (Fin n) t=diagonalUnit L (Fin n) t*g) :
    ∃d : Fin n→Lˣ, g=diagonalUnit L (Fin n) d := by
  apply ClassicalDiagonalTorusCoordinatesR7.exists_diagonal L n g
  apply (mem_centralizer (Fin n) (fun i=>(i.val:ℤ)) L g).mpr
  intro i j hij
  have hne : i≠j := fun h=>hij (congrArg (fun i : Fin n=>(i.val:ℤ)) h)
  obtain ⟨a,ha⟩ := exists_unit_ne_one L
  let t : Fin n→Lˣ := fun h=>if h=i then a else 1
  have hc : g∈Subgroup.centralizer {diagonalUnit L (Fin n) t} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact hg t
  apply (mem_ordinaryCentralizer_iff_entries L (Fin n) t g).mp hc i j
  simpa only [t,if_pos rfl,if_neg (Ne.symm hne)] using ha

/-- The residual permutation is recovered without dropping the diagonal factor. -/
theorem exists_monomial_of_diagonal_action (R : GeneralLinearGroup (Fin n) L)
    (v : Equiv.Perm (Fin n))
    (hR : ∀t : Fin n→Lˣ, R*diagonalUnit L (Fin n) t*R⁻¹=
      diagonalUnit L (Fin n) (fun i=>t (v.symm i))) :
    ∃d : Fin n→Lˣ, R=diagonalUnit L (Fin n) d*permutationUnit L v := by
  let P := permutationUnit L v
  let g := P⁻¹*R
  have hp (t : Fin n→Lˣ) : P*diagonalUnit L (Fin n) t*P⁻¹=
      diagonalUnit L (Fin n) (fun i=>t (v.symm i)) :=
    TypeAMonomialTorusChartsR9.permutation_diagonal (Fin n) L v t
  have hc (t : Fin n→Lˣ) : g*diagonalUnit L (Fin n) t*g⁻¹=
      diagonalUnit L (Fin n) t := by
    calc
      _ = P⁻¹*(R*diagonalUnit L (Fin n) t*R⁻¹)*P := by dsimp [g]; group
      _ = P⁻¹*(P*diagonalUnit L (Fin n) t*P⁻¹)*P := by rw [hR,←hp]
      _ = _ := by group
  have hcomm (t : Fin n→Lˣ) : g*diagonalUnit L (Fin n) t=
      diagonalUnit L (Fin n) t*g := by
    have h := congrArg (fun z : GeneralLinearGroup (Fin n) L=>z*g) (hc t)
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using h
  obtain ⟨d,hd⟩ := exists_diagonal_of_commutes L n g hcomm
  refine ⟨fun i=>d (v.symm i),?_⟩
  calc
    R = P*g := by dsimp [g]; group
    _ = P*diagonalUnit L (Fin n) d := by rw [hd]
    _ = (P*diagonalUnit L (Fin n) d*P⁻¹)*P := by group
    _ = _ := by rw [hp]

variable (E v : Equiv.Perm (Fin n)) (b : Bool) (sigma : L≃+*L)

private theorem ambient_matrixAction (g : GeneralLinearGroup (Fin n) L) :
    ambient (Fin n) L E b sigma g =
      permutationUnit L E*matrixAction L sigma b g*(permutationUnit L E)⁻¹ := by
  rw [TypeARecursiveLeviFramesR9.ambient_eq_frobenius]
  cases b <;> rfl

private theorem matrixAction_diagonal (u : Fin n→Lˣ) :
    matrixAction L sigma b (diagonalUnit L (Fin n) u)=
      diagonalUnit L (Fin n) (fun i=>ScalarLabelOptionalFieldR7.unitAction L b sigma (u i)) := by
  have h := TypeAMonomialTorusChartsR9.word_diagonal (Fin n) L sigma.toRingHom b u
  rw [MatrixSemilinearBaseChangeR8.word_field] at h
  cases b <;> exact h

/-- Every unit tuple is tested, using only the actual field-point automorphism inverse. -/
theorem residual_of_torus_equation (C : GeneralLinearGroup (Fin n) L)
    (hC : ∀u : Fin n→Lˣ,
      ambient (Fin n) L E b sigma (C*diagonalUnit L (Fin n) u*C⁻¹)=
        C*diagonalUnit L (Fin n)
          (fun i=>ScalarLabelOptionalFieldR7.unitAction L b sigma (u (v.symm i)))*C⁻¹) :
    ∃d : Fin n→Lˣ,
      C⁻¹*permutationUnit L E*matrixAction L sigma b C=
        diagonalUnit L (Fin n) d*permutationUnit L v := by
  let R := C⁻¹*permutationUnit L E*matrixAction L sigma b C
  apply exists_monomial_of_diagonal_action L n R v
  intro t
  have hh := hC (fun i=>(ScalarLabelOptionalFieldR7.unitAction L b sigma).symm (t i))
  rw [ambient_matrixAction,map_mul,map_mul,map_inv,matrixAction_diagonal] at hh
  simp only [MulEquiv.apply_symm_apply] at hh
  calc
    R*diagonalUnit L (Fin n) t*R⁻¹ =
        C⁻¹*(permutationUnit L E*(matrixAction L sigma b C*
          diagonalUnit L (Fin n) t*(matrixAction L sigma b C)⁻¹)*
            (permutationUnit L E)⁻¹)*C := by dsimp [R]; group
    _ = C⁻¹*(C*diagonalUnit L (Fin n) (fun i=>t (v.symm i))*C⁻¹)*C := by rw [hh]
    _ = _ := by group

variable (F : Type) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

private theorem diagonalFrobenius_unitAction (u : Fin n→Lˣ) :
    diagonalFrobenius F L n v b u=
      fun i=>ScalarLabelOptionalFieldR7.unitAction L b (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L)
        (u (v.symm i)) := by
  cases b <;> rfl

variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)

/-- The arbitrary old primal torus has an actual, possibly nontrivial diagonal residual. -/
theorem primal_residual : ∃d : Fin D.n→Lˣ,
    T.primalConjugator⁻¹*permutationUnit L D.permutation*
      matrixAction L (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) D.graph T.primalConjugator=
        diagonalUnit L (Fin D.n) d*permutationUnit L T.permutation := by
  apply residual_of_torus_equation L D.n D.permutation T.permutation D.graph
    (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) T.primalConjugator
  intro u
  simpa only [matrixFrobenius,diagonalFrobenius_unitAction] using T.primal_equation u

/-- The arbitrary old dual torus retains both inverse permutations and its own residual. -/
theorem dual_residual : ∃d : Fin D.n→Lˣ,
    T.dualConjugator⁻¹*permutationUnit L D.permutation.symm*
      matrixAction L (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) D.graph T.dualConjugator=
        diagonalUnit L (Fin D.n) d*permutationUnit L T.permutation.symm := by
  apply residual_of_torus_equation L D.n D.permutation.symm T.permutation.symm D.graph
    (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) T.dualConjugator
  intro u
  simpa only [matrixFrobenius,diagonalFrobenius_unitAction] using T.dual_equation u

end Feit.TypeAOldTorusResidualR10
