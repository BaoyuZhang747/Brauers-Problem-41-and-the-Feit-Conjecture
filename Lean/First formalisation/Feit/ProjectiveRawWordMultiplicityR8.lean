import Feit.ProjectiveFixedConjugacyScalarR8

/-! Raw whole optional graph/coefficient words commute with actual monomial
signed-q Frobenius. Rational conjugacy in the inverse-pullback orientation
therefore gives actual fixed-scalar eigenmultiplicity invariance. -/
noncomputable section
open scoped Classical
namespace Feit.ProjectiveRawWordMultiplicityR8
open Matrix ProjectiveMatrixFrobeniusR7 WeightCentralizerFrobeniusPowerR6
open FiniteFieldFixedMatricesR3 StandardUnitaryMatrixActionsR7
open ProjectiveDiagonalCentralizerR6 WeightCentralizerFixedDeterminantR7
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

def raw (b : Bool) (sigma : L≃+*L) : MulAut (ProjGenLinGroup I L) :=
  automorphismHom I L (matrixAction L sigma b)

theorem raw_mk (b : Bool) (sigma : L≃+*L) (g : GeneralLinearGroup I L) :
    raw I L b sigma (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (matrixAction L sigma b g) :=
  automorphismHom_mk I L _ g

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

theorem matrix_commute (e : Equiv.Perm I) (unitary b : Bool) (sigma : L≃+*L) :
    Function.Commute (ambient I L e unitary (qFrobeniusEquiv F L)) (matrixAction L sigma b) := by
  cases unitary <;> cases b <;> intro g <;> apply Units.ext <;> ext i j
  all_goals
    change qFrobeniusEquiv F L (sigma _) = sigma (qFrobeniusEquiv F L _)
    rw [qFrobeniusEquiv_apply,qFrobeniusEquiv_apply,map_pow]

theorem projective_commute (e : Equiv.Perm I) (unitary b : Bool) (sigma : L≃+*L) :
    Function.Commute (action I L e unitary (qFrobeniusEquiv F L)) (raw I L b sigma) := by
  intro x
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [raw_mk,action_mk,action_mk,raw_mk]
  exact congrArg ProjGenLinGroup.mk (matrix_commute I L F e unitary b sigma g)

theorem inverse_conjugacy_forward {G : Type*} [Group G] (T A : MulAut G)
    (hcomm : Function.Commute T A) (s x : G) (hx : T x=x)
    (he : x*s*x⁻¹=A.symm s) :
    ∃y : G,T y=y ∧ y*s*y⁻¹=A s := by
  have h := congrArg A he
  simp only [map_mul,map_inv,MulEquiv.apply_symm_apply] at h
  refine ⟨(A x)⁻¹,?_,?_⟩
  · rw [map_inv,hcomm,hx]
  · calc
      (A x)⁻¹*s*((A x)⁻¹)⁻¹=
          (A x)⁻¹*(A x*A s*(A x)⁻¹)*((A x)⁻¹)⁻¹ :=
        congrArg (fun z => (A x)⁻¹*z*((A x)⁻¹)⁻¹) h.symm
      _=A s := by group

variable [Nonempty I] [IsAlgClosed L]

theorem multiplicity_of_inverse_conjugacy (e : Equiv.Perm I) (unitary : Bool)
    (lam : I→Lˣ) (b : Bool) (sigma : L≃+*L)
    (hs : ambient I L e unitary (qFrobeniusEquiv F L) (diagonalUnit L I lam)=diagonalUnit L I lam)
    (x : ProjGenLinGroup I L) (hx : action I L e unitary (qFrobeniusEquiv F L) x=x)
    (he : x*ProjGenLinGroup.mk (diagonalUnit L I lam)*x⁻¹=
      (raw I L b sigma).symm (ProjGenLinGroup.mk (diagonalUnit L I lam))) :
    ∃c : Lˣ,scalarAction L unitary (qFrobeniusEquiv F L) c=c ∧
      ∀y,multiplicity L I lam (c*ScalarLabelOptionalFieldR7.unitAction L b sigma y)=multiplicity L I lam y := by
  obtain ⟨y,hy,hconj⟩ := inverse_conjugacy_forward
    (action I L e unitary (qFrobeniusEquiv F L)) (raw I L b sigma)
    (projective_commute I L F e unitary b sigma) _ x hx he
  rw [raw_mk] at hconj
  exact ProjectiveFixedConjugacyScalarR8.optional_multiplicity L I F e unitary lam b sigma hs
    ((matrix_commute I L F e unitary b sigma _).trans (congrArg (matrixAction L sigma b) hs))
    y hy hconj

end Feit.ProjectiveRawWordMultiplicityR8
