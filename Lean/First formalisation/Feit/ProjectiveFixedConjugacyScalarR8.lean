import Feit.ProjectiveMatrixFixedFiniteR7
import Feit.ProjectiveDiagonalMultiplicityR8

/-! A rational projective conjugacy has a genuinely fixed GL lift. For two
fixed actual matrices its scalar discrepancy is fixed by the exact signed-q
scalar action. This is input-free and retains the full original matrices. -/
noncomputable section
open scoped Classical
namespace Feit.ProjectiveFixedConjugacyScalarR8
open Matrix FullProjectiveCentralizerR6 ProjectiveMatrixFixedFiniteR7
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerFixedDeterminantR7
open FiniteFieldFixedMatricesR3 ProjectiveMatrixFrobeniusR7
variable (L I : Type*) [Field L] [Fintype I] [DecidableEq I] [Nonempty I]

theorem fixed_intertwiner_scalar (T : MulAut (GeneralLinearGroup I L))
    (phi : MulAut Lˣ) (hscalar : ∀c,T (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar I (phi c))
    (s t g : GeneralLinearGroup I L) (hs : T s=s) (ht : T t=t) (hg : T g=g)
    (he : ProjGenLinGroup.mk g*ProjGenLinGroup.mk s*(ProjGenLinGroup.mk g)⁻¹=ProjGenLinGroup.mk t) :
    ∃c : Lˣ,phi c=c ∧ g*s=GeneralLinearGroup.scalar I c*t*g := by
  have he' : ProjGenLinGroup.mk (g*s*g⁻¹)=ProjGenLinGroup.mk t := by
    simpa only [map_mul,map_inv] using he
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he'
  have hfa := congrArg T ha
  simp only [map_mul,map_inv,hscalar,hs,ht,hg] at hfa
  have hfix : phi a=a := scalar_injective L I (mul_left_cancel (hfa.trans ha.symm))
  refine ⟨a⁻¹,by rw [map_inv,hfix],?_⟩
  calc
    g*s=(g*s*g⁻¹)*g := by group
    _=(t*(GeneralLinearGroup.scalar I a)⁻¹)*g := by rw [←ha]; group
    _=t*GeneralLinearGroup.scalar I a⁻¹*g := by rw [map_inv]
    _=GeneralLinearGroup.scalar I a⁻¹*t*g := by rw [GeneralLinearGroup.scalar_commute]

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem rational_intertwiner_scalar (e : Equiv.Perm I) (b : Bool)
    (s t : GeneralLinearGroup I L)
    (hs : ambient I L e b (qFrobeniusEquiv F L) s=s)
    (ht : ambient I L e b (qFrobeniusEquiv F L) t=t)
    (x : ProjGenLinGroup I L) (hx : action I L e b (qFrobeniusEquiv F L) x=x)
    (he : x*ProjGenLinGroup.mk s*x⁻¹=ProjGenLinGroup.mk t) :
    ∃c : Lˣ,scalarAction L b (qFrobeniusEquiv F L) c=c ∧
      ∃g : GeneralLinearGroup I L,ambient I L e b (qFrobeniusEquiv F L) g=g ∧
        ProjGenLinGroup.mk g=x ∧ g*s=GeneralLinearGroup.scalar I c*t*g := by
  obtain ⟨g,hg,hproj⟩ := exists_fixed_lift I L F e b x hx
  obtain ⟨c,hc,hrel⟩ := fixed_intertwiner_scalar L I
    (ambient I L e b (qFrobeniusEquiv F L)) (scalarAction L b (qFrobeniusEquiv F L))
    (ambient_scalar I L e b _) s t g hs ht hg (by simpa only [hproj] using he)
  exact ⟨c,hc,g,hg,hproj,hrel⟩

theorem optional_multiplicity (e : Equiv.Perm I) (unitary : Bool)
    (lam : I→Lˣ) (b : Bool) (sigma : L≃+*L)
    (hs : ambient I L e unitary (qFrobeniusEquiv F L) (ProjectiveDiagonalCentralizerR6.diagonalUnit L I lam)=ProjectiveDiagonalCentralizerR6.diagonalUnit L I lam)
    (ht : ambient I L e unitary (qFrobeniusEquiv F L)
      (StandardUnitaryMatrixActionsR7.matrixAction L sigma b (ProjectiveDiagonalCentralizerR6.diagonalUnit L I lam))=
      StandardUnitaryMatrixActionsR7.matrixAction L sigma b (ProjectiveDiagonalCentralizerR6.diagonalUnit L I lam))
    (x : ProjGenLinGroup I L) (hx : action I L e unitary (qFrobeniusEquiv F L) x=x)
    (he : x*ProjGenLinGroup.mk (ProjectiveDiagonalCentralizerR6.diagonalUnit L I lam)*x⁻¹=
      ProjGenLinGroup.mk (StandardUnitaryMatrixActionsR7.matrixAction L sigma b (ProjectiveDiagonalCentralizerR6.diagonalUnit L I lam))) :
    ∃c : Lˣ,scalarAction L unitary (qFrobeniusEquiv F L) c=c ∧
      ∀y,ProjectiveDiagonalCentralizerR6.multiplicity L I lam
        (c*ScalarLabelOptionalFieldR7.unitAction L b sigma y)=
          ProjectiveDiagonalCentralizerR6.multiplicity L I lam y := by
  obtain ⟨c,hc,g,_,_,hg⟩ := rational_intertwiner_scalar L I F e unitary _ _ hs ht x hx he
  exact ⟨c,hc,ProjectiveDiagonalMultiplicityR8.optional_intertwiner L I lam b sigma g c hg⟩

end Feit.ProjectiveFixedConjugacyScalarR8
