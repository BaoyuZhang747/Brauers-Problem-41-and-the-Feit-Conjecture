import Feit.TypeALatticeProjectivePointsR8
import Feit.TypeAProjectiveTorusWordR8
import Feit.LangFixedTransporterR3

/-! The native difference-cokernel points are fixed by the actual signed
matrix-PGL Frobenius.  This is a constructed homomorphism into the fixed
group; injectivity, surjectivity and all-torus recognition remain separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALatticeProjectiveFixedR8
open TypeALatticeProjectivePointsR8 TypeADiagonalTorusRepresentationR8
open TypeAProjectiveDiagonalEmbeddingR8
variable (I : Type*) [Fintype I] [DecidableEq I] (e : Equiv.Perm I)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (b : Bool)
variable (L : Type*) [Field L] [IsAlgClosed L] [CharP L p]

theorem torusWord_eq_action (i₀ : I) (t : ProjectiveDiagonal I Lˣ) :
    torusWord I e p k b L i₀ t=
      quotientAction I L e.symm
        (ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k)) t := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range t
  rw [torusWord_representative,TypeAProjectiveTorusWordR8.quotientAction_power]

variable (hk : 0<k) (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem projectivePoint_fixed (i₀ : I) (x : Cokernel I e p k b) :
    ProjectiveMatrixFrobeniusR7.action I L e.symm b (iterateFrobeniusEquiv L p k)
      (projectivePoint I e p k hk b L psi i₀ x)=
      projectivePoint I e p k hk b L psi i₀ x := by
  change ProjectiveMatrixFrobeniusR7.action I L e.symm b (iterateFrobeniusEquiv L p k)
    (embedding I L (torusPoint I e p k hk b L psi i₀ x))=_
  rw [action_embedding,←torusWord_eq_action I e p k b L i₀,
    torusPoint_fixed]
  rfl

def fixedPointHom (i₀ : I) :
    Multiplicative (Cokernel I e p k b)→*
      LangFixedTransporterR3.fixedSubgroup
        (ProjectiveMatrixFrobeniusR7.action I L e.symm b (iterateFrobeniusEquiv L p k)) where
  toFun x := ⟨projectivePoint I e p k hk b L psi i₀ x.toAdd,
    projectivePoint_fixed I e p k b L hk psi i₀ x.toAdd⟩
  map_one' := by
    apply Subtype.ext
    change embedding I L (torusPoint I e p k hk b L psi i₀ 0)=1
    rw [torusPoint_zero,map_one]
  map_mul' x z := by
    apply Subtype.ext
    change embedding I L (torusPoint I e p k hk b L psi i₀ (x.toAdd+z.toAdd))=
      embedding I L (torusPoint I e p k hk b L psi i₀ x.toAdd)*
        embedding I L (torusPoint I e p k hk b L psi i₀ z.toAdd)
    rw [torusPoint_add,map_mul]

@[simp] theorem fixedPointHom_value (i₀ : I) (x : Multiplicative (Cokernel I e p k b)) :
    (fixedPointHom I e p k b L hk psi i₀ x).val=
      projectivePoint I e p k hk b L psi i₀ x.toAdd := rfl

end Feit.TypeALatticeProjectiveFixedR8
