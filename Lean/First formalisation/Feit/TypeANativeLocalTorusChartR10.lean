import Feit.PairedCyclicProductToralDomainR9
import Feit.TypeACorrectedWordPointsR9
import Feit.TypeATorusChartMembershipR10

/-! The actual native local point automorphisms and their torus charts.
Signed field powers are units automorphisms. Every projective tuple is
handled by arbitrary GL lifts, with no fixed-lift premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANativeLocalTorusChartR10
open Matrix PairedCyclicProductToralDomainR9 WeightCentralizerFrobeniusPowerR6
open ProjectiveDiagonalCentralizerR6
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem unitPower_field (k : ℕ) (b : Bool) (u : Lˣ) :
    unitPower L p L k b u=
      ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) u := by
  cases b <;> apply Units.ext <;> rfl

theorem tuple_surjective (n k : ℕ) (b : Bool) (e : Equiv.Perm (Fin n)) :
    Function.Surjective (fun u : Fin n→Lˣ=>fun i=>unitPower L p L k b (u (e.symm i))) := by
  intro u
  refine ⟨fun i=>(ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k)).symm (u (e i)),?_⟩
  funext i
  change unitPower L p L k b
    ((ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k)).symm
      (u (e (e.symm i))))=u i
  rw [unitPower_field,Equiv.apply_symm_apply,MulEquiv.apply_symm_apply]

variable {r n : ℕ} (D : WordDatum L p r n)

def primalLocal (i : Index r) : MulAut (GeneralLinearGroup (Fin n) L) :=
  MulAut.conj (D.primalInner i)*ambient (Fin n) L (D.permutation i) (D.graph i)
    (iterateFrobeniusEquiv L p (D.step i))

def dualLocal (i : Index r) : MulAut (GeneralLinearGroup (Fin n) L) :=
  MulAut.conj (D.dualInner i)*ambient (Fin n) L (D.permutation i).symm (D.graph i)
    (iterateFrobeniusEquiv L p (D.step i))

theorem base_self (C : GeneralLinearGroup (Fin n) L) : baseChange L L C=C :=
  Units.ext rfl

theorem primal_point (g : Index r→GeneralLinearGroup (Fin n) L) (i : Index r) :
    D.primal g (next r i)=primalLocal L p D i (g i) := by
  rw [D.primal_square]
  simp only [primalPolynomial,Equiv.symm_apply_apply,base_self]
  change _=D.primalInner i*ambient (Fin n) L (D.permutation i) (D.graph i)
    (iterateFrobeniusEquiv L p (D.step i)) (g i)*(D.primalInner i)⁻¹
  rw [TypeACorrectedWordPointsR9.ambient_polynomial]

theorem dual_point (g : Index r→ProjGenLinGroup (Fin n) L) (i : Index r) :
    D.dual g i=ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) L
      (dualLocal L p D i) (g (next r i)) := by
  choose x hx using fun j=>ProjGenLinGroup.mk_surjective (g j)
  have hg : (fun j=>ProjGenLinGroup.mk (x j))=g := funext hx
  rw [←hg,D.dual_square,ProjectiveMatrixFrobeniusR7.automorphismHom_mk]
  simp only [dualPolynomial,base_self]
  change _=ProjGenLinGroup.mk (D.dualInner i*ambient (Fin n) L
    (D.permutation i).symm (D.graph i) (iterateFrobeniusEquiv L p (D.step i))
    (x (next r i))*(D.dualInner i)⁻¹)
  rw [TypeACorrectedWordPointsR9.ambient_polynomial]

variable (lower : Bool) (T : TorusPair L p D lower)

theorem primal_chart (i : Index r) (u : Fin n→Lˣ) :
    primalLocal L p D i (T.primalConjugator i*diagonalUnit L (Fin n) u*(T.primalConjugator i)⁻¹)=
    T.primalConjugator (next r i)*diagonalUnit L (Fin n)
      (fun j=>unitPower L p L (D.step i) (D.graph i) (u ((T.permutation i).symm j)))*
      (T.primalConjugator (next r i))⁻¹ := by
  have hc := congrFun (T.primal_equation L (fun _=>u)) (next r i)
  simp only [primalPolynomial,conjugateDiagonal,Equiv.symm_apply_apply,base_self] at hc
  change D.primalInner i*ambient (Fin n) L (D.permutation i) (D.graph i)
    (iterateFrobeniusEquiv L p (D.step i)) _*(D.primalInner i)⁻¹=_
  rw [TypeACorrectedWordPointsR9.ambient_polynomial]
  exact hc

theorem dual_chart (i : Index r) (u : Fin n→Lˣ) :
    dualLocal L p D i (T.dualConjugator (next r i)*diagonalUnit L (Fin n) u*
      (T.dualConjugator (next r i))⁻¹)=
    T.dualConjugator i*diagonalUnit L (Fin n)
      (fun j=>unitPower L p L (D.step i) (D.graph i) (u (T.permutation i j)))*
      (T.dualConjugator i)⁻¹ := by
  have hc := congrFun (T.dual_equation L (fun _=>u)) i
  simp only [dualPolynomial,conjugateDiagonal,base_self] at hc
  change D.dualInner i*ambient (Fin n) L (D.permutation i).symm (D.graph i)
    (iterateFrobeniusEquiv L p (D.step i)) _*(D.dualInner i)⁻¹=_
  rw [TypeACorrectedWordPointsR9.ambient_polynomial]
  exact hc

end Feit.TypeANativeLocalTorusChartR10
