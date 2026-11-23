import Feit.StandardLinearGraphFieldOuterR7
import Feit.MatrixPrimeFrobeniusR6

/-! Preferred graph and prime-field coefficient words act on the actual
regular GL group, with the literal square to their original SL action. -/
noncomputable section
open scoped Classical
namespace Feit.StandardLinearRegularActionR8
open Matrix MatrixGraphFrobeniusR3
variable (F I : Type) [Field F] [Fintype I] [DecidableEq I]

def graphHom : Multiplicative (ZMod 2)→*MulAut (GeneralLinearGroup I F) where
  toFun a := if a=1 then 1 else inverseTranspose
  map_one' := if_pos rfl
  map_mul' a b := by
    have hg : (inverseTranspose (I:=I) (K:=F))*(inverseTranspose (I:=I) (K:=F))=1 := by
      simpa only [pow_two] using MatrixPrimeFrobeniusR6.graph_square I F
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl|rfl <;>
      rcases LinearGraphFieldWordsR6.graph_coordinate_cases b with rfl|rfl <;>
      simp only [show Multiplicative.ofAdd (1:ZMod 2)≠1 by decide,
        show Multiplicative.ofAdd (1:ZMod 2)*Multiplicative.ofAdd (1:ZMod 2)=1 by decide,
        one_mul,mul_one,if_pos,ite_false,hg]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def coefficientsHom : (F≃ₐ[ZMod p]F)→*MulAut (GeneralLinearGroup I F) where
  toFun tau := coefficients tau.toRingEquiv
  map_one' := by apply MulEquiv.ext; intro g; apply Units.ext; rfl
  map_mul' tau upsilon := by apply MulEquiv.ext; intro g; apply Units.ext; rfl

theorem commute (a : Multiplicative (ZMod 2)) (tau : F≃ₐ[ZMod p]F) :
    graphHom F I a*coefficientsHom F I p tau=coefficientsHom F I p tau*graphHom F I a := by
  rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl|rfl
  · rw [map_one,one_mul,mul_one]
  · apply MulEquiv.ext
    intro g
    apply Units.ext
    ext i j
    rfl

def productAction : (Multiplicative (ZMod 2)×(F≃ₐ[ZMod p]F))→*MulAut (GeneralLinearGroup I F) where
  toFun x := graphHom F I x.1*coefficientsHom F I p x.2
  map_one' := by simp only [Prod.fst_one,Prod.snd_one,map_one,mul_one]
  map_mul' a b := by
    change graphHom F I (a.1*b.1)*coefficientsHom F I p (a.2*b.2)=_
    rw [map_mul,map_mul]
    calc
      (graphHom F I a.1*graphHom F I b.1)*(coefficientsHom F I p a.2*coefficientsHom F I p b.2)=
          graphHom F I a.1*(graphHom F I b.1*coefficientsHom F I p a.2)*coefficientsHom F I p b.2 := by simp only [mul_assoc]
      _=graphHom F I a.1*(coefficientsHom F I p a.2*graphHom F I b.1)*coefficientsHom F I p b.2 := by rw [commute]
      _=(graphHom F I a.1*coefficientsHom F I p a.2)*(graphHom F I b.1*coefficientsHom F I p b.2) := by simp only [mul_assoc]

theorem graph_square (a : Multiplicative (ZMod 2)) (g : SpecialLinearGroup I F) :
    SpecialLinearGroup.toGL (StandardLinearGraphFieldOuterR7.graphHom F I a g)=
      graphHom F I a (SpecialLinearGroup.toGL g) := by
  rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl|rfl
  · simp only [map_one,MulAut.one_apply]
  · rw [StandardLinearGraphFieldOuterR7.graphHom_generator]
    exact StandardLinearAutomorphismsR3.toGL_graph F I g

theorem square (q : Multiplicative (ZMod 2)×(F≃ₐ[ZMod p]F)) (g : SpecialLinearGroup I F) :
    SpecialLinearGroup.toGL (StandardLinearGraphFieldOuterR7.productAction F I p q g)=
      productAction F I p q (SpecialLinearGroup.toGL g) := by
  change SpecialLinearGroup.toGL (StandardLinearGraphFieldOuterR7.graphHom F I q.1
    (StandardLinearGraphFieldOuterR7.coefficientAction F I p q.2 g))=_
  rw [graph_square]
  change graphHom F I q.1 _=graphHom F I q.1 _
  apply congrArg (graphHom F I q.1)
  apply Units.ext
  rfl

end Feit.StandardLinearRegularActionR8
