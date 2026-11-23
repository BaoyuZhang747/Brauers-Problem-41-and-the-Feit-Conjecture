import Feit.StandardRegularNormEmbeddingR8
import Feit.SpecialLinearPrimePowerDefectR8
import Feit.StandardKernelSchemeActionR8

/-! The constructed polynomial power defect is the scheme action of the
literal original finite regular word power. Both its left ordered norm and
its right graph coordinate are proved, retaining the entire scalar kernel. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory Matrix
namespace Feit.StandardLinearPrimePowerKernelR8
open StandardLinearRegularWordR8 StandardLinearRegularPreferredR8
open FiniteFieldFixedMatricesR3 SpecialLinearInnerGraphSchemeR8
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]

theorem power_mem (f : ℕ) (hq : Nat.card F=p^f) (Y : GeneralLinearGroup (Fin n) F)
    (b : Bool) (k r : ℕ) (hkr : k*r=f) :
    (word F n p Y (if b then 1 else 0) k)^r∈StandardLinearKernelAlgebraicActionR8.kernel F n p := by
  change fieldProjection F n p ((word F n p Y (if b then 1 else 0) k)^r)=1
  rw [map_pow,field_word,←pow_mul,hkr,←frobenius_order F p f hq]
  exact pow_orderOf_eq_one _

def powerElement (f : ℕ) (hq : Nat.card F=p^f) (Y : GeneralLinearGroup (Fin n) F)
    (b : Bool) (k r : ℕ) (hkr : k*r=f) : StandardLinearKernelAlgebraicActionR8.kernel F n p :=
  ⟨(word F n p Y (if b then 1 else 0) k)^r,power_mem F n p f hq Y b k r hkr⟩

private theorem graph_bool (b : Bool) :
    graphHom L (Fin n) ((Multiplicative.ofAdd (1:ZMod 2))^(if b then 1 else 0))=
      SpecialLinearPrimePowerDefectR8.graphPart L (Fin n) b := by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,pow_zero,map_one,SpecialLinearPrimePowerDefectR8.graphPart]
  · simp only [↓reduceIte,pow_one,SpecialLinearPrimePowerDefectR8.graphPart]
    change (if Multiplicative.ofAdd (1:ZMod 2)=1 then 1 else graphAut L (Fin n))=graphAut L (Fin n)
    exact if_neg (by decide)

theorem action_powerElement (f : ℕ) (hq : Nat.card F=p^f) (Y : GeneralLinearGroup (Fin n) F)
    (b : Bool) (k r : ℕ) (hkr : k*r=f) :
    StandardKernelSchemeActionR8.Linear.action F L n p (powerElement F n p f hq Y b k r hkr)=
      SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p k r b false
        (unitEmbedding (algebraMap F L) Y) := by
  rw [StandardKernelSchemeActionR8.Linear.action_element]
  change innerHom L (Fin n) (unitEmbedding (algebraMap F L)
      ((word F n p Y (if b then 1 else 0) k)^r).left)*
        graphHom L (Fin n) ((word F n p Y (if b then 1 else 0) k)^r).right.1=_
  rw [StandardRegularNormEmbeddingR8.Linear.left_power]
  have hg : ((word F n p Y (if b then 1 else 0) k)^r).right.1=
      ((Multiplicative.ofAdd (1:ZMod 2))^(if b then 1 else 0))^r :=
    map_pow ((MonoidHom.fst (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)).comp (right F n p))
      (word F n p Y (if b then 1 else 0) k) r
  rw [hg,map_pow,graph_bool]
  simp only [SpecialLinearPrimePowerDefectR8.sigma,SpecialLinearPrimePowerDefectR8.graphPart,
    Bool.false_eq_true,↓reduceIte,inv_one,mul_one]
end Feit.StandardLinearPrimePowerKernelR8
