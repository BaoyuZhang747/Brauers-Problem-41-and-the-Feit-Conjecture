import Feit.StandardRegularNormEmbeddingR8
import Feit.SpecialLinearPrimePowerDefectR8
import Feit.StandardKernelSchemeActionR8

/-! Exact GU finite-word power coordinates identify the constructed
polynomial residual automorphism with the actual finite field-kernel
scheme action. The quadratic graph factor and every left defect remain. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory Matrix
namespace Feit.StandardUnitaryPrimePowerKernelR8
open CenteredStandardUnitaryGroupR3 StandardUnitaryRegularWordR8
open UnitaryRegularRightArithmeticR8 UnitaryPreferredFieldQuotientR8
open FiniteFieldFixedMatricesR3 SpecialLinearInnerGraphSchemeR8
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [CharP L p]
  [Algebra (ZMod p) K] (e : K→ₐ[F]L)

theorem power_mem (f : ℕ) (hq : Nat.card F=p^f) (Y : standardGU F K hquad n)
    (b : Bool) (k r : ℕ) (hkr : k*r=f) :
    (word F K hquad n p Y f (if b then 1 else 0) k)^r∈
      StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f := by
  change fieldProjection F K hquad n p f ((word F K hquad n p Y f (if b then 1 else 0) k)^r)=1
  rw [map_pow,fieldProjection_word,←pow_mul,hkr]
  simpa only [primeClass_order F K hquad p f hq] using
    pow_orderOf_eq_one (primeClass F K hquad p f)

def powerElement (f : ℕ) (hq : Nat.card F=p^f) (Y : standardGU F K hquad n)
    (b : Bool) (k r : ℕ) (hkr : k*r=f) : StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f :=
  ⟨(word F K hquad n p Y f (if b then 1 else 0) k)^r,power_mem F K hquad n p f hq Y b k r hkr⟩

theorem right_power (f : ℕ) (Y : standardGU F K hquad n) (b : Bool) (k r : ℕ)
    (hkr : k*r=f) :
    ((word F K hquad n p Y f (if b then 1 else 0) k)^r).right=
      (prime F K hquad p^f)^((if b then 1 else 0)*r+1) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : CommGroup (K≃ₐ[ZMod p]K) := IsCyclic.commGroup
  change rightHom F K hquad n p ((word F K hquad n p Y f (if b then 1 else 0) k)^r)=_
  rw [map_pow,word_right,mul_pow,
    ←pow_mul (prime F K hquad p^f) (if b then 1 else 0) r,
    ←pow_mul (prime F K hquad p) k r,hkr,pow_succ]

theorem sign_power (f : ℕ) (hq : Nat.card F=p^f) (Y : standardGU F K hquad n)
    (b : Bool) (k r : ℕ) (hkr : k*r=f) :
    StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq
      (powerElement F K hquad n p f hq Y b k r hkr)=
        (Multiplicative.ofAdd (1:ZMod 2))^((if b then 1 else 0)*r+1) := by
  rw [StandardKernelSchemeActionR8.Unitary.sign_apply]
  change (if ((word F K hquad n p Y f (if b then 1 else 0) k)^r).right=1 then 1
    else Multiplicative.ofAdd (1:ZMod 2))=_
  rw [right_power F K hquad n p f Y b k r hkr]
  have hi : (prime F K hquad p^f)^((if b then 1 else 0)*r+1)=1 ↔
      (Multiplicative.ofAdd (1:ZMod 2))^((if b then 1 else 0)*r+1)=1 := by
    rw [←orderOf_dvd_iff_pow_eq_one,graph_order F K hquad p f hq,
      ←orderOf_dvd_iff_pow_eq_one]
    rw [LinearGraphFieldWordsR6.cyclic_order 2]
  rcases LinearGraphFieldWordsR6.graph_coordinate_cases
    ((Multiplicative.ofAdd (1:ZMod 2))^((if b then 1 else 0)*r+1)) with hh|hh
  · rw [if_pos (hi.mpr hh),hh]
  · rw [if_neg (fun h=>by have hc:=hi.mp h;rw [hh] at hc;exact (by decide : Multiplicative.ofAdd (1:ZMod 2)≠1) hc),hh]

theorem action_powerElement (f : ℕ) (hq : Nat.card F=p^f) (Y : standardGU F K hquad n)
    (b : Bool) (k r : ℕ) (hkr : k*r=f) :
    StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom
      (powerElement F K hquad n p f hq Y b k r hkr)=
    SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p k r b true
      (unitEmbedding e.toRingHom Y.val) := by
  rw [StandardKernelSchemeActionR8.Unitary.action_element,sign_power]
  change innerHom L (Fin n) (unitEmbedding e.toRingHom
      (((word F K hquad n p Y f (if b then 1 else 0) k)^r).left).val)*
        graphHom L (Fin n) ((Multiplicative.ofAdd (1:ZMod 2))^((if b then 1 else 0)*r+1))=_
  rw [StandardRegularNormEmbeddingR8.Unitary.left_power F K L hquad n p e f hq Y b k r,map_pow]
  have hg : graphHom L (Fin n) (Multiplicative.ofAdd (1:ZMod 2))=graphAut L (Fin n) := by
    change (if Multiplicative.ofAdd (1:ZMod 2)=1 then 1 else graphAut L (Fin n))=_
    exact if_neg (by decide)
  have hinv : (graphAut L (Fin n))⁻¹=graphAut L (Fin n) :=
    (inv_eq_iff_mul_eq_one).mpr (SpecialLinearInnerGraphSchemeR8.graph_square L (Fin n))
  rw [hg]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_mul,Nat.one_mul,
    Nat.zero_add,pow_one,pow_zero,SpecialLinearPrimePowerDefectR8.sigma,
    SpecialLinearPrimePowerDefectR8.graphPart,one_pow,mul_one,one_mul,hinv,pow_succ,mul_assoc]
end Feit.StandardUnitaryPrimePowerKernelR8
