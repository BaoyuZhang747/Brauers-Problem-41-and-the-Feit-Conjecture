import Feit.StandardRegularPrimeSchemeR8
import Feit.SpecialLinearPrimeWordRelationsR8
import Feit.StandardKernelSchemeActionR8

/-! Conjugation of actual field-kernel elements by finite preferred words
lifts to polynomial SL scheme intertwining. The proof uses their literal
semidirect left-coordinate equation and represented inner/graph identities,
not faithfulness on finite points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardRegularPrimeIntertwiningR8
open SpecialLinearInnerGraphSchemeR8 SpecialLinearPrimeWordRelationsR8
open SpecialLinearPolynomialSchemeR8 FiniteFieldFixedMatricesR3

section Polynomial
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

theorem corrected_intertwines (k : ℕ) (b : Bool) (Y N N' : GeneralLinearGroup I L)
    (q : Multiplicative (ZMod 2))
    (h : Y*StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b N=
      N'*matrixGraphHom L I q Y) :
    (innerHom L I N*graphHom L I q).hom ≫
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y=
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y ≫
      (innerHom L I N'*graphHom L I q).hom := by
  let W : End G := End.of (word L I p k b 1)
  let J := (Aut.toEnd G).comp (innerHom L I)
  let Q : End G := Aut.toEnd G (graphHom L I q)
  have hi : W*J N=J (StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p k) b N)*W := inner_word L I p k b N
  have hqi : graphHom L I q*innerHom L I Y=
      innerHom L I (matrixGraphHom L I q Y)*graphHom L I q := by
    rw [equivariance]
    group
  have hqj : Q*J Y=J (matrixGraphHom L I q Y)*Q := by
    exact congrArg (Aut.toEnd G) hqi
  have hwq : Commute W Q := by
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases q with rfl|rfl
    · change Commute W (Aut.toEnd G (graphHom L I 1))
      rw [map_one,map_one]
      exact Commute.one_right _
    · have hq : graphHom L I (Multiplicative.ofAdd (1:ZMod 2))=graphAut L I := by
        change (if Multiplicative.ofAdd (1:ZMod 2)=1 then 1 else graphAut L I)=_
        exact if_neg (by decide)
      change Commute W (Aut.toEnd G (graphHom L I (Multiplicative.ofAdd (1:ZMod 2))))
      rw [hq]
      change Commute (End.of (word L I p k b 1)) (End.of (graph L I))
      rw [word_product]
      cases b
      · simp only [Bool.false_eq_true,↓reduceIte,one_mul]
        exact graph_power L I p k
      · exact (Commute.refl (End.of (graph L I))).mul_left (graph_power L I p k)
  have hp : J Y*J (StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p k) b N)=J N'*J (matrixGraphHom L I q Y) := by
    rw [←map_mul,←map_mul,h]
  have hh : (J Y*W)*(J N*Q)=(J N'*Q)*(J Y*W) := by
    calc
      _ = J Y*(W*J N)*Q := by simp only [mul_assoc]
      _ = (J Y*J (StandardUnitaryMatrixActionsR7.matrixAction L
          (iterateFrobeniusEquiv L p k) b N))*(W*Q) := by rw [hi];simp only [mul_assoc]
      _ = (J N'*J (matrixGraphHom L I q Y))*(Q*W) := by rw [hp,hwq.eq]
      _ = J N'*(Q*J Y)*W := by rw [hqj];simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  exact hh
end Polynomial

section Parameters
variable {G Q H : Type*} [Group G] [Group Q] [Group H]
  (A : Q→*MulAut G) (j : G→*H) (x z z' : SemidirectProduct G Q A)
  (f g : MulAut H) (hf : ∀u,j (A x.right u)=f (j u))
  (hg : ∀u,j (A z'.right u)=g (j u))
include hf hg in
theorem left_equation (hc : x*z=z'*x) : j x.left*f (j z.left)=j z'.left*g (j x.left) := by
  have hh := congrArg (fun t : SemidirectProduct G Q A=>j t.left) hc
  change j (x.left*A x.right z.left)=j (z'.left*A z'.right x.left) at hh
  simpa only [map_mul,hf,hg] using hh
end Parameters

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
local notation "ker" => StandardLinearKernelAlgebraicActionR8.kernel F n p

def conjugateKernel (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ) (z : ker) : ker :=
  ⟨StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k*z.val*
    (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k)⁻¹,by
      change StandardLinearRegularPreferredR8.fieldProjection F n p (_ * _ * _)=1
      rw [map_mul,map_mul,map_inv,show StandardLinearRegularPreferredR8.fieldProjection F n p z.val=1 from z.property,mul_one,mul_inv_cancel]⟩

theorem conjugate_graph (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ) (z : ker) :
    (conjugateKernel F n p Y b k z).val.right.1=z.val.right.1 := by
  let q := (MonoidHom.fst (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)).comp
    (StandardLinearRegularPreferredR8.right F n p)
  change q (_ * _ * _)=q z.val
  rw [map_mul,map_mul,map_inv]
  rw [mul_comm (q _) (q z.val),mul_inv_cancel_right]

theorem intertwines_kernel (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ) (z : ker) :
    (StandardKernelSchemeActionR8.Linear.action F L n p z).hom ≫
      StandardRegularPrimeSchemeR8.Linear.morphism F L n p Y b k=
    StandardRegularPrimeSchemeR8.Linear.morphism F L n p Y b k ≫
      (StandardKernelSchemeActionR8.Linear.action F L n p (conjugateKernel F n p Y b k z)).hom := by
  rw [StandardKernelSchemeActionR8.Linear.action_element,StandardKernelSchemeActionR8.Linear.action_element,conjugate_graph]
  apply corrected_intertwines L (Fin n) p k b (unitEmbedding (algebraMap F L) Y)
  apply left_equation (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (unitEmbedding (algebraMap F L))
    (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k) z.val
    (conjugateKernel F n p Y b k z).val
    (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b)
    (matrixGraphHom L (Fin n) z.val.right.1)
  · intro u
    change unitEmbedding (algebraMap F L) (StandardLinearRegularActionR8.productAction F (Fin n) p
      (StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k) u)=_
    rw [StandardLinearRegularMatrixR8.preferred_action]
    exact MatrixGraphFieldWordR7.word_embedding (Fin n) L F (algebraMap F L) b
      (SourceOptionalWordActionR8.linearPrimeRing F p k) (iterateFrobeniusEquiv L p k)
      (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k) u
  · intro u
    have hs := StandardLinearKernelAlgebraicActionR8.preferred_square F L n p (conjugateKernel F n p Y b k z) u
    rw [←StandardKernelSchemeActionR8.Linear.preferred_eq] at hs
    change _=matrixGraphHom L (Fin n) (conjugateKernel F n p Y b k z).val.right.1 _ at hs
    rw [conjugate_graph] at hs
    exact hs
  · change _=(_ * _ * _)*_
    group
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [CharP L p]
  [Algebra (ZMod p) K] (e : K→ₐ[F]L) (f : ℕ) (hq : Nat.card F=p^f)
local notation "ker" => StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f

def conjugateKernel (Y : standardGU F K hquad n) (b : Bool) (k : ℕ) (z : ker) : ker :=
  ⟨StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k*z.val*
    (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k)⁻¹,by
      change UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f (_ * _ * _)=1
      rw [map_mul,map_mul,map_inv,show UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f z.val=1 from z.property,mul_one,mul_inv_cancel]⟩

theorem conjugate_right (Y : standardGU F K hquad n) (b : Bool) (k : ℕ) (z : ker) :
    (conjugateKernel F K hquad n p f Y b k z).val.right=z.val.right := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : CommGroup (K≃ₐ[ZMod p]K) := IsCyclic.commGroup
  let q := UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
  change q (_ * _ * _)=q z.val
  rw [map_mul,map_mul,map_inv]
  rw [mul_comm (q _) (q z.val),mul_inv_cancel_right]

theorem conjugate_sign (Y : standardGU F K hquad n) (b : Bool) (k : ℕ) (z : ker) :
    StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq (conjugateKernel F K hquad n p f Y b k z)=
      StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq z := by
  rw [StandardKernelSchemeActionR8.Unitary.sign_apply,StandardKernelSchemeActionR8.Unitary.sign_apply,conjugate_right]

theorem intertwines_kernel (Y : standardGU F K hquad n) (b : Bool) (k : ℕ) (z : ker) :
    (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom z).hom ≫
      StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e Y b k=
    StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e Y b k ≫
      (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom
        (conjugateKernel F K hquad n p f Y b k z)).hom := by
  rw [StandardKernelSchemeActionR8.Unitary.action_element,StandardKernelSchemeActionR8.Unitary.action_element,conjugate_sign]
  apply corrected_intertwines L (Fin n) p k b (unitEmbedding e.toRingHom Y.val)
  apply left_equation (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    ((unitEmbedding e.toRingHom).comp (standardGU F K hquad n).subtype)
    (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k) z.val
    (conjugateKernel F K hquad n p f Y b k z).val
    (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b)
    (matrixGraphHom L (Fin n) (StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq z))
  · intro u
    change unitEmbedding e.toRingHom
      (StandardUnitaryRegularActionR8.regularAction F K hquad n p
        (StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k) u).val=_
    rw [StandardUnitaryRegularMatrixR8.preferred_action F K hquad n p f hq]
    exact UnitaryPrimeWordEmbeddingR7.word_embedding F K hquad p L e n k b u
  · intro u
    have hs := StandardUnitaryKernelAlgebraicActionR8.preferred_square F K L hquad n p f hq e.toRingHom (conjugateKernel F K hquad n p f Y b k z) u
    rw [←StandardKernelSchemeActionR8.Unitary.preferred_eq,conjugate_sign] at hs
    exact hs
  · change _=(_ * _ * _)*_
    group
end Unitary
end Feit.StandardRegularPrimeIntertwiningR8
