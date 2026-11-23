import Feit.StandardRegularPrimeSchemeR8
import Feit.SpecialLinearPrimeWordRelationsR8
import Feit.StandardKernelSchemeActionR8

/-! Commutation of actual finite preferred words with field-kernel elements
lifts to polynomial SL scheme commutation. The proof uses their literal
semidirect left-coordinate equation and represented inner/graph identities,
not faithfulness on finite points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardRegularPrimeCommutationR8
open SpecialLinearInnerGraphSchemeR8 SpecialLinearPrimeWordRelationsR8
open SpecialLinearPolynomialSchemeR8 FiniteFieldFixedMatricesR3

section Polynomial
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

theorem corrected_commutes (k : ℕ) (b : Bool) (Y N : GeneralLinearGroup I L)
    (q : Multiplicative (ZMod 2))
    (h : Y*StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b N=
      N*matrixGraphHom L I q Y) :
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y ≫
      (innerHom L I N*graphHom L I q).hom=
    (innerHom L I N*graphHom L I q).hom ≫
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y := by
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
      (iterateFrobeniusEquiv L p k) b N)=J N*J (matrixGraphHom L I q Y) := by
    rw [←map_mul,←map_mul,h]
  have hh : (J Y*W)*(J N*Q)=(J N*Q)*(J Y*W) := by
    calc
      _ = J Y*(W*J N)*Q := by simp only [mul_assoc]
      _ = (J Y*J (StandardUnitaryMatrixActionsR7.matrixAction L
          (iterateFrobeniusEquiv L p k) b N))*(W*Q) := by rw [hi];simp only [mul_assoc]
      _ = (J N*J (matrixGraphHom L I q Y))*(Q*W) := by rw [hp,hwq.eq]
      _ = J N*(Q*J Y)*W := by rw [hqj];simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  exact hh.symm
end Polynomial

section Parameters
variable {G Q H : Type*} [Group G] [Group Q] [Group H]
  (A : Q→*MulAut G) (j : G→*H) (x z : SemidirectProduct G Q A)
  (f g : MulAut H) (hf : ∀u,j (A x.right u)=f (j u))
  (hg : ∀u,j (A z.right u)=g (j u))

include hf hg in
theorem left_equation (hc : Commute x z) : j x.left*f (j z.left)=j z.left*g (j x.left) := by
  have hh := congrArg (fun t : SemidirectProduct G Q A=>j t.left) hc.eq
  change j (x.left*A x.right z.left)=j (z.left*A z.right x.left) at hh
  simpa only [map_mul,hf,hg] using hh
end Parameters

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]

theorem commutes_kernel (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ)
    (z : StandardLinearKernelAlgebraicActionR8.kernel F n p)
    (hc : Commute (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k) z.val) :
    StandardRegularPrimeSchemeR8.Linear.morphism F L n p Y b k ≫
      (StandardKernelSchemeActionR8.Linear.action F L n p z).hom=
    (StandardKernelSchemeActionR8.Linear.action F L n p z).hom ≫
      StandardRegularPrimeSchemeR8.Linear.morphism F L n p Y b k := by
  rw [StandardKernelSchemeActionR8.Linear.action_element]
  apply corrected_commutes L (Fin n) p k b (unitEmbedding (algebraMap F L) Y)
  apply left_equation (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (unitEmbedding (algebraMap F L))
    (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k) z.val
    (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b)
    (matrixGraphHom L (Fin n) z.val.right.1) _ _ hc
  · intro u
    change unitEmbedding (algebraMap F L) (StandardLinearRegularActionR8.productAction F (Fin n) p
      (StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k) u)=_
    rw [StandardLinearRegularMatrixR8.preferred_action]
    exact MatrixGraphFieldWordR7.word_embedding (Fin n) L F (algebraMap F L) b
      (SourceOptionalWordActionR8.linearPrimeRing F p k) (iterateFrobeniusEquiv L p k)
      (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k) u
  · intro u
    change _=matrixGraphHom L (Fin n) (StandardLinearKernelAlgebraicActionR8.graphPart F n p z) _
    rw [StandardKernelSchemeActionR8.Linear.preferred_eq]
    exact StandardLinearKernelAlgebraicActionR8.preferred_square F L n p z u
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [CharP L p]
  [Algebra (ZMod p) K] (e : K→ₐ[F]L) (f : ℕ) (hq : Nat.card F=p^f)

theorem commutes_kernel (Y : standardGU F K hquad n) (b : Bool) (k : ℕ)
    (z : StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f)
    (hc : Commute (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k) z.val) :
    StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e Y b k ≫
      (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom z).hom=
    (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom z).hom ≫
      StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e Y b k := by
  rw [StandardKernelSchemeActionR8.Unitary.action_element]
  apply corrected_commutes L (Fin n) p k b (unitEmbedding e.toRingHom Y.val)
  apply left_equation (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    ((unitEmbedding e.toRingHom).comp (standardGU F K hquad n).subtype)
    (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k) z.val
    (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b)
    (matrixGraphHom L (Fin n) (StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq z)) _ _ hc
  · intro u
    change unitEmbedding e.toRingHom
      (StandardUnitaryRegularActionR8.regularAction F K hquad n p
        (StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k) u).val=_
    rw [StandardUnitaryRegularMatrixR8.preferred_action F K hquad n p f hq]
    exact UnitaryPrimeWordEmbeddingR7.word_embedding F K hquad p L e n k b u
  · intro u
    rw [StandardKernelSchemeActionR8.Unitary.preferred_eq]
    exact StandardUnitaryKernelAlgebraicActionR8.preferred_square F K L hquad n p f hq e.toRingHom z u
end Unitary
end Feit.StandardRegularPrimeCommutationR8
