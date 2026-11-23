import Feit.StandardLinearCoefficientFaithfulR7
import Feit.LinearGraphFieldWordsR6
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic

/-! The actual quotient of Aut(SL) by GL conjugation is the product of the
literal graph involution and the actual prime-field automorphism group.
Both injectivity and surjectivity are proved: coefficient faithfulness and
the graph obstruction exclude hidden relations, and the old classification
supplies actual normal forms. No product-quotient identification is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.StandardLinearGraphFieldOuterR7
open Matrix StandardLinearAutomorphismsR3 StandardLinearOuterFactorsR7
open StandardLinearStabilizerImageR7 StandardLinearCoefficientFaithfulR7

variable (F I : Type) [Field F] [Fintype I] [DecidableEq I]

def graphHom : Multiplicative (ZMod 2) →* MulAut (SpecialLinearGroup I F) where
  toFun a := if a=1 then 1 else graph F I
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl | rfl <;>
      rcases LinearGraphFieldWordsR6.graph_coordinate_cases b with rfl | rfl <;>
      simp only [
        show Multiplicative.ofAdd (1:ZMod 2)≠1 by decide,
        show Multiplicative.ofAdd (1:ZMod 2)*Multiplicative.ofAdd (1:ZMod 2)=1 by decide,
        one_mul,mul_one,if_pos,ite_false,graph_square]

theorem graphHom_one : graphHom F I 1=1 := map_one _

theorem graphHom_generator : graphHom F I (Multiplicative.ofAdd (1:ZMod 2))=graph F I := by
  change (if Multiplicative.ofAdd (1:ZMod 2)=1 then 1 else graph F I)=graph F I
  rw [if_neg (by decide)]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def primeAutomorphism (tau : F ≃+* F) : F ≃ₐ[ZMod p] F :=
  { tau with
    commutes' := fun z => RingHom.congr_fun
      (Subsingleton.elim (tau.toRingHom.comp (algebraMap (ZMod p) F))
        (algebraMap (ZMod p) F)) z }

def coefficientAction : (F ≃ₐ[ZMod p] F) →* MulAut (SpecialLinearGroup I F) where
  toFun tau := LinearCoefficientAutomorphismsR3.specialLinear tau.toRingEquiv
  map_one' := coefficients_refl F I
  map_mul' tau upsilon := by rw [coefficients_comp]; rfl

theorem graphHom_commute (a : Multiplicative (ZMod 2)) (tau : F ≃ₐ[ZMod p] F) :
    graphHom F I a*coefficientAction F I p tau=
      coefficientAction F I p tau*graphHom F I a := by
  rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl | rfl
  · rw [map_one,one_mul,mul_one]
  · rw [graphHom_generator]
    exact graph_coefficients F I tau.toRingEquiv

def productAction : (Multiplicative (ZMod 2) × (F ≃ₐ[ZMod p] F)) →*
    MulAut (SpecialLinearGroup I F) where
  toFun a := graphHom F I a.1*coefficientAction F I p a.2
  map_one' := by simp only [Prod.fst_one,Prod.snd_one,map_one,mul_one]
  map_mul' a b := by
    change graphHom F I (a.1*b.1)*coefficientAction F I p (a.2*b.2)=_
    rw [map_mul,map_mul]
    calc
      (graphHom F I a.1*graphHom F I b.1)*
          (coefficientAction F I p a.2*coefficientAction F I p b.2)=
          graphHom F I a.1*(graphHom F I b.1*coefficientAction F I p a.2)*
            coefficientAction F I p b.2 := by simp only [mul_assoc]
      _=graphHom F I a.1*(coefficientAction F I p a.2*graphHom F I b.1)*
            coefficientAction F I p b.2 := by rw [graphHom_commute]
      _=(graphHom F I a.1*coefficientAction F I p a.2)*
          (graphHom F I b.1*coefficientAction F I p b.2) := by simp only [mul_assoc]

def outerHom : (Multiplicative (ZMod 2) × (F ≃ₐ[ZMod p] F)) →* Outer F I :=
  (projection F I).comp (productAction F I p)

theorem outerHom_field (tau : F ≃ₐ[ZMod p] F) :
    outerHom F I p (1,tau)=projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau.toRingEquiv) := by
  change projection F I (graphHom F I 1*coefficientAction F I p tau)=_
  rw [map_one,one_mul]
  rfl

theorem outerHom_graph : outerHom F I p (Multiplicative.ofAdd (1:ZMod 2),1)=
    projection F I (graph F I) := by
  change projection F I (graphHom F I (Multiplicative.ofAdd (1:ZMod 2))*coefficientAction F I p 1)=_
  rw [graphHom_generator,map_one,mul_one]

variable [Finite F] (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup I F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F I)]

include hKL in
theorem outerHom_injective (hn : 3≤Fintype.card I) : Function.Injective (outerHom F I p) := by
  apply (outerHom F I p).ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  rintro ⟨a,tau⟩ he
  rw [Subgroup.mem_bot]
  rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl | rfl
  · have ht : tau.toRingEquiv=RingEquiv.refl F :=
      (coefficients_projection_eq_one_iff F I p hKL hn _).mp
        ((outerHom_field F I p tau).symm.trans he)
    apply Prod.ext
    · rfl
    · apply AlgEquiv.ext
      intro x
      exact congrArg (fun t : F ≃+* F => t x) ht
  · have hh : projection F I (graph F I*
        LinearCoefficientAutomorphismsR3.specialLinear tau.toRingEquiv)=1 := by
      change projection F I (graphHom F I (Multiplicative.ofAdd (1:ZMod 2))*
        coefficientAction F I p tau)=1 at he
      rw [graphHom_generator] at he
      exact he
    exact False.elim (graph_coefficients_projection_ne_one F I p hKL hn tau.toRingEquiv hh)

include hKL in
theorem outerHom_surjective (hn : 3≤Fintype.card I) : Function.Surjective (outerHom F I p) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective
    (Subgroup.normalClosure (innerDiagonal F I : Set (MulAut (SpecialLinearGroup I F)))) x
  obtain ⟨g,tau,ha|ha⟩ := full_normal_form F I p hKL hn a
  · refine ⟨(1,primeAutomorphism F p tau),?_⟩
    rw [outerHom_field]
    change projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau)=projection F I a
    simp only [ha,map_mul,conjugation_projection,one_mul]
  · refine ⟨(Multiplicative.ofAdd (1:ZMod 2),primeAutomorphism F p tau),?_⟩
    change projection F I (graphHom F I (Multiplicative.ofAdd (1:ZMod 2))*
      coefficientAction F I p (primeAutomorphism F p tau))=projection F I a
    rw [graphHom_generator]
    change projection F I (graph F I*LinearCoefficientAutomorphismsR3.specialLinear tau)=projection F I a
    simp only [ha,map_mul,conjugation_projection,one_mul]

def outerEquiv (hn : 3≤Fintype.card I) :
    (Multiplicative (ZMod 2) × (F ≃ₐ[ZMod p] F)) ≃* Outer F I :=
  MulEquiv.ofBijective (outerHom F I p)
    ⟨outerHom_injective F I p hKL hn,outerHom_surjective F I p hKL hn⟩

include hKL in
theorem outer_card (hn : 3≤Fintype.card I) :
    Nat.card (Outer F I)=2*Module.finrank (ZMod p) F := by
  rw [←Nat.card_congr (outerEquiv F I p hKL hn).toEquiv,Nat.card_prod,
    IsGalois.card_aut_eq_finrank]
  change Nat.card (ZMod 2)*_=2*_
  rw [Nat.card_zmod]

end Feit.StandardLinearGraphFieldOuterR7
