import Feit.SpecialLinearSkewStrictFamilyR8
import Feit.SpecialLinearStrictGeneralLinearSchemeR8
import Feit.SpecialLinearLeviPrimeWordR8

/-! WORK ONLY. A selected mixed word in one original frame has a monomial
residual R*P(v), where R belongs to the SAME equality-weight Levi. Its strict
radical iterates therefore have models in that fixed frame, with only the
ordered weights changing. The residual equation is the literal equation
already produced from the original selected word; no radical-image,
parabolic-recognition or cohomology conclusion is supplied as a premise.

In a native application R is the SAME selected frame correction H 1. This
module chooses neither a frame nor a permutation. It does not interpret a
product rational series or claim any BDR comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearFixedFrameStrictFamilyR10
open SpecialLinearStrictAlgebraicR8 SpecialLinearInnerGraphSchemeR8
open SpecialLinearSkewStrictFamilyR8 SpecialLinearStrictPolynomialR8
open GeneralLinearWeightCentralizerR6 MatrixPermutationConjugationR3
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ) (k : ℕ) (b : Bool)
  (v : Equiv.Perm I) (hv : ∀i j, w (v i)=w (v j) ↔ w i=w j)
  (R : centralizer I w L) (Y C0 : GeneralLinearGroup I L)

include hv in
theorem weight_fibers (n : ℕ) (i j : I) :
    weight I w b v n i=weight I w b v n j ↔ w i=w j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have hinv : w (v.symm i)=w (v.symm j) ↔ w i=w j := by
      simpa only [Equiv.apply_symm_apply] using (hv (v.symm i) (v.symm j)).symm
    change targetWeight I (weight I w b v n) b v i=
      targetWeight I (weight I w b v n) b v j ↔ w i=w j
    cases b <;> simp only [targetWeight,signedWeight,↓reduceIte,neg_inj] <;>
      exact (ih (v.symm i) (v.symm j)).trans hinv

def residual (n : ℕ) : centralizer I (weight I w b v n) L :=
  ⟨R.val,by
    apply (mem_centralizer I (weight I w b v n) L R.val).mpr
    intro i j hij
    exact (mem_centralizer I w L R.val).mp R.property i j
      (fun h=>hij ((weight_fibers I w b v hv n i j).mpr h))⟩

def inclusion (n : ℕ) :
    strictGroup L I (weight I w b v n) ⟶ ambientGroup L I :=
  SpecialLinearStrictAlgebraicR8.inclusion L I (weight I w b v n) ≫
    (innerHom L I C0).hom

def transition (n : ℕ) :
    strictGroup L I (weight I w b v n) ⟶ strictGroup L I (weight I w b v (n+1)) :=
  SpecialLinearStrictPolynomialSchemeR8.word L I p (weight I w b v n) k b v ≫
    (SpecialLinearStrictGeneralLinearSchemeR8.automorphism L I (weight I w b v (n+1))
      (residual L I w b v hv R (n+1))).hom

variable (hC : Y*permutationUnit L (1 : Equiv.Perm I)*
  StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b C0=
    C0*R.val*permutationUnit L v)

include hC in
theorem ambient_square :
    (innerHom L I C0).hom ≫ SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y =
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b v R.val ≫
        (innerHom L I C0).hom := by
  apply SpecialLinearNaturalSchemeMapR8.scheme_hom_ext L I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [SpecialLinearCorrectedPrimeSchemeR8.point,
    SpecialLinearInnerGraphSchemePointsR8.innerHom_point,
    SpecialLinearInnerGraphSchemePointsR8.innerHom_point,
    SpecialLinearCorrectedPrimeSchemeR8.point]
  exact SpecialLinearLeviPrimeWordR8.all_algebra_square L I p k b 1 v Y C0 R.val hC A _

include hC in
theorem transition_square (n : ℕ) :
    inclusion L I w b v C0 n ≫ SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y =
      transition L I p w k b v hv R n ≫ inclusion L I w b v C0 (n+1) := by
  unfold inclusion transition
  rw [Category.assoc,ambient_square L I p w k b v R Y C0 hC]
  change _ ≫ ((SpecialLinearPolynomialSchemeR8.word L I p k b v ≫
    (innerHom L I R.val).hom) ≫ (innerHom L I C0).hom)=_
  rw [←Category.assoc,←Category.assoc,
    SpecialLinearStrictPolynomialSchemeR8.inclusion_square]
  have hr := SpecialLinearStrictGeneralLinearSchemeR8.inclusion_square L I
    (weight I w b v (n+1)) (residual L I w b v hv R (n+1))
  have hrval : (residual L I w b v hv R (n+1)).val=R.val := rfl
  simp only [hrval] at hr
  have hh := congrArg
    (fun f : strictGroup L I (weight I w b v (n+1)) ⟶ ambientGroup L I =>
      SpecialLinearStrictPolynomialSchemeR8.word L I p (weight I w b v n) k b v ≫
        f ≫ (innerHom L I C0).hom) hr
  dsimp only [SpecialLinearSkewStrictFamilyR8.weight] at hh ⊢
  simpa only [Category.assoc] using hh

theorem transition_appTop_injective (n : ℕ) :
    Function.Injective (transition L I p w k b v hv R n).hom.hom.left.appTop := by
  let a := SpecialLinearStrictGeneralLinearSchemeR8.automorphism L I
    (weight I w b v (n+1)) (residual L I w b v hv R (n+1))
  have ha : Function.Injective a.hom.hom.hom.left.appTop :=
    (ConcreteCategory.bijective_of_isIso a.hom.hom.hom.left.appTop).1
  exact (SpecialLinearStrictSchematicImageR8.word_appTop_injective L I p
    (weight I w b v n) k b v).comp ha

def cumulative : (n : ℕ) → strictGroup L I w ⟶ strictGroup L I (weight I w b v n)
  | 0 => 𝟙 _
  | n+1 => cumulative n ≫ transition L I p w k b v hv R n

theorem cumulative_appTop_injective (n : ℕ) :
    Function.Injective (cumulative L I p w k b v hv R n).hom.hom.left.appTop := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact ih.comp (transition_appTop_injective L I p w k b v hv R n)

include hC in
theorem cumulative_square (n : ℕ) :
    cumulative L I p w k b v hv R n ≫ inclusion L I w b v C0 n =
      (SpecialLinearStrictAlgebraicR8.inclusion L I w ≫ (innerHom L I C0).hom) ≫
        (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y))^n := by
  induction n with
  | zero => simp only [cumulative,pow_zero,End.one_def,Category.id_comp,Category.comp_id]; rfl
  | succ n ih =>
    change (cumulative L I p w k b v hv R n ≫ transition L I p w k b v hv R n) ≫ _ = _
    rw [Category.assoc,←transition_square L I p w k b v hv R Y C0 hC,
      ←Category.assoc,ih,pow_succ',End.mul_def,Category.assoc]

include hv hC in
theorem original_iterate_kernel (n : ℕ) :
    ((SpecialLinearStrictAlgebraicR8.inclusion L I w ≫ (innerHom L I C0).hom) ≫
      (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y))^n).hom.hom.left.ker =
        (inclusion L I w b v C0 n).hom.hom.left.ker := by
  letI := ambient_isAffine L I
  have hs := congrArg (fun f : strictGroup L I w ⟶ ambientGroup L I=>f.hom.hom.left)
    (cumulative_square L I p w k b v hv R Y C0 hC n)
  rw [←hs]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (cumulative_appTop_injective L I p w k b v hv R n)

end Feit.SpecialLinearFixedFrameStrictFamilyR10
