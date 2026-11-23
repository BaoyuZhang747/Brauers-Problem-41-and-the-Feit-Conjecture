import Feit.SpecialLinearCorrectedWordConjugationR8
import Feit.SpecialLinearStrictSchematicImageR8
import Feit.ClosedGroupSchemeFactorR8
import Feit.SpecialLinearPrimePowerDefectR8

/-! Actual closed models for every iterate psi^n(U) of a corrected
polynomial word. Each model is the concrete signed/permuted strict group,
embedded by a recursively constructed base-field conjugator beginning at the actual C0. Coordinate
injectivity proves the full scheme-theoretic image, not just point images.
The transition maps need not be surjective on arbitrary test algebras. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSkewStrictFamilyR8
open SpecialLinearStrictAlgebraicR8 SpecialLinearCorrectedWordConjugationR8
open SpecialLinearInnerGraphSchemeR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (e : Equiv.Perm I) (Y C0 : GeneralLinearGroup I L)

def weight : ℕ → I → ℤ
  | 0 => w
  | n+1 => SpecialLinearStrictPolynomialR8.targetWeight I (weight n) b e

def conjugator : ℕ → GeneralLinearGroup I L
  | 0 => C0
  | n+1 => Y * matrixWord L I p k b e (conjugator n)

abbrev group (n : ℕ) := strictGroup L I (weight I w b e n)

def inclusion (n : ℕ) : group L I w b e n ⟶ ambientGroup L I :=
  SpecialLinearStrictAlgebraicR8.inclusion L I (weight I w b e n) ≫
    (innerHom L I (conjugator L I p k b e Y C0 n)).hom

def transition (n : ℕ) : group L I w b e n ⟶ group L I w b e (n+1) :=
  SpecialLinearStrictPolynomialSchemeR8.word L I p (weight I w b e n) k b e

def cumulative : (n : ℕ) → group L I w b e 0 ⟶ group L I w b e n
  | 0 => 𝟙 _
  | n+1 => cumulative n ≫ transition L I p w k b e n

theorem inclusion_zero : inclusion L I p w k b e Y C0 0 =
    SpecialLinearStrictAlgebraicR8.inclusion L I w ≫ (innerHom L I C0).hom := rfl

theorem transition_square (n : ℕ) :
    inclusion L I p w k b e Y C0 n ≫
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y =
    transition L I p w k b e n ≫ inclusion L I p w k b e Y C0 (n+1) := by
  unfold inclusion transition
  rw [Category.assoc,corrected_inner,←Category.assoc,
    SpecialLinearStrictPolynomialSchemeR8.inclusion_square,Category.assoc]
  rfl

theorem inclusion_closed (n : ℕ) :
    IsClosedImmersion (inclusion L I p w k b e Y C0 n).hom.hom.left := by
  letI := SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion
    L I (weight I w b e n)
  change IsClosedImmersion
    ((SpecialLinearStrictAlgebraicR8.inclusion L I (weight I w b e n)).hom.hom.left ≫
      (innerHom L I (conjugator L I p k b e Y C0 n)).hom.hom.hom.left)
  infer_instance

theorem group_affine (n : ℕ) : IsAffine (group L I w b e n).X.left :=
  strict_isAffine L I (weight I w b e n)

theorem group_locallyOfFiniteType (n : ℕ) :
    LocallyOfFiniteType (group L I w b e n).X.hom :=
  strict_locallyOfFiniteType L I (weight I w b e n)

theorem group_quasiCompact (n : ℕ) : QuasiCompact (group L I w b e n).X.hom :=
  strict_quasiCompact L I (weight I w b e n)

theorem transition_appTop_injective (n : ℕ) :
    Function.Injective (transition L I p w k b e n).hom.hom.left.appTop :=
  SpecialLinearStrictSchematicImageR8.word_appTop_injective
    L I p (weight I w b e n) k b e

theorem cumulative_appTop_injective (n : ℕ) :
    Function.Injective (cumulative L I p w k b e n).hom.hom.left.appTop := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    exact ih.comp (transition_appTop_injective L I p w k b e n)

theorem cumulative_ker (n : ℕ) :
    (cumulative L I p w k b e n).hom.hom.left.ker=⊥ := by
  letI := group_affine L I w b e n
  exact AffineSchemeInjectiveImageR8.ker_eq_bot_of_appTop_injective _
    (cumulative_appTop_injective L I p w k b e n)

theorem transition_isDominant (n : ℕ) :
    IsDominant (transition L I p w k b e n).hom.hom.left := by
  letI := group_affine L I w b e n
  letI := group_affine L I w b e (n+1)
  exact isDominant_of_of_appTop_injective
    (transition_appTop_injective L I p w k b e n)

theorem cumulative_isDominant (n : ℕ) :
    IsDominant (cumulative L I p w k b e n).hom.hom.left := by
  letI := group_affine L I w b e 0
  letI := group_affine L I w b e n
  exact isDominant_of_of_appTop_injective
    (cumulative_appTop_injective L I p w k b e n)

theorem cumulative_square (n : ℕ) :
    cumulative L I p w k b e n ≫ inclusion L I p w k b e Y C0 n =
      inclusion L I p w k b e Y C0 0 ≫
        (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n := by
  induction n with
  | zero => simp only [cumulative,pow_zero,End.one_def,Category.id_comp,Category.comp_id]
  | succ n ih =>
    change (cumulative L I p w k b e n ≫ transition L I p w k b e n) ≫ _ = _
    rw [Category.assoc,←transition_square,←Category.assoc,ih,pow_succ',End.mul_def,
      Category.assoc]

theorem image_kernel (n : ℕ) :
    ((inclusion L I p w k b e Y C0 0).hom.hom.left ≫
      ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n).hom.hom.left).ker =
        (inclusion L I p w k b e Y C0 n).hom.hom.left.ker := by
  letI := ambient_isAffine L I
  have hs := congrArg (fun f : group L I w b e 0 ⟶ ambientGroup L I => f.hom.hom.left)
    (cumulative_square L I p w k b e Y C0 n)
  change (cumulative L I p w k b e n).hom.hom.left ≫
    (inclusion L I p w k b e Y C0 n).hom.hom.left =
      (inclusion L I p w k b e Y C0 0).hom.hom.left ≫
        ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n).hom.hom.left at hs
  rw [←hs]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (cumulative_appTop_injective L I p w k b e n)

def imageIso (n : ℕ) :
    ((inclusion L I p w k b e Y C0 0).hom.hom.left ≫
      ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^n).hom.hom.left).image ≅
        (group L I w b e n).X.left := by
  letI := inclusion_closed L I p w k b e Y C0 n
  exact eqToIso (congrArg (fun J => J.subscheme) (image_kernel L I p w k b e Y C0 n)) ≪≫
    (asIso (inclusion L I p w k b e Y C0 n).hom.hom.left.toImage).symm

end Feit.SpecialLinearSkewStrictFamilyR8


/-! Terminal wrap for the actual skew radical family. The target is the
constructed image F(U), and the wrap is obtained by the universal property
of its closed inclusion from an equality of full kernel ideal sheaves.
The exact power relation is structural and supplied by the separate actual
prime-word power theorem; no wrap, image or subgroup covariance is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSkewStrictWrapR8
open SpecialLinearSkewStrictFamilyR8 SpecialLinearInnerGraphSchemeR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (e : Equiv.Perm I) (Y C0 : GeneralLinearGroup I L)
  (f : ℕ) (c : Bool) (v : Equiv.Perm I)
local notation "G" => SpecialLinearStrictAlgebraicR8.ambientGroup L I
local notation "psi" => SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y
local notation "Frob" => SpecialLinearPolynomialSchemeR8.word L I p f c v
variable (r : ℕ) (sigma : Aut (SpecialLinearStrictAlgebraicR8.ambientGroup L I))
  (hpower : (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^(r+1)=
    SpecialLinearPolynomialSchemeR8.word L I p f c v ≫ sigma.hom)

abbrev targetGroup := group L I w c v 1
def targetInclusion : targetGroup L I w c v ⟶ G :=
  inclusion L I p w f c v 1 C0 1

theorem corrected_one :
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p f c v 1=Frob := by
  change Frob ≫ (innerHom L I 1).hom=Frob
  rw [map_one]
  change Frob ≫ 𝟙 _=Frob
  exact Category.comp_id _

theorem target_kernel :
    ((inclusion L I p w k b e Y C0 0).hom.hom.left ≫ (Frob).hom.hom.left).ker=
      (targetInclusion L I p w C0 f c v).hom.hom.left.ker := by
  have h := image_kernel L I p w f c v (1:GeneralLinearGroup I L) C0 1
  rw [pow_one,corrected_one] at h
  change ((inclusion L I p w f c v 1 C0 0).hom.hom.left ≫ (Frob).hom.hom.left).ker=
    (inclusion L I p w f c v 1 C0 1).hom.hom.left.ker at h
  change ((inclusion L I p w k b e Y C0 0).hom.hom.left ≫ (Frob).hom.hom.left).ker=
    (inclusion L I p w f c v 1 C0 1).hom.hom.left.ker
  rw [inclusion_zero] at h ⊢
  exact h

def terminal : group L I w b e r ⟶ G :=
  inclusion L I p w k b e Y C0 r ≫ (psi ≫ sigma.inv)

include hpower in
theorem terminal_square :
    cumulative L I p w k b e r ≫ terminal L I p w k b e Y C0 r sigma=
      inclusion L I p w k b e Y C0 0 ≫ Frob := by
  unfold terminal
  calc
    _ = (cumulative L I p w k b e r ≫ inclusion L I p w k b e Y C0 r) ≫
        (psi ≫ sigma.inv) := (Category.assoc _ _ _).symm
    _ = (inclusion L I p w k b e Y C0 0 ≫ ((End.of psi)^r : End G)) ≫
        (psi ≫ sigma.inv) := by rw [cumulative_square]
    _ = inclusion L I p w k b e Y C0 0 ≫ (((End.of psi)^(r+1) : End G) ≫ sigma.inv) := by
      rw [pow_succ',End.mul_def]
      simp only [Category.assoc]
    _ = _ := by rw [hpower]; simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]

include hpower in
theorem terminal_kernel :
    (terminal L I p w k b e Y C0 r sigma).hom.hom.left.ker=
      (targetInclusion L I p w C0 f c v).hom.hom.left.ker := by
  letI := SpecialLinearStrictAlgebraicR8.ambient_isAffine L I
  have hs := congrArg (fun a : group L I w b e 0 ⟶ G => a.hom.hom.left)
    (terminal_square L I p w k b e Y C0 f c v r sigma hpower)
  change (cumulative L I p w k b e r).hom.hom.left ≫
    (terminal L I p w k b e Y C0 r sigma).hom.hom.left =
      (inclusion L I p w k b e Y C0 0).hom.hom.left ≫ (Frob).hom.hom.left at hs
  calc
    _ = ((cumulative L I p w k b e r).hom.hom.left ≫
        (terminal L I p w k b e Y C0 r sigma).hom.hom.left).ker :=
      (AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
        (cumulative_appTop_injective L I p w k b e r)).symm
    _ = _ := by rw [hs]; exact target_kernel L I p w k b e Y C0 f c v

def wrap : group L I w b e r ⟶ targetGroup L I w c v :=
  ClosedGroupSchemeFactorR8.lift L (targetInclusion L I p w C0 f c v)
    (terminal L I p w k b e Y C0 r sigma)
    (inclusion_closed L I p w f c v 1 C0 1)
    (terminal_kernel L I p w k b e Y C0 f c v r sigma hpower).symm.le

theorem wrap_square :
    inclusion L I p w k b e Y C0 r ≫ (psi ≫ sigma.inv)=
      wrap L I p w k b e Y C0 f c v r sigma hpower ≫
        targetInclusion L I p w C0 f c v :=
  (ClosedGroupSchemeFactorR8.lift_fac L _ _ _ _).symm

end Feit.SpecialLinearSkewStrictWrapR8

/-! Actual prime-word terminal wrap: the residual automorphism is the
constructed ordered-norm defect, and its power identity is proved upstream.
Only the structural exponent equality remains; no scheme-power premise is
retained in these concrete endpoints. -/
namespace Feit.SpecialLinearSkewStrictWrapR8
open SpecialLinearSkewStrictFamilyR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (Y C0 : GeneralLinearGroup I L)
  (f : ℕ) (c : Bool) (r : ℕ) (hkr : k*(r+1)=f)

def prime_wrap : group L I w b 1 r ⟶ targetGroup L I w c 1 :=
  wrap L I p w k b 1 Y C0 f c 1 r
    (SpecialLinearPrimePowerDefectR8.sigma L I p k (r+1) b c Y)
    (SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L I p k (r+1) f hkr b c Y)

theorem prime_wrap_square :
    inclusion L I p w k b 1 Y C0 r ≫
      (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y ≫
        (SpecialLinearPrimePowerDefectR8.sigma L I p k (r+1) b c Y).inv)=
      prime_wrap L I p w k b Y C0 f c r hkr ≫
        targetInclusion L I p w C0 f c 1 :=
  wrap_square L I p w k b 1 Y C0 f c 1 r
    (SpecialLinearPrimePowerDefectR8.sigma L I p k (r+1) b c Y)
    (SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L I p k (r+1) f hkr b c Y)

include hkr in
theorem prime_terminal_kernel :
    (terminal L I p w k b 1 Y C0 r
      (SpecialLinearPrimePowerDefectR8.sigma L I p k (r+1) b c Y)).hom.hom.left.ker=
      (targetInclusion L I p w C0 f c 1).hom.hom.left.ker :=
  terminal_kernel L I p w k b 1 Y C0 f c 1 r
    (SpecialLinearPrimePowerDefectR8.sigma L I p k (r+1) b c Y)
    (SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L I p k (r+1) f hkr b c Y)

end Feit.SpecialLinearSkewStrictWrapR8
