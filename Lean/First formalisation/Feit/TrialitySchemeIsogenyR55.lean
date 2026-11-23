import Feit.TrialityOriginalIsogenyR55
import Feit.TrialityOriginalBorelCasesR55

/-! Apply the isogeny calculation to the actual two group-scheme objects.
Both point squares are derived from the original scheme squares. The same
fixed-point projection transports the assembled adjoint character construction
to the simply connected fixed group. Original D4/source interpretation and
all-character raw-case population remain explicit application obligations. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialitySchemeIsogenyR55
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

variable (k : Type) [Field k]
  {SC AD : Grp (Over (Spec (CommRingCat.of k)))}

def pointMap (pi : SC ⟶ AD) : (base k ⟶ SC.X) →* (base k ⟶ AD.X) where
  toFun x := x ≫ pi.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' x y := MonObj.mul_comp x y _

theorem point_square (pi : SC ⟶ AD) (F : End SC) (G : End AD)
    (hsquare : F ≫ pi = pi ≫ G) (x : base k ⟶ SC.X) :
    pointMap k pi (pointEnd k F x) = pointEnd k G (pointMap k pi x) := by
  have h := congrArg (fun f : SC ⟶ AD => x ≫ f.hom.hom) hsquare
  change x ≫ (F.hom.hom ≫ pi.hom.hom) = x ≫ (pi.hom.hom ≫ G.hom.hom) at h
  exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

variable (pi : SC ⟶ AD) (F : End SC) (G : End AD)
  (hF : F ≫ pi = pi ≫ G)
  [Finite (pointMap k pi).ker]
  (hpi : Function.Surjective (pointMap k pi))
  (hfix : ∀ z, pointMap k pi z = 1 → pointEnd k F z = z → z = 1)

def fixedEquiv : fixedPoints k F ≃* fixedPoints k G :=
  TrialityOriginalIsogenyR55.fixedEquiv (pointMap k pi) (pointEnd k F)
    (pointEnd k G) (point_square k pi F G hF) hpi hfix

@[simp] theorem fixedEquiv_val (x : fixedPoints k F) :
    (fixedEquiv k pi F G hF hpi hfix x).val = x.val ≫ pi.hom.hom := rfl

theorem prime_frobenius (FpSC : End SC) (FpAD : End AD)
    (hFp : FpSC ≫ pi = pi ≫ FpAD)
    (hcommSC : F ≫ FpSC = FpSC ≫ F)
    (hcommAD : G ≫ FpAD = FpAD ≫ G)
    (hbijSC : Function.Bijective (pointEnd k FpSC))
    (hbijAD : Function.Bijective (pointEnd k FpAD))
    (x : fixedPoints k F) :
    fixedEquiv k pi F G hF hpi hfix
      (CommutingFixedRestrictionR12.automorphism (pointEnd k F) (pointEnd k FpSC)
        (point_square k F FpSC FpSC hcommSC.symm) hbijSC x) =
      CommutingFixedRestrictionR12.automorphism (pointEnd k G) (pointEnd k FpAD)
        (point_square k G FpAD FpAD hcommAD.symm) hbijAD
        (fixedEquiv k pi F G hF hpi hfix x) := by
  apply Subtype.ext
  exact point_square k pi FpSC FpAD hFp x.val

include hF hpi hfix in
theorem source_condition [Fintype (fixedPoints k G)]
    (hcases : ∀ chi : Irr (fixedPoints k G),
      TrialityOriginalBorelCasesR55.RawCase k AD G chi) :
    CyclotomicSourceCondition (fixedPoints k F) :=
  TrialityOriginalBorelCasesR55.source_condition k AD G
    (fixedEquiv k pi F G hF hpi hfix).symm hcases

include hF hpi in
theorem odd_source_condition [Fintype (fixedPoints k G)]
    (a b c : base k ⟶ SC.X)
    (hcensus : ∀ z, pointMap k pi z = 1 → z = 1 ∨ z = a ∨ z = b ∨ z = c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hFa : pointEnd k F a = b) (hFb : pointEnd k F b = c)
    (hFc : pointEnd k F c = a)
    (hcases : ∀ chi : Irr (fixedPoints k G),
      TrialityOriginalBorelCasesR55.RawCase k AD G chi) :
    CyclotomicSourceCondition (fixedPoints k F) :=
  source_condition k pi F G hF hpi
    (TrialityOriginalIsogenyR55.three_cycle_fixed_kernel
      (pointMap k pi) (pointEnd k F) a b c hcensus hab hbc hca hFa hFb hFc) hcases

include hF hpi in
theorem even_source_condition [Fintype (fixedPoints k G)]
    (hker : ∀ z, pointMap k pi z = 1 → z = 1)
    (hcases : ∀ chi : Irr (fixedPoints k G),
      TrialityOriginalBorelCasesR55.RawCase k AD G chi) :
    CyclotomicSourceCondition (fixedPoints k F) :=
  source_condition k pi F G hF hpi (fun z hz _ => hker z hz) hcases

end Feit.TrialitySchemeIsogenyR55
