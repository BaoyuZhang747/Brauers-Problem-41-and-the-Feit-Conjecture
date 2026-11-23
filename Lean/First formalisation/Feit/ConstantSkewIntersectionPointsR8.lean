import Feit.ConstantSkewSpecialLinearLangR8
import Feit.ConjugatedStrictFactorizationR8

/-! The full scheme-theoretic intersection in the actual constant-radical
skew Lang construction, on every coefficient algebra including nonreduced
and zero algebras. The transported head is removed only by its genuine
U1 automorphism square. -/
noncomputable section
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Limits Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConstantSkewIntersectionPointsR8
open ConstantSkewSpecialLinearLangR8 SpecialLinearAmbientSchemeR6
open SpecialLinearCorrectedWordConjugationR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP L p]
variable (w : I → ℤ) (k : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (Y C0 : GeneralLinearGroup I L) (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
variable (sigma : Aut (ambient L I)) (u1 : Aut (radical L I w b e 1))
variable (hhead : radicalInclusion L I p w k b e Y C0 1 ≫ sigma.inv=
  u1.inv ≫ radicalInclusion L I p w k b e Y C0 1)
variable (A : CommAlgCat L)
local notation "S" => (algSpec (CommRingCat.of L)).obj (op A)

def pattern (v : I → ℤ) (C : GeneralLinearGroup I L) (g : S ⟶ (ambient L I).X) : Prop :=
  ∀i j,v i≤v j →
    ((SpecialLinearConjugateCoordinatesR7.conjugation I A
      (GeneralLinearInnerSchemeR7.baseMatrix L I C A)).symm
      (ambientPointEquiv L I A g)).val i j=(1 : Matrix I I A) i j

theorem radical_factor_iff (g : S ⟶ (ambient L I).X) :
    (∃x : S ⟶ (radical L I w b e 0).X,
      x ≫ (radicalInclusion L I p w k b e Y C0 0).hom.hom=g) ↔
    pattern L I A w C0 g := by
  exact ConjugatedStrictFactorizationR8.strict_factor_iff L I w C0 A g

theorem first_factor_iff (g : S ⟶ (ambient L I).X) :
    (∃x : S ⟶ (radical L I w b e 1).X,
      x ≫ (radicalInclusion L I p w k b e Y C0 1).hom.hom=g) ↔
    pattern L I A (SpecialLinearStrictPolynomialR8.targetWeight I w b e)
      (Y * matrixWord L I p k b e C0) g := by
  exact ConjugatedStrictFactorizationR8.strict_factor_iff L I
    (SpecialLinearStrictPolynomialR8.targetWeight I w b e)
    (Y * matrixWord L I p k b e C0) A g

include hhead in
 theorem image_factor_iff (d : Fin (r+1)) (g : S ⟶ (ambient L I).X) :
    (∃x : S ⟶ (imageFactors L I w b e r d).X,
      x ≫ (imageInclusionAt L I p w k b e Y C0 r sigma d).hom.hom=g) ↔
    pattern L I A (SpecialLinearStrictPolynomialR8.targetWeight I w b e)
      (Y * matrixWord L I p k b e C0) g := by
  refine Fin.cases ?_ (fun _=>?_) d
  · change (∃x : S ⟶ (radical L I w b e 1).X,
      x ≫ (radicalInclusion L I p w k b e Y C0 1 ≫ sigma.inv).hom.hom=g) ↔ _
    rw [GroupSchemeProductFactorizationR8.head_factor_iff L
      (radicalInclusion L I p w k b e Y C0 1) sigma u1 hhead]
    exact first_factor_iff L I p w k b e Y C0 A g
  · exact first_factor_iff L I p w k b e Y C0 A g

include hhead in
 theorem full_intersection_factor_iff (g : S ⟶ (∏ᶜ ambientFactors L I r).X) :
    (∃!x : S ⟶ (GroupSchemeIntersectionR8.group L
      (constantInclusion L I p w k b e Y C0 r)
      (imageInclusion L I p w k b e Y C0 r sigma)).X,
      x ≫ (GroupSchemeIntersectionR8.inclusion L
        (constantInclusion L I p w k b e Y C0 r)
        (imageInclusion L I p w k b e Y C0 r sigma)).hom.hom=g) ↔
    ∀d : Fin (r+1),
      pattern L I A w C0 (g ≫ (Pi.π (ambientFactors L I r) d).hom.hom) ∧
      pattern L I A (SpecialLinearStrictPolynomialR8.targetWeight I w b e)
        (Y * matrixWord L I p k b e C0)
        (g ≫ (Pi.π (ambientFactors L I r) d).hom.hom) := by
  rw [←GroupSchemeIntersectionR8.factorization_iff L
    (constantInclusion L I p w k b e Y C0 r)
    (imageInclusion L I p w k b e Y C0 r sigma)
    (constantInclusion_closed L I p w k b e Y C0 r)
    (imageInclusion_closed L I p w k b e Y C0 r sigma)]
  unfold constantInclusion imageInclusion
  rw [GroupSchemeProductFactorizationR8.product_factor_iff,
    GroupSchemeProductFactorizationR8.product_factor_iff]
  simp_rw [radical_factor_iff L I p w k b e Y C0 A,
    image_factor_iff L I p w k b e Y C0 r sigma u1 hhead A]
  exact forall_and.symm

end Feit.ConstantSkewIntersectionPointsR8
