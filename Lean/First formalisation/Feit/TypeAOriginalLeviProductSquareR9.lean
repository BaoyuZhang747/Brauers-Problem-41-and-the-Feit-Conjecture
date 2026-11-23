import Feit.TypeALeviResidualBaseChangeR9
import Feit.SpecialLinearLeviPrimeWordR8
import Feit.HomogeneousQuotientProductNaturalityR8

/-! WORK ONLY: the literal original C0 conjugation identifies normalized
local Levi words with original corrected words, on every coefficient algebra
and on the actual product group schemes. Local residuals are matrix equations,
not supplied compatibility conclusions. A cyclic application must separately
supply its actual graph-corrected wrap residual; no wrap is inferred here.
The standard Levi and its C0-conjugated embedding remain distinct. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOriginalLeviProductSquareR9
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open GeneralLinearInnerSchemeR7

variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]

section Component
variable (k : ℕ) (b : Bool) (v : Equiv.Perm I) (C Y R : GeneralLinearGroup I L)
  (hres : C⁻¹*Y*matrixAction L (iterateFrobeniusEquiv L p k) b C=R*permutationUnit L v)
local notation "G" => specialGroup L I (fun _=>0)

include hres in
private theorem forward_equation :
    Y*permutationUnit L (1:Equiv.Perm I)*
      matrixAction L (iterateFrobeniusEquiv L p k) b C=C*R*permutationUnit L v := by
  have hp : permutationUnit L (1:Equiv.Perm I)=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits)
  calc
    _=C*(C⁻¹*Y*matrixAction L (iterateFrobeniusEquiv L p k) b C) := by rw [hp]; group
    _=_ := by rw [hres]; group

include hres in
/-- The ambient scheme square is derived from the same all-A matrix equation. -/
theorem component_scheme_square :
    (SpecialLinearInnerSchemeR8.schemeIso L I C).hom ≫
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y =
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b v R ≫
      (SpecialLinearInnerSchemeR8.schemeIso L I C).hom := by
  apply SpecialLinearNaturalSchemeMapR8.scheme_hom_ext L I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [SpecialLinearCorrectedPrimeSchemeR8.point,
    SpecialLinearConjugateAmbientSchemeR8.inner_point,
    SpecialLinearConjugateAmbientSchemeR8.inner_point,
    SpecialLinearCorrectedPrimeSchemeR8.point]
  apply SpecialLinearGroup.toGL_injective
  simp only [SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearFrobeniusConjugacySchemeR8.operation_toGL]
  exact TypeALeviResidualBaseChangeR9.polynomial_conjugation_square
    (I:=I) (L:=L) (b:=b) (v:=v) (C:=C) (Y:=Y) (R:=R)
    (A:=A) (p:=p) (k:=k) (hpoly:=hres) _

variable (w : I→ℤ) (hR : R∈GeneralLinearWeightCentralizerR6.centralizer I w L)
  (hv : ∀i j,w (v i)=w (v j) ↔ w i=w j)

/-- The existing restriction construction uses the literal original inclusion. -/
def componentLower : End (specialGroup L I w) :=
  SpecialLinearLeviPrimeWordR8.lowerWord L I p k b 1 v Y C R
    (forward_equation L I p k b v C Y R hres) w hR hv

theorem componentLower_square :
    componentLower L I p k b v C Y R hres w hR hv ≫
      SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C =
    SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C ≫
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y :=
  SpecialLinearLeviPrimeWordR8.lowerWord_square L I p k b 1 v Y C R
    (forward_equation L I p k b v C Y R hres) w hR hv

/-- Its SAME standard-Levi point is the normalized R/permutation word. -/
theorem componentLower_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L I w).X) :
    (pointEquiv L I w A
      (x ≫ (componentLower L I p k b v C Y R hres w hR hv).hom.hom)).val =
    SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I R A)
      (SpecialLinearFrobeniusConjugacySchemeR8.operation L I p k b A v
        (pointEquiv L I w A x).val) :=
  SpecialLinearLeviPrimeWordR8.lowerWord_point L I p k b 1 v Y C R
    (forward_equation L I p k b v C Y R hres) w hR hv A x
end Component

section Product
variable (J : Type) [Fintype J] (t : J→J)
  (step : J→ℕ) (graph : J→Bool) (v : J→Equiv.Perm I)
  (C : GeneralLinearGroup I L) (Y R : J→GeneralLinearGroup I L)
  (hres : ∀j,C⁻¹*Y j*matrixAction L (iterateFrobeniusEquiv L p (step j))
    (graph j) C=R j*permutationUnit L (v j))

/-- The source of target j is t j; its local word is indexed by that source. -/
def matrixProduct (A : Type) [CommRing A] [Algebra L A]
    (x : J→GeneralLinearGroup I A) : J→GeneralLinearGroup I A := fun j=>
  baseMatrix L I (Y (t j)) A*
    TypeATorusForwardConjugationR8.matrixWord L I p (step (t j)) (graph (t j))
      (v (t j)) A (x (t j))*(baseMatrix L I (Y (t j)) A)⁻¹

include hres in
theorem product_all_algebra_square (A : Type) [CommRing A] [Algebra L A]
    (x : J→GeneralLinearGroup I A) :
    matrixProduct L I p J t step graph (fun _=>1) Y A
      (fun j=>baseMatrix L I C A*x j*(baseMatrix L I C A)⁻¹) =
    fun j=>baseMatrix L I C A*
      matrixProduct L I p J t step graph v R A x j*(baseMatrix L I C A)⁻¹ := by
  funext j
  exact TypeALeviResidualBaseChangeR9.polynomial_conjugation_square
    (I:=I) (L:=L) (b:=graph (t j)) (v:=v (t j)) (C:=C)
    (Y:=Y (t j)) (R:=R (t j)) (A:=A) (p:=p) (k:=step (t j))
    (hpoly:=hres (t j)) (x (t j))

/-- C_j=C0*H_j is the original chart, without asserting C_j lies in standard WF. -/
theorem chart_conjugation (H : J→GeneralLinearGroup I L)
    (A : Type) [CommRing A] [Algebra L A] (x : J→GeneralLinearGroup I A) :
    (fun j=>baseMatrix L I C A*
      (baseMatrix L I (H j) A*x j*(baseMatrix L I (H j) A)⁻¹)*
      (baseMatrix L I C A)⁻¹) =
    fun j=>baseMatrix L I (C*H j) A*x j*(baseMatrix L I (C*H j) A)⁻¹ := by
  funext j
  simp only [baseMatrix,map_mul]
  group

local notation "G" => specialGroup L I (fun _=>0)
local notation "orig" j => SpecialLinearCorrectedPrimeSchemeR8.morphism L I p
  (step j) (graph j) 1 (Y j)
local notation "norm" j => SpecialLinearCorrectedPrimeSchemeR8.morphism L I p
  (step j) (graph j) (v j) (R j)

include hres in
/-- Existing product naturality lifts the derived local ambient square. -/
theorem product_scheme_square :
    HomogeneousQuotientFiniteProductR8.inclusion L J (fun _=>G) (fun _=>G)
      (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L I C).hom) ≫
      HomogeneousQuotientProductNaturalityR8.groupMap L J (fun _=>G) (fun _=>G)
        t (fun j=>orig (t j)) =
    HomogeneousQuotientProductNaturalityR8.groupMap L J (fun _=>G) (fun _=>G)
      t (fun j=>norm (t j)) ≫
      HomogeneousQuotientFiniteProductR8.inclusion L J (fun _=>G) (fun _=>G)
        (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L I C).hom) :=
  HomogeneousQuotientProductNaturalityR8.inclusion_square L J
    (fun _=>G) (fun _=>G) (fun _=>G) (fun _=>G)
    (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L I C).hom)
    (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L I C).hom)
    t (fun j=>orig (t j)) (fun j=>norm (t j))
    (fun j=>component_scheme_square L I p (step (t j)) (graph (t j))
      (v (t j)) C (Y (t j)) (R (t j)) (hres (t j)))

variable (w : I→ℤ)
  (hR : ∀j,R j∈GeneralLinearWeightCentralizerR6.centralizer I w L)
  (hv : ∀j i h,w (v j i)=w (v j h) ↔ w i=w h)
local notation "M" => specialGroup L I w

/-- The product lower inclusion is still the actual C0-conjugated inclusion. -/
theorem product_lower_square :
    HomogeneousQuotientFiniteProductR8.inclusion L J (fun _=>G) (fun _=>M)
      (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C) ≫
      HomogeneousQuotientProductNaturalityR8.groupMap L J (fun _=>G) (fun _=>G)
        t (fun j=>orig (t j)) =
    HomogeneousQuotientProductNaturalityR8.groupMap L J (fun _=>M) (fun _=>M)
      t (fun j=>componentLower L I p (step (t j)) (graph (t j)) (v (t j))
        C (Y (t j)) (R (t j)) (hres (t j)) w (hR (t j)) (hv (t j))) ≫
      HomogeneousQuotientFiniteProductR8.inclusion L J (fun _=>G) (fun _=>M)
        (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C) :=
  HomogeneousQuotientProductNaturalityR8.inclusion_square L J
    (fun _=>G) (fun _=>M) (fun _=>G) (fun _=>M)
    (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C)
    (fun _=>SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C)
    t (fun j=>orig (t j))
    (fun j=>componentLower L I p (step (t j)) (graph (t j)) (v (t j))
      C (Y (t j)) (R (t j)) (hres (t j)) w (hR (t j)) (hv (t j)))
    (fun j=>(componentLower_square L I p (step (t j)) (graph (t j)) (v (t j))
      C (Y (t j)) (R (t j)) (hres (t j)) w (hR (t j)) (hv (t j))).symm)
end Product
end Feit.TypeAOriginalLeviProductSquareR9
