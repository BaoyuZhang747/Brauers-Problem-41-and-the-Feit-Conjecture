import Feit.ConjugateWeightAlgebraDescentR7
import Feit.ConjugateWeightBaseChangeR7
import Feit.MatrixSubalgebraTowerUnitsR7

/-! The actual descended rational matrix algebra has, over EVERY larger-field
test algebra, exactly the SAME-h conjugated universal weight centralizer as
its unit image. Tensor cancellation and the constructed descended equivalence
give the literal matrix diagram; no comparison or representability premise
is added. Determinant-one intersections and natural coefficient maps agree. -/

noncomputable section
open scoped TensorProduct
namespace Feit.ConjugateWeightDescentPointsR7
open Matrix ConjugateWeightMatrixAlgebraR7 ConjugateWeightRationalAlgebraR7
open MatrixSubalgebraBaseChangeR7 ConjugateWeightBaseChangeR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

variable (F L I : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)
  (A : Type*) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]

def tensorEquiv : A ⊗[F] rationalAlgebra L I w h F ≃ₐ[A]
    A ⊗[L] conjugateAlgebra L I w h :=
  (NoncommutativeScalarTowerR7.cancel F L A (rationalAlgebra L I w h F)).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A)
      (ConjugateWeightAlgebraDescentR7.descendedEquiv F L I w h e he hh hDescent))

theorem tensorEquiv_tmul (a : A) (b : rationalAlgebra L I w h F) :
    tensorEquiv F L I w h e he hh hDescent A (a ⊗ₜ[F] b)=
      a ⊗ₜ[L] (ConjugateWeightAlgebraDescentR7.descendedEquiv F L I w h e he hh hDescent
        (1 ⊗ₜ[F] b)) := by
  simp [tensorEquiv]

theorem matrix_diagram (x : A ⊗[F] rationalAlgebra L I w h F) :
    baseChange L A I (conjugateAlgebra L I w h)
      (tensorEquiv F L I w h e he hh hDescent A x)=
      baseChange F A I (rationalAlgebra L I w h F) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    rw [tensorEquiv_tmul,baseChange_tmul,baseChange_tmul,
      ConjugateWeightAlgebraDescentR7.descendedEquiv_tmul,one_smul]
    ext i j
    change a*algebraMap L A (algebraMap F L (b.val i j))=a*algebraMap F A (b.val i j)
    rw [←IsScalarTower.algebraMap_apply F L A]

include he hh hDescent in
theorem range_eq :
    LinearMap.range (baseChange F A I (rationalAlgebra L I w h F)).toLinearMap=
      LinearMap.range (baseChange L A I (conjugateAlgebra L I w h)).toLinearMap := by
  ext M
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨tensorEquiv F L I w h e he hh hDescent A x,
      matrix_diagram F L I w h e he hh hDescent A x⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(tensorEquiv F L I w h e he hh hDescent A).symm x,?_⟩
    change baseChange F A I (rationalAlgebra L I w h F)
      ((tensorEquiv F L I w h e he hh hDescent A).symm x)=_
    rw [←matrix_diagram F L I w h e he hh hDescent A,AlgEquiv.apply_symm_apply]
    rfl

include he hh hDescent in
theorem range_eq_conjugateSupport :
    LinearMap.range (baseChange F A I (rationalAlgebra L I w h F)).toLinearMap=
      conjugateSupport I w A L h := by
  rw [range_eq F L I w h e he hh hDescent A,
    ConjugateWeightBaseChangeR7.range_eq_conjugateSupport]

def centralizer : Subgroup (GeneralLinearGroup I A) :=
  (GeneralLinearWeightCentralizerR6.centralizer I w A).comap
    (MulAut.conj (baseMatrix I A L h)).symm.toMonoidHom

theorem mem_centralizer (g : GeneralLinearGroup I A) :
    g∈centralizer L I w h A ↔(baseMatrix I A L h)⁻¹*g*(baseMatrix I A L h)∈
      GeneralLinearWeightCentralizerR6.centralizer I w A := Iff.rfl

include he hh hDescent in
theorem unit_points_eq :
    MatrixSubalgebraUnitFunctorR7.points F A I (rationalAlgebra L I w h F)=
      centralizer L I w h A := by
  ext g
  rw [mem_centralizer,←ConjugateWeightBaseChangeR7.unit_points_iff,
    MatrixSubalgebraUnitFunctorR7.mem_points_iff_range,
    MatrixSubalgebraUnitFunctorR7.mem_points_iff_range,
    range_eq F L I w h e he hh hDescent A]

def unitHom : (A ⊗[F] rationalAlgebra L I w h F)ˣ →* centralizer L I w h A :=
  (MatrixSubalgebraUnitFunctorR7.unitMap F A I (rationalAlgebra L I w h F)).codRestrict
    (centralizer L I w h A) (fun u => by
      rw [←unit_points_eq F L I w h e he hh hDescent A]
      exact ⟨u,rfl⟩)

theorem unitHom_bijective : Function.Bijective (unitHom F L I w h e he hh hDescent A) := by
  constructor
  · intro u v huv
    apply MatrixSubalgebraUnitFunctorR7.unitMap_injective F A I (rationalAlgebra L I w h F)
    exact congrArg Subtype.val huv
  · intro g
    have hg : g.val∈MatrixSubalgebraUnitFunctorR7.points F A I (rationalAlgebra L I w h F) := by
      simpa only [unit_points_eq F L I w h e he hh hDescent A] using g.property
    obtain ⟨u,hu⟩ := hg
    exact ⟨u,Subtype.ext hu⟩

def unitEquiv : (A ⊗[F] rationalAlgebra L I w h F)ˣ ≃* centralizer L I w h A :=
  MulEquiv.ofBijective (unitHom F L I w h e he hh hDescent A)
    (unitHom_bijective F L I w h e he hh hDescent A)

theorem unitEquiv_matrix (u : (A ⊗[F] rationalAlgebra L I w h F)ˣ) :
    (unitEquiv F L I w h e he hh hDescent A u).val=
      MatrixSubalgebraUnitFunctorR7.unitMap F A I (rationalAlgebra L I w h F) u := rfl

include he hh hDescent in
theorem determinant_one_points_eq :
    MatrixSubalgebraUnitFunctorR7.points F A I (rationalAlgebra L I w h F) ⊓
      (GeneralLinearGroup.det : GeneralLinearGroup I A →* Aˣ).ker=
    centralizer L I w h A ⊓ (GeneralLinearGroup.det : GeneralLinearGroup I A →* Aˣ).ker := by
  rw [unit_points_eq F L I w h e he hh hDescent A]

variable (C : Type*) [CommRing C] [Algebra F C] [Algebra L C] [IsScalarTower F L C]

include he hh hDescent in
theorem centralizer_map_mem (f : A →ₐ[L] C) (g : GeneralLinearGroup I A)
    (hg : g∈centralizer L I w h A) :
    GeneralLinearGroup.map f.toRingHom g∈centralizer L I w h C := by
  rw [←unit_points_eq F L I w h e he hh hDescent A] at hg
  rw [←unit_points_eq F L I w h e he hh hDescent C]
  exact MatrixSubalgebraUnitFunctorR7.points_map_mem F A I (rationalAlgebra L I w h F)
    C (f.restrictScalars F) g hg

theorem unitEquiv_naturality (f : A →ₐ[L] C)
    (u : (A ⊗[F] rationalAlgebra L I w h F)ˣ) :
    (unitEquiv F L I w h e he hh hDescent C
      (Units.map (Algebra.TensorProduct.map (f.restrictScalars F)
        (AlgHom.id F (rationalAlgebra L I w h F))).toMonoidHom u)).val=
      GeneralLinearGroup.map f.toRingHom (unitEquiv F L I w h e he hh hDescent A u).val := by
  exact (MatrixSubalgebraUnitFunctorR7.unitMap_naturality F A I (rationalAlgebra L I w h F)
    C (f.restrictScalars F) u).symm

end Feit.ConjugateWeightDescentPointsR7
