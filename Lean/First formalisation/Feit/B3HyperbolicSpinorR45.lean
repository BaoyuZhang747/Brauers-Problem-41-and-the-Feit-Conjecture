import Feit.B3UnitaryEightPerfectR43
import Feit.OddOrthogonalThirdTorusR34
import Feit.SL2BruhatCoordinatesR19

/-! The original U3 hyperbolic spinor calculation, using only the precise
reflection norm definition (Grove, printed pp.75--76) and cited SL3
perfectness. Two literal plane-reflection matrices multiply to the scaling
matrix; determinant correction then derives the GL3 block formula. This
formula is NOT taken as a source input. The original Q(x,y)=xy plane
coordinates, plane/block inclusion equality, and published perfectness
application remain explicit. No general spinor theory is reconstructed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3HyperbolicSpinorR45
open Matrix OddOrthogonalThirdTorusR34 OddOrthogonalSpinorTorusR34
open scoped MatrixGroups

variable {F P D : Type*} [Field F] [Finite F] [Group P] [Group D]
    (matrix : P →* GL (Fin 2) F) (hmatrix : Function.Injective matrix)
    (reflection scaling : Fˣ → P)
    (hreflection : ∀ a, (matrix (reflection a) : Matrix (Fin 2) (Fin 2) F) =
      !![0, -((a⁻¹ : Fˣ) : F); -(a : F), 0])
    (hscaling : ∀ a, (matrix (scaling a) : Matrix (Fin 2) (Fin 2) F) =
      !![(a : F), 0; 0, ((a⁻¹ : Fˣ) : F)])

include hmatrix hreflection hscaling in
theorem reflection_product (a : Fˣ) : reflection 1 * reflection a = scaling a := by
  apply hmatrix
  rw [map_mul]
  apply Units.ext
  change (matrix (reflection 1) : Matrix (Fin 2) (Fin 2) F) *
    (matrix (reflection a) : Matrix (Fin 2) (Fin 2) F) = _
  rw [hreflection, hreflection, hscaling]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two]

variable (plane : P →* D) (theta : D →* SquareClasses F)
    (hreflectionNorm : ∀ a, theta (plane (reflection a)) =
      QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range a)

include hmatrix hreflection hscaling hreflectionNorm in
theorem scaling_spinor (a : Fˣ) : theta (plane (scaling a)) =
    QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range a := by
  rw [← reflection_product matrix hmatrix reflection scaling hreflection hscaling a,
    map_mul, map_mul, hreflectionNorm, hreflectionNorm, map_one, one_mul]

variable (block : GL (Fin 3) F →* D)
    (hthird : ∀ a, block (third a) = plane (scaling a))
    (hSL3 : Group.IsPerfect (SL(3, F)))

include hSL3 in
theorem special_spinor_one (g : SL(3, F)) :
    theta (block (SpecialLinearGroup.toGL g)) = 1 := by
  letI : Group.IsPerfect (SL(3, F)) := hSL3
  let f : SL(3, F) →* SquareClasses F := theta.comp (block.comp SpecialLinearGroup.toGL)
  letI : Group.IsPerfect f.range := Group.IsPerfect.range f
  letI : IsMulCommutative f.range := ⟨⟨fun x y =>
    Subtype.ext (mul_comm (x : SquareClasses F) (y : SquareClasses F))⟩⟩
  letI : Subsingleton f.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  have he : (⟨f g, ⟨g, rfl⟩⟩ : f.range) = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val he

include hmatrix hreflection hscaling hreflectionNorm hthird hSL3 in
/-- Original determinant correction derives the block spinor formula. -/
theorem block_spinor (g : GL (Fin 3) F) : theta (block g) =
    QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range (GeneralLinearGroup.det g) := by
  let t := third (GeneralLinearGroup.det g)
  let c := g * t⁻¹
  have hdet : GeneralLinearGroup.det c = 1 := by
    dsimp only [c, t]
    rw [map_mul, map_inv, third_det, mul_inv_cancel]
  let k : SL(3, F) := ⟨(c : Matrix (Fin 3) (Fin 3) F), by
    exact congrArg (fun a : Fˣ => (a : F)) hdet⟩
  have hk : SpecialLinearGroup.toGL k = c := by
    apply Units.ext
    rfl
  have hc := special_spinor_one theta block hSL3 k
  rw [hk] at hc
  change theta (block (g * t⁻¹)) = 1 at hc
  rw [map_mul, map_inv, map_mul, map_inv] at hc
  have he : theta (block g) = theta (block t) := mul_inv_eq_one.mp hc
  rw [he]
  dsimp only [t]
  rw [hthird]
  exact scaling_spinor matrix hmatrix reflection scaling hreflection hscaling
    plane theta hreflectionNorm (GeneralLinearGroup.det g)

end Feit.B3HyperbolicSpinorR45
