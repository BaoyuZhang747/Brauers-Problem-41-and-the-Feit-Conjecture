import Feit.SpecialLinearStrictPolynomialR8
import Feit.SpecialLinearStrictAffineR6
import Feit.ImportedMvPolynomialExpandR6

/-! The actual prime-power operation on strict matrices pulls coordinate
variables back to their p^r powers while fixing base coefficients. Its exact
polynomial coordinate map is injective; no surjectivity on arbitrary algebras
or new Frobenius hypothesis is used. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictCoordinatePowerR8
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6
open SpecialLinearStrictCoordinateR6 SpecialLinearStrictAffineR6
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p] (w : I → ℤ)

local instance coordinateCommRing : CommRing (KernelRing K I w) :=
  SpecialLinearStrictHopfR6.kernelCommRing K I w
local instance coordinateAlgebra : Algebra K (KernelRing K I w) :=
  SpecialLinearStrictHopfR6.kernelAlgebra K I w

def pullback (r : ℕ) : KernelRing K I w →ₐ[K] KernelRing K I w :=
  fromKernel K I w (kernelMap I w
    (SpecialLinearPolynomialActionsR8.scalarPower K p r (KernelRing K I w))
    (toKernel K I w (AlgHom.id K _)))

theorem pullback_entry (r : ℕ) (ij : PositiveEntry I w) :
    pullback K I p w r (entryCoordinate K I w ij)=
      entryCoordinate K I w ij^(p^r) := by
  rw [pullback,entryCoordinate,SpecialLinearStrictHopfR6.entry,fromKernel_entry]
  exact congrArg (fun x : KernelRing K I w=>x^(p^r))
    (congrFun (universal_entries K I w) ij)

theorem polynomial_square (r : ℕ) :
    (toPolynomial K I w).comp (pullback K I p w r)=
      (MvPolynomial.expand (p^r)).comp (toPolynomial K I w) := by
  have hh : ((toPolynomial K I w).comp (pullback K I p w r)).comp
      (fromPolynomial K I w)=
      ((MvPolynomial.expand (p^r)).comp (toPolynomial K I w)).comp
        (fromPolynomial K I w) := by
    apply MvPolynomial.algHom_ext
    intro ij
    change toPolynomial K I w (pullback K I p w r
      (fromPolynomial K I w (MvPolynomial.X ij)))=
      MvPolynomial.expand (p^r) (toPolynomial K I w
        (fromPolynomial K I w (MvPolynomial.X ij)))
    rw [fromPolynomial_X,pullback_entry,map_pow,toPolynomial_entry,MvPolynomial.expand_X]
  apply AlgHom.ext
  intro x
  have hx := AlgHom.congr_fun hh (toPolynomial K I w x)
  change toPolynomial K I w (pullback K I p w r
    (fromPolynomial K I w (toPolynomial K I w x)))=
    MvPolynomial.expand (p^r) (toPolynomial K I w
      (fromPolynomial K I w (toPolynomial K I w x))) at hx
  have he : fromPolynomial K I w (toPolynomial K I w x)=x :=
    AlgHom.congr_fun (fromPolynomial_toPolynomial K I w) x
  rw [he] at hx
  exact hx

theorem pullback_injective (r : ℕ) : Function.Injective (pullback K I p w r) := by
  intro x y hxy
  apply (polynomialEquiv K I w).injective
  apply MvPolynomial.expand_injective (pow_pos (Fact.out : p.Prime).pos r)
  have hx := AlgHom.congr_fun (polynomial_square K I p w r) x
  have hy := AlgHom.congr_fun (polynomial_square K I p w r) y
  exact hx.symm.trans ((congrArg (toPolynomial K I w) hxy).trans hy)

end Feit.SpecialLinearStrictCoordinatePowerR8
