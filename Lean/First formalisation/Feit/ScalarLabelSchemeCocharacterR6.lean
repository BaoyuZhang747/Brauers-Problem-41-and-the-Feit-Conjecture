import Feit.IntegerWeightSchemeCocharacterR6
import Feit.IntegerWeightLaurentCentralizerR6
import Feit.ScalarLabelProjectiveCocharacterR6

/-! Genuine affine group-scheme cocharacters attached to the original scalar
labels, with their exact Laurent matrix and full matrix-centralizer action.
No geometric semisimple-parameter comparison or algebraic Levi claim. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
namespace Feit.ScalarLabelSchemeCocharacterR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelProjectiveCocharacterR6 IntegerWeightSchemeCocharacterR6
open IntegerWeightHopfCoordinatesR6 IntegerWeightLaurentCentralizerR6
open FullProjectiveCentralizerR6 WeightedScalarStabilizerR6

universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

def sourceCocharacter (x : Lˣ) :
    multiplicativeGroup L ⟶ diagonalGroup L (Index L phi d n lam) :=
  cocharacter L _ (sourceWeights L phi d n lam x)

def sourcePullback (x : Lˣ) :
    CoordinateAlgebra L (Index L phi d n lam) →+* LaurentPolynomial L :=
  (Spec.preimage (sourceCocharacter L phi d n lam x).hom.hom.left).hom

theorem source_pullback_matrix (x : Lˣ) :
    Units.map (sourcePullback L phi d n lam x).mapMatrix.toMonoidHom
      (diagonalCoordinates L (Index L phi d n lam))=
        IntegerWeightCocharacterLaurentR3.coordinates L (sourceWeights L phi d n lam x) :=
  coordinatePullback_matrix L _ _

theorem source_pullback_determinant (x : Lˣ) :
    sourcePullback L phi d n lam x
      (AddMonoidAlgebra.single (fun _ : Index L phi d n lam => (1:ℤ)) 1)=1 :=
  coordinatePullback_determinant L _ _ (source_weights_sum L phi d n lam x)

theorem source_fullCentralizer_commutes (x : Lˣ)
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    constantUnits L g.val *
        Units.map (sourcePullback L phi d n lam x).mapMatrix.toMonoidHom
          (diagonalCoordinates L (Index L phi d n lam))=
      Units.map (sourcePullback L phi d n lam x).mapMatrix.toMonoidHom
          (diagonalCoordinates L (Index L phi d n lam)) * constantUnits L g.val := by
  rw [source_pullback_matrix]
  exact (units_commutes_iff L _ g.val).mpr
    (source_fullCentralizer_le L phi d n lam x g.property)

theorem source_ne_constant_weight_cocharacter (x y : Lˣ)
    (hx : weight L phi d n lam x≠0) (hy : weight L phi d n lam y≠0)
    (hxy : x⁻¹*y∉stabilizer (weight L phi d n lam)) (c : ℤ) :
    sourceCocharacter L phi d n lam x≠cocharacter L (Index L phi d n lam) (fun _ => c) := by
  intro h
  have hw := cocharacter_injective L (Index L phi d n lam) h
  have hp := source_two_orbits_proper L phi d n lam x y hx hy hxy
  apply hp
  apply top_unique
  intro g hg
  change ∀ i j, sourceWeights L phi d n lam x i-sourceWeights L phi d n lam x j≠0 → g.val i j=0
  intro i j hij
  rw [hw] at hij
  exact False.elim (hij (sub_self c))

end Feit.ScalarLabelSchemeCocharacterR6
