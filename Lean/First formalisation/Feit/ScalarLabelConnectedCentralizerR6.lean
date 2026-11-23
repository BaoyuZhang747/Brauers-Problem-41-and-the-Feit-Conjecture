import Feit.GeneralLinearCentralizerIntegralR6
import Feit.ScalarLabelCentralizerSchemeR6

/-! The original two-orbit scalar-label construction gives the same integral,
connected, proper closed GL subgroup containing the original field-valued full
projective centralizer. This does not identify a PGL identity component or a Levi. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ScalarLabelConnectedCentralizerR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelProjectiveCocharacterR6 FullProjectiveCentralizerR6
open GeneralLinearCentralizerSchemeR6 GeneralLinearCentralizerIntegralR6
open WeightedScalarStabilizerR6

universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

theorem two_orbits_integral_connected_closed_proper (x y : Lˣ)
    (hx : weight L phi d n lam x≠0) (hy : weight L phi d n lam y≠0)
    (hxy : x⁻¹*y∉stabilizer (weight L phi d n lam)) :
    IsIntegral (centralizerGroup L (Index L phi d n lam)
      (sourceWeights L phi d n lam x)).X.left ∧
    ConnectedSpace (centralizerGroup L (Index L phi d n lam)
      (sourceWeights L phi d n lam x)).X.left ∧
    IsClosedImmersion (inclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam x)).hom.hom.left ∧
    ¬ IsIso (inclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam x)).hom.hom ∧
    ∀ g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam),
      ∃ p : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
          (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam x)).X,
        p ≫ (inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam x)).hom.hom=
          (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam)
            (CommAlgCat.of L L)).symm g.val :=
  ⟨centralizer_isIntegral L _ _,centralizer_connected L _ _,
    ScalarLabelCentralizerSchemeR6.two_orbits_closed_proper L phi d n lam x y hx hy hxy⟩

end Feit.ScalarLabelConnectedCentralizerR6
