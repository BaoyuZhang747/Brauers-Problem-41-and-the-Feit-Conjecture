import Feit.GeneralLinearCentralizerProductSchemeR6
import Feit.GeneralLinearCentralizerIntegralR6
import Feit.SpecialLinearCentralizerIntegralR6

/-! Transport of the actual block product and integral scheme structure through
an isomorphism of group objects. These conclusions do not assert parabolicity,
reductivity, or Levi recognition. Concrete consumers supply their proved iso. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.CentralizerGroupIsoGeometryR7
universe u
variable (K : Type u) [CommRing K]

def schemeIso {G H : Grp (Over (Spec (CommRingCat.of K)))} (e : G ≅ H) :
    G.X.left ≅ H.X.left where
  hom := e.hom.hom.hom.left
  inv := e.inv.hom.hom.left
  hom_inv_id := congrArg (fun f : G ⟶ G => f.hom.hom.left) e.hom_inv_id
  inv_hom_id := congrArg (fun f : H ⟶ H => f.hom.hom.left) e.inv_hom_id

def overIso {G H : Grp (Over (Spec (CommRingCat.of K)))} (e : G ≅ H) :
    G.X ≅ H.X where
  hom := e.hom.hom.hom
  inv := e.inv.hom.hom
  hom_inv_id := congrArg (fun f : G ⟶ G => f.hom.hom) e.hom_inv_id
  inv_hom_id := congrArg (fun f : H ⟶ H => f.hom.hom) e.inv_hom_id

variable (I : Type u) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (G : Grp (Over (Spec (CommRingCat.of K))))

def blockGroupIso (e : G ≅ GeneralLinearCentralizerSchemeR6.centralizerGroup K I w) :
    G ≅ GeneralLinearCentralizerProductSchemeR6.blockProductGroup K I w :=
  e ≪≫ GeneralLinearCentralizerProductSchemeR6.centralizerProductIso K I w

def blockProductIso (e : G ≅ GeneralLinearCentralizerSchemeR6.centralizerGroup K I w) :
    G.X ≅ ∏ᶜ (fun a : WeightedZeroGradeBlocksR3.Weight w =>
      (GeneralLinearAffineGroupR6.generalLinearGroup K (WeightedZeroGradeBlocksR3.Fiber w a)).X) :=
  overIso K (blockGroupIso K I w G e) ≪≫
    GeneralLinearCentralizerProductSchemeR6.underlyingProductIso K I w

theorem integral [IsDomain K]
    (e : G ≅ GeneralLinearCentralizerSchemeR6.centralizerGroup K I w) :
    IsIntegral G.X.left := by
  letI := GeneralLinearCentralizerIntegralR6.centralizer_isIntegral K I w
  exact IsIntegral.of_isIso (schemeIso K e).inv

theorem irreducible [IsDomain K]
    (e : G ≅ GeneralLinearCentralizerSchemeR6.centralizerGroup K I w) :
    IrreducibleSpace G.X.left := by
  letI := integral K I w G e
  infer_instance

theorem connected [IsDomain K]
    (e : G ≅ GeneralLinearCentralizerSchemeR6.centralizerGroup K I w) :
    ConnectedSpace G.X.left := by
  letI := irreducible K I w G e
  infer_instance

theorem special_integral [IsDomain K] (i₀ : I)
    (e : G ≅ SpecialLinearCentralizerSchemeR6.specialGroup K I w) :
    IsIntegral G.X.left := by
  letI := SpecialLinearCentralizerIntegralR6.special_isIntegral K I w i₀
  exact IsIntegral.of_isIso (schemeIso K e).inv

theorem special_connected [IsDomain K] (i₀ : I)
    (e : G ≅ SpecialLinearCentralizerSchemeR6.specialGroup K I w) :
    ConnectedSpace G.X.left := by
  letI := special_integral K I w G i₀ e
  infer_instance

end Feit.CentralizerGroupIsoGeometryR7
