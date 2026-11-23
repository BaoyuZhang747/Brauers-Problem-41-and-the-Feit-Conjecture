import Feit.SpecialLinearCentralizerFunctorR6
import Feit.ScalarLabelAllGraphSpecialSchemeR6

/-! The original all-pair scalar-label cocharacter is an actual map of group
schemes into ambient SL. The same proper closed subgroup represents its full
centralizer functor, and the original projective centralizer's SL points commute
after every base change. A moved supported orbit makes the cocharacter nontrivial. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.ScalarLabelAllGraphSpecialCocharacterR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelAllGraphCocharacterR6
open FullProjectiveCentralizerR6 WeightedScalarStabilizerR6
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open IntegerWeightSchemeCocharacterR6

universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

def sourceCocharacter : multiplicativeGroup L ⟶
    specialGroup L (Index L phi d n lam) (fun _ => 0) :=
  SpecialLinearCocharacterSchemeR6.cocharacter L (Index L phi d n lam)
    (sourceWeights L phi d n lam z hgraph) (sourceWeights_sum L phi d n lam z hgraph)

theorem source_point :
    ambientPointEquiv L (Index L phi d n lam) (CommAlgCat.of L (LaurentPolynomial L))
      (sourceCocharacter L phi d n lam z hgraph).hom.hom=
      coordinates L phi d n lam z hgraph L :=
  SpecialLinearCocharacterSchemeR6.cocharacter_point L _ _ _

theorem source_factors_iff_all_points (A : CommAlgCat.{u} L)
    (f : (algSpec (CommRingCat.of L)).obj (op A) ⟶
      (specialGroup L (Index L phi d n lam) (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of L)).obj (op A) ⟶
        (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).X,
      g ≫ (ambientInclusion L (Index L phi d n lam)
        (sourceWeights L phi d n lam z hgraph)).hom.hom=f) ↔
    ∀ (B : CommAlgCat.{u} L) (e : A ⟶ B)
      (t : (algSpec (CommRingCat.of L)).obj (op B) ⟶ (multiplicativeGroup L).X),
      ((algSpec (CommRingCat.of L)).map e.op ≫ f) *
        (t ≫ (sourceCocharacter L phi d n lam z hgraph).hom.hom)=
      (t ≫ (sourceCocharacter L phi d n lam z hgraph).hom.hom) *
        ((algSpec (CommRingCat.of L)).map e.op ≫ f) :=
  SpecialLinearCentralizerFunctorR6.factors_iff_all_points L _ _ _ A f

theorem fullCentralizer_all_base_changes
    (s : Matrix.SpecialLinearGroup (Index L phi d n lam) L)
    (hs : Matrix.SpecialLinearGroup.toGL s∈
      fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam))
    (B : CommAlgCat.{u} L) (e : CommAlgCat.of L L ⟶ B)
    (t : (algSpec (CommRingCat.of L)).obj (op B) ⟶ (multiplicativeGroup L).X) :
    ((algSpec (CommRingCat.of L)).map e.op ≫
      (ambientPointEquiv L (Index L phi d n lam) (CommAlgCat.of L L)).symm s) *
      (t ≫ (sourceCocharacter L phi d n lam z hgraph).hom.hom)=
    (t ≫ (sourceCocharacter L phi d n lam z hgraph).hom.hom) *
      ((algSpec (CommRingCat.of L)).map e.op ≫
        (ambientPointEquiv L (Index L phi d n lam) (CommAlgCat.of L L)).symm s) :=
  (source_factors_iff_all_points L phi d n lam z hgraph (CommAlgCat.of L L) _).mp
    (ScalarLabelAllGraphSpecialSchemeR6.fullCentralizer_factors L phi d n lam z hgraph s hs) B e t

theorem source_ne_zero_cocharacter (a : Lˣ) (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    sourceCocharacter L phi d n lam z hgraph≠
      SpecialLinearCocharacterSchemeR6.cocharacter L (Index L phi d n lam)
        (fun _ => 0) (by simp) := by
  intro h
  have hm := congrArg (fun f : multiplicativeGroup L ⟶
      specialGroup L (Index L phi d n lam) (fun _ => 0) =>
    ambientPointEquiv L (Index L phi d n lam) (CommAlgCat.of L (LaurentPolynomial L)) f.hom.hom) h
  rw [source_point,SpecialLinearCocharacterSchemeR6.cocharacter_point] at hm
  apply coordinates_not_scalar L phi d n lam z hgraph a ha hne (1:LaurentPolynomial L)
  calc
    (coordinates L phi d n lam z hgraph L).val=
      (SpecialLinearLaurentCentralizerR6.coordinates (Index L phi d n lam)
        (fun _ => 0) L (by simp)).val := congrArg Subtype.val hm
    _=Matrix.scalar (Index L phi d n lam) (1:LaurentPolynomial L) := by
      change Matrix.diagonal (fun _ => (LaurentPolynomial.T 0:LaurentPolynomial L))=_
      simp only [LaurentPolynomial.T_zero]
      rfl

end Feit.ScalarLabelAllGraphSpecialCocharacterR6
