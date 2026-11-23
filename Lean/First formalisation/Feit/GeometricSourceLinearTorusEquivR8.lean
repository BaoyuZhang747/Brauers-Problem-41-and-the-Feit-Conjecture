import Feit.GeometricSourceLinearToralCharacterR8
import Feit.GeometricSourceProfileTupleInverseR8

/-! The determinant-one part of the original finite GL profile torus is
exactly the rational torus of its constructed intrinsic TorusPair.
Surjectivity is proved by recovering each literal cycle coordinate. -/

noncomputable section
open scoped Classical
namespace Feit.GeometricSourceLinearTorusEquivR8
open Matrix ClassicalBlockRationalDLInterfaceR7
open GeometricSourceLinearTorusPairR7 GeometricSourceLinearTorusPointsR8
open GeometricSourceTorusTermsR6 GeometricSourceProfileCycleCoordinatesR7
open FiniteMatrixPrimaryOrbitsR3 FiniteTorusDualLabelsR3 FiniteFieldFixedMatricesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0<n) (mu : LinearLabels F L n)

def originalTorus : Subgroup (Torus (scalarFrobenius F L) (commonLevel n) n mu) :=
  (GeneralLinearGroup.det.comp (GeometricSourceLinearTorusR6.embedding F L n mu)).ker

def toIntrinsic : originalTorus F L n mu →*
    torusPoints F L (datum F L n hn) false (torusPair F L n hn mu) where
  toFun x := primalPoint F L n hn mu x.val x.property
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one ((unitEmbedding (algebraMap F L)).comp (GeometricSourceLinearTorusR6.embedding F L n mu))
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul ((unitEmbedding (algebraMap F L)).comp (GeometricSourceLinearTorusR6.embedding F L n mu)) x.val y.val

theorem toIntrinsic_injective : Function.Injective (toIntrinsic F L n hn mu) := by
  intro x y he
  apply Subtype.ext
  apply GeometricSourceLinearTorusR6.embedding_injective F L n mu
  apply unitEmbedding_injective (algebraMap F L)
  exact congrArg (fun t => t.val.val) he

theorem toIntrinsic_surjective : Function.Surjective (toIntrinsic F L n hn mu) := by
  intro t
  obtain ⟨u, htu, _, hu⟩ := ClassicalTorusCoordinatesR8.exists_primal_coordinates F L
    (datum F L n hn) false (torusPair F L n hn mu) t
  have huf : ∀ i, u (permutation (scalarFrobenius F L) (commonLevel n) n mu i) = scalarFrobenius F L (u i) := by
    intro i
    have hh := hu i
    change u (permutation (scalarFrobenius F L) (commonLevel n) n mu i) = u i ^ (Nat.card F : ℤ) at hh
    exact hh.trans (ActualSourceScalarLabelsR5.linear_power F L (u i)).symm
  obtain ⟨x, hx⟩ := GeometricSourceProfileTupleInverseR8.exists_primalTuple
    (scalarFrobenius F L) (commonLevel n) n mu u huf
  have he : unitEmbedding (algebraMap F L) (GeometricSourceLinearTorusR6.embedding F L n mu x) = t.val.val :=
    (GeometricSourceLinearDiagonalizationR7.embedding_diagonal F L n mu x).trans
      ((congrArg (fun z : Fin n → Lˣ => GeometricSourceLinearDiagonalizationR7.primalConjugator F L n mu *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) z *
          (GeometricSourceLinearDiagonalizationR7.primalConjugator F L n mu)⁻¹) hx).trans htu.symm)
  have hd : GeneralLinearGroup.det (GeometricSourceLinearTorusR6.embedding F L n mu x) = 1 := by
    apply Units.ext
    apply (algebraMap F L).injective
    change algebraMap F L (GeometricSourceLinearTorusR6.embedding F L n mu x).val.det = algebraMap F L (1 : F)
    rw [map_one]
    exact ((algebraMap F L).map_det _).trans
      ((congrArg (fun A : GeneralLinearGroup (Fin n) L => A.val.det) he).trans
        (congrArg Units.val t.val.property.1))
  exact ⟨⟨x, hd⟩, Subtype.ext (Subtype.ext he)⟩

def originalEquiv : originalTorus F L n mu ≃*
    torusPoints F L (datum F L n hn) false (torusPair F L n hn mu) :=
  MulEquiv.ofBijective (toIntrinsic F L n hn mu)
    ⟨toIntrinsic_injective F L n hn mu, toIntrinsic_surjective F L n hn mu⟩

theorem originalEquiv_value (x : originalTorus F L n mu) :
    (originalEquiv F L n hn mu x).val.val =
      unitEmbedding (algebraMap F L) (GeometricSourceLinearTorusR6.embedding F L n mu x.val) := rfl

end Feit.GeometricSourceLinearTorusEquivR8
