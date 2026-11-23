import Feit.GeometricSourceUnitaryToralCharacterR8
import Feit.GeometricSourceProfileTupleInverseR8

/-! Exact rational torus identification for the original GU profile.
Every intrinsic point is recovered in the original product of finite
cycle tori, with the SAME quadratic embedding and Grove matrices. -/

noncomputable section
open scoped Classical
namespace Feit.GeometricSourceUnitaryTorusEquivR8
open Matrix ClassicalBlockRationalDLInterfaceR7
open GeometricSourceUnitaryTorusPairR8 GeometricSourceUnitaryTorusPointsR8
open GeometricSourceTorusTermsR6 GeometricSourceProfileCycleCoordinatesR7
open FiniteUnitaryEigenKernelProfilesR3 FiniteTorusDualLabelsR3 FiniteFieldFixedMatricesR3

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (n : ℕ) (hn : 0<n) (mu : UnitaryLabels F L n)

def originalTorus : Subgroup (Torus (inverseFrobenius F L) (commonLevel n) n mu) :=
  (GeneralLinearGroup.det.comp
    ((CenteredStandardUnitaryGroupR3.standardGU F K hquad n).subtype.comp
      (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu))).ker

def toIntrinsic : originalTorus F K L hquad e hGrove n mu →*
    torusPoints F L (datum F L n hn) false (torusPair F L K hquad e hGrove n hn mu) where
  toFun x := primalPoint F K L hquad e hGrove n hn mu x.val x.property
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one ((unitEmbedding e.toRingHom).comp ((CenteredStandardUnitaryGroupR3.standardGU F K hquad n).subtype.comp (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu)))
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul ((unitEmbedding e.toRingHom).comp ((CenteredStandardUnitaryGroupR3.standardGU F K hquad n).subtype.comp (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu))) x.val y.val

theorem toIntrinsic_injective : Function.Injective (toIntrinsic F K L hquad e hGrove n hn mu) := by
  intro x y he
  apply Subtype.ext
  apply GeometricSourceUnitaryTorusR6.embedding_injective F K L hquad e hGrove n mu
  apply Subtype.ext
  apply unitEmbedding_injective e.toRingHom
  exact congrArg (fun t => t.val.val) he

theorem toIntrinsic_surjective : Function.Surjective (toIntrinsic F K L hquad e hGrove n hn mu) := by
  intro t
  obtain ⟨u, htu, _, hu⟩ := ClassicalTorusCoordinatesR8.exists_primal_coordinates F L
    (datum F L n hn) false (torusPair F L K hquad e hGrove n hn mu) t
  have huf : ∀ i, u (permutation (inverseFrobenius F L) (commonLevel n) n mu i) = inverseFrobenius F L (u i) := by
    intro i
    have hh := hu i
    change u (permutation (inverseFrobenius F L) (commonLevel n) n mu i) = u i ^ (-(Nat.card F : ℤ)) at hh
    exact hh.trans (ActualSourceScalarLabelsR5.unitary_power F L (u i)).symm
  obtain ⟨x, hx⟩ := GeometricSourceProfileTupleInverseR8.exists_primalTuple
    (inverseFrobenius F L) (commonLevel n) n mu u huf
  have he : unitEmbedding e.toRingHom (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val = t.val.val :=
    (GeometricSourceUnitaryDiagonalizationR8.embedding_diagonal F K L hquad e hGrove n mu x).trans
      ((congrArg (fun z : Fin n → Lˣ => GeometricSourceUnitaryDiagonalizationR8.primalConjugator F K L hquad e hGrove n mu *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) z *
          (GeometricSourceUnitaryDiagonalizationR8.primalConjugator F K L hquad e hGrove n mu)⁻¹) hx).trans htu.symm)
  have hd : GeneralLinearGroup.det (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val = 1 := by
    apply Units.ext
    apply e.injective
    change e (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val.val.det = e (1 : K)
    rw [map_one]
    exact (e.toRingHom.map_det _).trans
      ((congrArg (fun A : GeneralLinearGroup (Fin n) L => A.val.det) he).trans
        (congrArg Units.val t.val.property.1))
  exact ⟨⟨x, hd⟩, Subtype.ext (Subtype.ext he)⟩

def originalEquiv : originalTorus F K L hquad e hGrove n mu ≃*
    torusPoints F L (datum F L n hn) false (torusPair F L K hquad e hGrove n hn mu) :=
  MulEquiv.ofBijective (toIntrinsic F K L hquad e hGrove n hn mu)
    ⟨toIntrinsic_injective F K L hquad e hGrove n hn mu,
      toIntrinsic_surjective F K L hquad e hGrove n hn mu⟩

theorem originalEquiv_value (x : originalTorus F K L hquad e hGrove n mu) :
    (originalEquiv F K L hquad e hGrove n hn mu x).val.val =
      unitEmbedding e.toRingHom (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x.val).val := rfl

end Feit.GeometricSourceUnitaryTorusEquivR8
