import Feit.CenteredUnitaryKawanakaPairingR3

/-! The same finite reference datum under an actual algebraic coefficient
embedding. The source map is the literal ambient Cayley formula; its positive
nilpotent and its constructed opposition are fixed/compatible with genuine
signed Frobenius. No global order-two hypothesis on that Frobenius is used. -/

noncomputable section
namespace Feit.CenteredUnitaryKawanakaEmbeddingR3
open QuadraticFiniteFieldTraceOneR2 CenteredUnitaryCayleyR2
open CenteredUnitaryCayleyJordanR3 UnitaryKawanakaFiniteCoordinatesR3
open CenteredUnitaryKawanakaPairingR3 CenteredUnitaryOppositionR3
open CenteredUnitaryKawanakaCoordinatesR3 CenteredUnitaryFixedPointsR3
open CenteredSignedDatumFrobeniusR3 CenteredUnitaryFiltrationR2
open CenteredUnitaryTraceHomR2 AllCharacteristicCayleyR2

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] (hquad : Module.finrank F K = 2)
    (e : K →ₐ[F] L) {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

omit [Finite F] in
private theorem map_smul (c : K) (X : SourceMatrix K lengths) :
    e.toRingHom.mapMatrix (c • X) = e c • e.toRingHom.mapMatrix X := by
  ext i j
  change e (c * X i j) = e c * e (X i j)
  exact map_mul e c (X i j)

theorem referenceMap_embedding (u : SourceMatrix K lengths) (hu : IsNilpotent (u - 1)) :
    FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e (u.map e) =
      (referenceMap F K hquad lengths u).map e := by
  rw [referenceMap_eq_sourceCayley]
  change cayley (e (delta F K hquad)) ((e (delta F K hquad)) ^ Nat.card F)
    (e.toRingHom.mapMatrix u) =
      e.toRingHom.mapMatrix (cayley (delta F K hquad) (sigma F K hquad (delta F K hquad)) u)
  simp only [cayley]
  rw [map_mul, map_sub, map_one,
    CayleyInverseTransportR2.map_inverse_of_isUnit e.toRingHom.mapMatrix _
      (cayley_denominator_isUnit _ _ (delta_add_sigma F K hquad) u hu)]
  simp only [map_add, map_smul, map_one, sigma_apply, map_pow, cayley]

omit [Finite F] in
theorem positiveElement_embedding :
    (positiveElement (K := K) lengths).map e = positiveElement (K := L) lengths := by
  unfold positiveElement
  rw [Matrix.map_neg _ (map_neg e), Matrix.transpose_map]
  exact congrArg (fun X => -X.transpose)
    (CenteredSignedDatumFrobeniusR3.map_shiftOperator (K := K) (lengths := lengths) e.toRingHom)

variable [Algebra.IsAlgebraic F L]

theorem ambient_positive_fixed :
    ambientLieFrobenius F K L hquad e lengths (positiveElement (K := L) lengths) =
      positiveElement (K := L) lengths := by
  have h := (sourceCayley_fixed_filtered F K L hquad e lengths 2 (by decide)
    (filteredFixedEquiv F K L hquad e lengths 2 (by decide)
      (unipotent lengths F K hquad))).2
  change ambientLieFrobenius F K L hquad e lengths
    (FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e
      ((unipotent lengths F K hquad).val.val.map e)) =
    FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e
      ((unipotent lengths F K hquad).val.val.map e) at h
  simp only [referenceMap_embedding F K L hquad e lengths _
    (unitaryFiltration_unipotent F K hquad lengths 2 (by decide) _),
    referenceMap_unipotent, positiveElement_embedding] at h
  exact h

/-- The same reference trace scalar under the actual ambient embedding. -/
theorem ambient_pairing_eq (u : second F K hquad lengths) :
    Matrix.trace (ambientOpposition F K hquad lengths L e (positiveElement (K := L) lengths) *
      FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e (u.val.val.map e)) =
        algebraMap F L (traceHom F K hquad lengths u).toAdd := by
  rw [← positiveElement_embedding F K L e lengths,
    ambientOpposition_embedding, referenceMap_embedding F K L hquad e lengths _
      (unitaryFiltration_unipotent F K hquad lengths 2 (by decide) u)]
  calc
    _ = e (pairing F K hquad lengths u) := by
      rw [← Matrix.map_mul]
      exact (AddMonoidHom.map_trace e.toAddMonoidHom _).symm
    _ = _ := by rw [pairing_eq_traceHom, e.commutes]

/-- The actual opposition fixes the same rational datum and commutes with
signed Frobenius everywhere, not merely at the chosen positive nilpotent. -/
theorem ambient_datum_compatible :
    ambientLieFrobenius F K L hquad e lengths (positiveElement (K := L) lengths) =
        positiveElement (K := L) lengths ∧
      ambientOpposition F K hquad lengths L e (positiveElement (K := L) lengths) =
        CenteredJordanSumR2.shiftOperator lengths L ∧
      (∀ X : SourceMatrix L lengths,
        ambientOpposition F K hquad lengths L e (ambientLieFrobenius F K L hquad e lengths X) =
          ambientLieFrobenius F K L hquad e lengths (ambientOpposition F K hquad lengths L e X)) :=
  ⟨ambient_positive_fixed F K L hquad e lengths,
    ambientOpposition_positive F K hquad lengths L e,
    ambientOpposition_commutes F K hquad lengths L e⟩

end Feit.CenteredUnitaryKawanakaEmbeddingR3
