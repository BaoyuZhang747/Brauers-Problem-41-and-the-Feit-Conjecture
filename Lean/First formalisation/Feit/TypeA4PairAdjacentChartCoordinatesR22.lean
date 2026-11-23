import Feit.TypeA4PairAdjacentChevalleyProductR22

/-! Concrete coordinates in the adjacent positive rank-two product.
One original negative-root column recovers the middle and last parameters;
unit cancellation and the original rootHom injection recover the first. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentChartCoordinatesR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairMixedRootColumnsR22 TypeA4PairSignedWeylActionR21
open TypeA4PairAdjacentRootColumnsR22 TypeA4PairAdjacentWeylParametersR22
open TypeA4PairAdjacentRootUnitsR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def chart (i j : Fin 8) (s u t : k) : (Matrix Index Index k)ˣ :=
  rootHom k j (Multiplicative.ofAdd t) * adjacentRootHom k i j (Multiplicative.ofAdd u) *
    rootHom k i (Multiplicative.ofAdd s)

theorem rootHom_apply (i : Fin 8) (t : k) (v : Index → k) :
    (rootHom k i (Multiplicative.ofAdd t)).val.mulVecLin v =
      v + t • (raisingK k i).mulVecLin v + t ^ 2 • (dividedSquareK k i).mulVecLin v := by
  rw [rootHom_val]
  simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem rootHom_negative (i : Fin 8) (t : k) :
    (rootHom k i (Multiplicative.ofAdd t)).val.mulVecLin
        (rootVector k (negative (basisRoot i))) =
      rootVector k (negative (basisRoot i)) + t • cartanVector k i +
        t ^ 2 • rootVector k (basisRoot i) := by
  rw [rootHom_apply, raising_negative, dividedSquare_negative]

theorem rootHom_negative_other (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : k) :
    (rootHom k i (Multiplicative.ofAdd s)).val.mulVecLin
        (rootVector k (negative (basisRoot j))) = rootVector k (negative (basisRoot j)) := by
  have hp : pairingHom (basisRoot i).val (negative (basisRoot j)).val = 1 := by
    rw [negative_val, map_neg, hc]
    norm_num
  have hn : negative (basisRoot j) ≠ negative (basisRoot i) := by
    intro he
    have h := congrArg (fun r : Root => pairingHom (basisRoot i).val r.val) he
    rw [hp, negative_val, map_neg, TypeA4PairRootStringsR21.root_pairing_self] at h
    omega
  rw [rootHom_apply, raising_zero_of_pairings k i _ (by omega) (by omega),
    dividedSquare_root_zero k i _ hn, smul_zero, smul_zero, add_zero, add_zero]

theorem rootHom_positive_other (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    (rootHom k j (Multiplicative.ofAdd t)).val.mulVecLin (rootVector k (basisRoot i)) =
      rootVector k (basisRoot i) + t • rootVector k (reflectionPerm (basisRoot j) (basisRoot i)) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  rw [rootHom_apply, raising_root_reflection k j _ hji,
    dividedSquare_root_zero k j _ (simple_ne_negative i j hij), smul_zero, add_zero]

theorem adjacentRootHom_apply (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (u : k) (v : Index → k) :
    (adjacentRootHom k i j (Multiplicative.ofAdd u)).val.mulVecLin v =
      v + u • (adjacentRaising k i j).mulVecLin v +
        u ^ 2 • (adjacentDividedSquare k i j).mulVecLin v := by
  rw [adjacentRootHom_value k i j hij hc]
  change (DividedQuadraticRootUnitsR21.value
    (adjacentRaising k i j) (adjacentDividedSquare k i j) u).mulVecLin v = _
  simp only [DividedQuadraticRootUnitsR21.value, Matrix.mulVecLin_apply,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem adjacentRootHom_negative_right (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (u : k) :
    (adjacentRootHom k i j (Multiplicative.ofAdd u)).val.mulVecLin
        (rootVector k (negative (basisRoot j))) =
      rootVector k (negative (basisRoot j)) + u • rootVector k (basisRoot i) := by
  have hp : pairingHom (basisRoot i).val (negative (basisRoot j)).val = 1 := by
    rw [negative_val, map_neg, hc]
    norm_num
  have hD : (adjacentDividedSquare k i j).mulVecLin
      (rootVector k (negative (basisRoot j))) = 0 := by
    rw [adjacentDividedSquare_apply,
      raising_zero_of_pairings k i _ (by omega) (by omega), map_zero, map_zero, neg_zero]
  rw [adjacentRootHom_apply k i j hij hc, adjacentRaising_negative_right k i j hij hc,
    hD, smul_zero, add_zero]

theorem chart_negative_right (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s u t : k) :
    (chart k i j s u t).val.mulVecLin (rootVector k (negative (basisRoot j))) =
      rootVector k (negative (basisRoot j)) + t • cartanVector k j +
        t ^ 2 • rootVector k (basisRoot j) + u • rootVector k (basisRoot i) +
        (u * t) • rootVector k (reflectionPerm (basisRoot j) (basisRoot i)) := by
  change ((rootHom k j (Multiplicative.ofAdd t)).val *
    (adjacentRootHom k i j (Multiplicative.ofAdd u)).val *
    (rootHom k i (Multiplicative.ofAdd s)).val).mulVecLin _ = _
  simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  change (rootHom k j (Multiplicative.ofAdd t)).val.mulVecLin
    ((adjacentRootHom k i j (Multiplicative.ofAdd u)).val.mulVecLin
      ((rootHom k i (Multiplicative.ofAdd s)).val.mulVecLin
        (rootVector k (negative (basisRoot j))))) = _
  rw [rootHom_negative_other k i j hc, adjacentRootHom_negative_right k i j hij hc,
    map_add, map_smul, rootHom_negative, rootHom_positive_other k i j hij hc]
  module

theorem chart_t_entry (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s u t : k) :
    (chart k i j s u t).val (.inl j) (.inr (negative (basisRoot j))) = t := by
  have h := congrArg (fun v : Index → k => v (.inl j))
    (chart_negative_right k i j hij hc s u t)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, cartanVector, Pi.single_apply] using h

theorem chart_u_entry (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s u t : k) :
    (chart k i j s u t).val (.inr (basisRoot i)) (.inr (negative (basisRoot j))) = u := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hr : reflectionPerm (basisRoot j) (basisRoot i) ≠ basisRoot i := by
    intro he
    have h := pairing_reflection (basisRoot j) (basisRoot i)
    rw [he, hji] at h
    omega
  have hn := simple_ne_negative i j hij
  have hs := simple_ne i j hij
  have h := congrArg (fun v : Index → k => v (.inr (basisRoot i)))
    (chart_negative_right k i j hij hc s u t)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, cartanVector, Pi.single_apply, hn, hn.symm, hs, hs.symm, hr, hr.symm] using h

theorem chart_eq_iff (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s u t s' u' t' : k) :
    chart k i j s u t = chart k i j s' u' t' ↔ s = s' ∧ u = u' ∧ t = t' := by
  constructor
  · intro he
    have ht := congrArg (fun a : (Matrix Index Index k)ˣ =>
      a.val (.inl j) (.inr (negative (basisRoot j)))) he
    rw [chart_t_entry k i j hij hc, chart_t_entry k i j hij hc] at ht
    have hu := congrArg (fun a : (Matrix Index Index k)ˣ =>
      a.val (.inr (basisRoot i)) (.inr (negative (basisRoot j)))) he
    rw [chart_u_entry k i j hij hc, chart_u_entry k i j hij hc] at hu
    subst t'
    subst u'
    have hx : rootHom k i (Multiplicative.ofAdd s) = rootHom k i (Multiplicative.ofAdd s') :=
      mul_left_cancel he
    have hs := congrArg Multiplicative.toAdd (rootHom_injective k i hx)
    exact ⟨hs, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end Feit.TypeA4PairAdjacentChartCoordinatesR22
