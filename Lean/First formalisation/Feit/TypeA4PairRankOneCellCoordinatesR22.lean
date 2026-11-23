import Feit.TypeA4PairRankOneGaussR22
import Feit.TypeA4PairAdjacentChartCoordinatesR22
import Feit.TypeA4PairWeylTorusConjugationR21

/-! Coordinates of the literal rank-one Gauss cell on an original ordinary
two-string. The adjacent root label is explicit; no SL2 identification,
linear independence or global normal form is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneCellCoordinatesR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneStringsR21
open TypeA4PairRootColumnsR21 TypeA4PairLoweringColumnsR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairMixedRootColumnsR22 TypeA4PairAdjacentChartCoordinatesR22
open TypeA4PairCorootTorusR21 TypeA4PairWeylTorusConjugationR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def cell (i : Fin 8) (s : k) (a : kˣ) (t : k) : (Matrix Index Index k)ˣ :=
  oppositeRootHom k i (Multiplicative.ofAdd t) * corootUnit k (basisRoot i) a *
    rootHom k i (Multiplicative.ofAdd s)

theorem oppositeRootHom_apply (i : Fin 8) (t : k) (v : Index → k) :
    (oppositeRootHom k i (Multiplicative.ofAdd t)).val.mulVecLin v =
      v + t • (loweringK k i).mulVecLin v +
        t ^ 2 • (dividedLoweringK k i).mulVecLin v := by
  rw [oppositeRootHom_val]
  simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

theorem ordinary_actions (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s t : k) :
    (rootHom k i (Multiplicative.ofAdd s)).val.mulVecLin (rootVector k (basisRoot j)) =
        rootVector k (basisRoot j) + s • rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) ∧
      (rootHom k i (Multiplicative.ofAdd s)).val.mulVecLin
        (rootVector k (reflectionPerm (basisRoot i) (basisRoot j))) =
        rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) ∧
      (oppositeRootHom k i (Multiplicative.ofAdd t)).val.mulVecLin
        (rootVector k (basisRoot j)) = rootVector k (basisRoot j) ∧
      (oppositeRootHom k i (Multiplicative.ofAdd t)).val.mulVecLin
        (rootVector k (reflectionPerm (basisRoot i) (basisRoot j))) =
        rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) +
          t • rootVector k (basisRoot j) := by
  have hp : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot i) (basisRoot j)).val = 1 := by
    rw [pairing_reflection, hc]
    norm_num
  have hn : basisRoot j ≠ negative (basisRoot i) := by
    intro h
    have := (pairing_neg_two_iff (basisRoot i) (basisRoot j)).mpr h
    omega
  have hpos : basisRoot j ≠ basisRoot i := by
    intro h
    have := (pairing_two_iff (basisRoot i) (basisRoot j)).mpr h
    omega
  have hpn : reflectionPerm (basisRoot i) (basisRoot j) ≠ negative (basisRoot i) := by
    intro h
    have := (pairing_neg_two_iff (basisRoot i) _).mpr h
    omega
  have hpp : reflectionPerm (basisRoot i) (basisRoot j) ≠ basisRoot i := by
    intro h
    have := (pairing_two_iff (basisRoot i) _).mpr h
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rootHom_apply, raising_root_reflection k i _ hc,
      dividedSquare_root_zero k i _ hn, smul_zero, add_zero]
  · rw [rootHom_apply, raising_root_zero k i _ hpn (by omega),
      dividedSquare_root_zero k i _ hpn, smul_zero, smul_zero, add_zero, add_zero]
  · rw [oppositeRootHom_apply, lowering_root_zero k i _ hpos (by omega),
      dividedLowering_root_zero k i _ hpos, smul_zero, smul_zero, add_zero, add_zero]
  · rw [oppositeRootHom_apply, lowering_root_reflection k i _ hp, reflection_twice,
      dividedLowering_root_zero k i _ hpp, smul_zero, add_zero]

theorem corootUnit_rootVector (r v : Root) (a : kˣ) :
    (corootUnit k r a).val.mulVecLin (rootVector k v) =
      (a ^ pairingHom r.val v.val).val • rootVector k v := by
  rw [corootUnit, torus_rootVector]
  rfl

theorem cell_upper_column (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (s : k) (a : kˣ) (t : k) :
    (cell k i s a t).val.mulVecLin
        (rootVector k (reflectionPerm (basisRoot i) (basisRoot j))) =
      a.val • rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) +
        (a.val * t) • rootVector k (basisRoot j) := by
  have h := ordinary_actions k i j hc s t
  have hp : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot i) (basisRoot j)).val = 1 := by
    rw [pairing_reflection, hc]
    norm_num
  simp only [cell, Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rw [h.2.1, corootUnit_rootVector, hp]
  simp only [zpow_one, map_smul]
  rw [h.2.2.2, smul_add, smul_smul]

theorem cell_lower_column (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (s : k) (a : kˣ) (t : k) :
    (cell k i s a t).val.mulVecLin (rootVector k (basisRoot j)) =
      ((a⁻¹).val + s * a.val * t) • rootVector k (basisRoot j) +
        (s * a.val) • rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) := by
  have h := ordinary_actions k i j hc s t
  have hp : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot i) (basisRoot j)).val = 1 := by
    rw [pairing_reflection, hc]
    norm_num
  simp only [cell, Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rw [h.1, map_add, map_smul, corootUnit_rootVector, corootUnit_rootVector, hc, hp]
  simp only [zpow_neg_one, zpow_one, map_add, map_smul]
  rw [h.2.2.1, h.2.2.2]
  module

theorem reflected_ne (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    reflectionPerm (basisRoot i) (basisRoot j) ≠ basisRoot j := by
  intro he
  have h := pairing_reflection (basisRoot i) (basisRoot j)
  rw [he, hc] at h
  omega

theorem cell_a_entry (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (s : k) (a : kˣ) (t : k) :
    (cell k i s a t).val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
      (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = a.val := by
  have hn := reflected_ne i j hc
  have h := congrArg (fun v : Index → k => v (.inr (reflectionPerm (basisRoot i) (basisRoot j))))
    (cell_upper_column k i j hc s a t)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.single_apply, hn, hn.symm] using h

theorem cell_at_entry (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (s : k) (a : kˣ) (t : k) :
    (cell k i s a t).val (.inr (basisRoot j))
      (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = a.val * t := by
  have hn := reflected_ne i j hc
  have h := congrArg (fun v : Index → k => v (.inr (basisRoot j)))
    (cell_upper_column k i j hc s a t)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.single_apply, hn, hn.symm] using h

theorem cell_sa_entry (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (s : k) (a : kˣ) (t : k) :
    (cell k i s a t).val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
      (.inr (basisRoot j)) = s * a.val := by
  have hn := reflected_ne i j hc
  have h := congrArg (fun v : Index → k => v (.inr (reflectionPerm (basisRoot i) (basisRoot j))))
    (cell_lower_column k i j hc s a t)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.single_apply, hn, hn.symm] using h

theorem cell_eq_iff (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (s s' : k) (a a' : kˣ) (t t' : k) :
    cell k i s a t = cell k i s' a' t' ↔ s = s' ∧ a = a' ∧ t = t' := by
  constructor
  · intro he
    have ha := congrArg (fun u : (Matrix Index Index k)ˣ =>
      u.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
        (.inr (reflectionPerm (basisRoot i) (basisRoot j)))) he
    rw [cell_a_entry k i j hc, cell_a_entry k i j hc] at ha
    have haa : a = a' := Units.ext ha
    subst a'
    have hs := congrArg (fun u : (Matrix Index Index k)ˣ =>
      u.val (.inr (reflectionPerm (basisRoot i) (basisRoot j))) (.inr (basisRoot j))) he
    rw [cell_sa_entry k i j hc, cell_sa_entry k i j hc] at hs
    have hss : s = s' := by
      have h := congrArg (fun x : k => x * a.inv) hs
      simpa only [mul_assoc, Units.val_inv, mul_one] using h
    have ht := congrArg (fun u : (Matrix Index Index k)ˣ =>
      u.val (.inr (basisRoot j)) (.inr (reflectionPerm (basisRoot i) (basisRoot j)))) he
    rw [cell_at_entry k i j hc, cell_at_entry k i j hc] at ht
    have htt : t = t' := by
      have h := congrArg (fun x : k => a.inv * x) ht
      simpa only [← mul_assoc, Units.inv_val, one_mul] using h
    exact ⟨hss, rfl, htt⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem rootHom_mul_oppositeRootHom (K : Type*) [Field K]
    (i : Fin 8) (s t : K) (hu : 1 + s * t ≠ 0) :
    rootHom K i (Multiplicative.ofAdd s) * oppositeRootHom K i (Multiplicative.ofAdd t) =
      cell K i (s / (1 + s * t)) (Units.mk0 (1 + s * t) hu) (t / (1 + s * t)) :=
  TypeA4PairRankOneGaussR22.gauss K i s t hu

end Feit.TypeA4PairRankOneCellCoordinatesR22
