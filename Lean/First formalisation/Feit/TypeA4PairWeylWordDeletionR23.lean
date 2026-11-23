import Feit.TypeA4PairWeylRootSignsR23

/-! A negative image of a positive original root deletes one letter from an
actual forward simple word. The shorter word is an ordered sublist, with its
exact product retained. No Coxeter presentation or reducedness is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylWordDeletionR23
open TypeA4PairRootDatumR21 TypeA4PairActualWeylR21 TypeA4PairWeylRootSignsR23

def rawWeyl (word : List (Fin 8)) : datum.weylGroup := (word.map simpleWeyl).prod

theorem rawWeyl_nil : rawWeyl [] = 1 := rfl

theorem rawWeyl_cons (i : Fin 8) (word : List (Fin 8)) :
    rawWeyl (i :: word) = simpleWeyl i * rawWeyl word := rfl

theorem rawWeyl_eq_wordWeyl_reverse (word : List (Fin 8)) :
    rawWeyl word = wordWeyl word.reverse := by
  simp only [rawWeyl, wordWeyl, List.reverse_reverse]

def rootReflection (r : Root) : datum.weylGroup := RootPairing.weylGroup.ofIdx datum r

theorem weight_rootReflection (r : Root) :
    weight (rootReflection r) = datum.reflection r := by
  change (RootPairing.Equiv.reflection datum r).weightEquiv = _
  exact RootPairing.Equiv.reflection_weightEquiv datum r

theorem rootReflection_simple (i : Fin 8) :
    rootReflection (basisRoot i) = simpleWeyl i := rfl

theorem rootReflection_inv (r : Root) : (rootReflection r)⁻¹ = rootReflection r := by
  apply Subtype.ext
  exact RootPairing.Equiv.reflection_inv datum r

theorem rootReflection_mul_self (r : Root) : rootReflection r * rootReflection r = 1 :=
  mul_eq_one_iff_eq_inv.mpr (rootReflection_inv r).symm

theorem rootReflection_simple_conjugate (i : Fin 8) (r : Root) :
    simpleWeyl i * rootReflection r * (simpleWeyl i)⁻¹ =
      rootReflection (reflectionPerm (basisRoot i) r) := by
  change rootReflection (basisRoot i) * rootReflection r *
    (rootReflection (basisRoot i))⁻¹ = _
  rw [rootReflection_inv]
  apply weight_injective
  simp only [map_mul, weight_rootReflection]
  change datum.reflection (basisRoot i) * datum.reflection r *
    datum.reflection (basisRoot i) =
      datum.reflection (datum.reflectionPerm (basisRoot i) r)
  exact (datum.reflection_reflectionPerm (i := r) (j := basisRoot i)).symm

theorem rawWeyl_reflection_conjugate (word : List (Fin 8)) (r : Root) :
    rawWeyl word * rootReflection r * (rawWeyl word)⁻¹ =
      rootReflection (datum.weylGroupToPerm (rawWeyl word) r) := by
  induction word with
  | nil => simp only [rawWeyl_nil, one_mul, inv_one, mul_one, map_one, Equiv.Perm.one_apply]
  | cons i word ih =>
    calc
      rawWeyl (i :: word) * rootReflection r * (rawWeyl (i :: word))⁻¹ =
          simpleWeyl i * (rawWeyl word * rootReflection r * (rawWeyl word)⁻¹) *
            (simpleWeyl i)⁻¹ := by
              rw [rawWeyl_cons]
              simp only [mul_inv_rev, mul_assoc]
      _ = simpleWeyl i * rootReflection (datum.weylGroupToPerm (rawWeyl word) r) *
          (simpleWeyl i)⁻¹ := by rw [ih]
      _ = rootReflection (reflectionPerm (basisRoot i)
          (datum.weylGroupToPerm (rawWeyl word) r)) := rootReflection_simple_conjugate i _
      _ = rootReflection (datum.weylGroupToPerm (rawWeyl (i :: word)) r) := by
        rw [rawWeyl_cons, map_mul, Equiv.Perm.mul_apply]
        rfl

theorem negative_word_delete (word : List (Fin 8)) (r : Root) (hr : Positive r)
    (hneg : ¬ Positive (datum.weylGroupToPerm (rawWeyl word) r)) :
    ∃ shorter : List (Fin 8), shorter.Sublist word ∧ shorter.length + 1 = word.length ∧
      rawWeyl shorter = rawWeyl word * rootReflection r := by
  revert hneg
  induction word with
  | nil =>
    intro hneg
    simp only [rawWeyl_nil, map_one, Equiv.Perm.one_apply] at hneg
    exact (hneg hr).elim
  | cons i word ih =>
    intro hneg
    by_cases hp : Positive (datum.weylGroupToPerm (rawWeyl word) r)
    · have he : datum.weylGroupToPerm (rawWeyl word) r = basisRoot i := by
        by_contra hne
        apply hneg
        have h := simple_reflection_positive i _ hp hne
        change Positive (datum.weylGroupToPerm (simpleWeyl i)
          (datum.weylGroupToPerm (rawWeyl word) r)) at h
        simpa only [rawWeyl_cons, map_mul, Equiv.Perm.mul_apply] using h
      have hc : rawWeyl word * rootReflection r = simpleWeyl i * rawWeyl word := by
        have h := rawWeyl_reflection_conjugate word r
        rw [he, rootReflection_simple] at h
        exact mul_inv_eq_iff_eq_mul.mp h
      refine ⟨word, (List.Sublist.refl word).cons i, by simp only [List.length_cons], ?_⟩
      have hs : simpleWeyl i * simpleWeyl i = 1 := rootReflection_mul_self (basisRoot i)
      rw [rawWeyl_cons, mul_assoc, hc, ← mul_assoc, hs, one_mul]
    · obtain ⟨shorter, hsub, hlen, hprod⟩ := ih hp
      refine ⟨i :: shorter, hsub.cons_cons i, ?_, ?_⟩
      · simpa only [List.length_cons] using congrArg (fun n : ℕ => n + 1) hlen
      · simp only [rawWeyl_cons, hprod, mul_assoc]

end Feit.TypeA4PairWeylWordDeletionR23
