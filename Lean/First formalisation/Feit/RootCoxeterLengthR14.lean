import Feit.ImportedLinearAlgebraRootSystemBaseR14
import Feit.ImportedLinearAlgebraRootSystemWeylGroupR14
import Feit.CoxeterGalleryCertificatesR14

/-! Actual root signs and Coxeter length in the same Weyl realization.
The sign/length dictionary is proved by deleting a simple-word letter when a
positive root first becomes negative. No descent/sign or gallery law is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.RootCoxeterLengthR14

variable {I X Y W : Type*} [Finite I] [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Group W]
  (P : RootPairing I ℚ X Y) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) {M : CoxeterMatrix b.support} (cs : CoxeterSystem M W)
  (e : W ≃* P.weylGroup)

def rootAction : W →* Equiv.Perm I := P.weylGroupToPerm.comp e.toMonoidHom

def rootReflection (a : I) : W := e.symm (RootPairing.weylGroup.ofIdx P a)

theorem weyl_reflection_inv (a : I) :
    (RootPairing.weylGroup.ofIdx P a)⁻¹ = RootPairing.weylGroup.ofIdx P a := by
  apply Subtype.ext
  exact RootPairing.Equiv.reflection_inv P a

theorem weyl_reflection_reflection (a j : I) :
    RootPairing.weylGroup.ofIdx P (P.reflectionPerm j a) =
      RootPairing.weylGroup.ofIdx P j * RootPairing.weylGroup.ofIdx P a *
        RootPairing.weylGroup.ofIdx P j := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  change RootPairing.Equiv.weightHom P (RootPairing.Equiv.reflection P (P.reflectionPerm j a)) =
    RootPairing.Equiv.weightHom P
      (RootPairing.Equiv.reflection P j * RootPairing.Equiv.reflection P a *
        RootPairing.Equiv.reflection P j)
  rw [map_mul, map_mul]
  change RootPairing.Equiv.weightEquiv P P
      (RootPairing.Equiv.reflection P (P.reflectionPerm j a)) =
    RootPairing.Equiv.weightEquiv P P (RootPairing.Equiv.reflection P j) *
      RootPairing.Equiv.weightEquiv P P (RootPairing.Equiv.reflection P a) *
      RootPairing.Equiv.weightEquiv P P (RootPairing.Equiv.reflection P j)
  simpa only [RootPairing.Equiv.reflection_weightEquiv]
    using (P.reflection_reflectionPerm (i := a) (j := j))

theorem rootReflection_mul_self (a : I) :
    rootReflection P e a * rootReflection P e a = 1 := by
  apply e.injective
  simp only [map_mul, map_one, rootReflection, MulEquiv.apply_symm_apply]
  exact mul_eq_one_iff_eq_inv.mpr (weyl_reflection_inv P a).symm

theorem rootAction_reflection (a : I) :
    rootAction P e (rootReflection P e a) = P.reflectionPerm a := by
  change P.weylGroupToPerm (e (e.symm (RootPairing.weylGroup.ofIdx P a))) = _
  rw [e.apply_symm_apply]
  rfl

variable (hsimple : ∀ i : b.support,
  e (cs.simple i) = RootPairing.weylGroup.ofIdx P i)

include hsimple in
theorem rootAction_simple (i : b.support) :
    rootAction P e (cs.simple i) = P.reflectionPerm i := by
  change P.weylGroupToPerm (e (cs.simple i)) = _
  rw [hsimple]
  rfl

include hsimple in
theorem rootReflection_simple (i : b.support) :
    rootReflection P e i = cs.simple i := by
  apply e.injective
  simpa only [rootReflection, MulEquiv.apply_symm_apply] using (hsimple i).symm

include hsimple in
theorem rootReflection_conjugate (w : W) (a : I) :
    w * rootReflection P e a * w⁻¹ = rootReflection P e (rootAction P e w a) := by
  refine cs.simple_induction (p := fun w => ∀ a : I,
    w * rootReflection P e a * w⁻¹ = rootReflection P e (rootAction P e w a))
    w ?_ ?_ ?_ a
  · intro i a
    rw [rootAction_simple P b cs e hsimple]
    apply e.injective
    simp only [map_mul, map_inv, hsimple, rootReflection, MulEquiv.apply_symm_apply]
    rw [weyl_reflection_inv]
    exact (weyl_reflection_reflection P a i).symm
  · intro a
    simp only [one_mul, inv_one, mul_one, map_one, Equiv.Perm.one_apply]
  · intro u v hu hv a
    calc
      (u * v) * rootReflection P e a * (u * v)⁻¹ =
          u * (v * rootReflection P e a * v⁻¹) * u⁻¹ := by
            simp only [mul_inv_rev, mul_assoc]
      _ = u * rootReflection P e (rootAction P e v a) * u⁻¹ := by rw [hv]
      _ = rootReflection P e (rootAction P e u (rootAction P e v a)) := hu _
      _ = rootReflection P e (rootAction P e (u * v) a) := by
        rw [map_mul]
        rfl

theorem rootAction_reflection_self (w : W) (a : I) :
    rootAction P e (w * rootReflection P e a) a =
      P.reflectionPerm (rootAction P e w a) (rootAction P e w a) := by
  rw [map_mul, Equiv.Perm.mul_apply, rootAction_reflection]
  apply P.root.injective
  change P.root (P.weylGroupToPerm (e w) (P.reflectionPerm a a)) =
    P.root (P.reflectionPerm (P.weylGroupToPerm (e w) a) (P.weylGroupToPerm (e w) a))
  rw [← P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self,
    smul_neg, P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self]

include hsimple in
/-- A negative image forces a deletion in any actual simple word, before choosing
a reduced expression. This uses positivity preservation away from the simple root. -/
theorem negative_word_length_lt (word : List b.support) (a : I) (ha : b.IsPos a)
    (hneg : ¬ b.IsPos (rootAction P e (cs.wordProd word) a)) :
    cs.length (cs.wordProd word * rootReflection P e a) < word.length := by
  revert hneg
  induction word with
  | nil =>
    intro hneg
    simp only [cs.wordProd_nil, map_one, Equiv.Perm.one_apply] at hneg
    exact (hneg ha).elim
  | cons i word ih =>
    intro hneg
    by_cases hv : b.IsPos (rootAction P e (cs.wordProd word) a)
    · have hai : rootAction P e (cs.wordProd word) a = (i : I) := by
        by_contra hne
        have hp := hv.reflectionPerm i.property hne
        apply hneg
        simpa only [cs.wordProd_cons, map_mul, Equiv.Perm.mul_apply,
          rootAction_simple P b cs e hsimple] using hp
      have he : cs.wordProd word * rootReflection P e a = cs.simple i * cs.wordProd word := by
        have h := rootReflection_conjugate P b cs e hsimple (cs.wordProd word) a
        rw [hai, rootReflection_simple P b cs e hsimple] at h
        exact (mul_inv_eq_iff_eq_mul).mp h
      calc
        cs.length (cs.wordProd (i :: word) * rootReflection P e a) =
            cs.length (cs.wordProd word) := by
              rw [cs.wordProd_cons, mul_assoc, he, cs.simple_mul_simple_cancel_left]
        _ < (i :: word).length := Nat.lt_succ_of_le (cs.length_wordProd_le word)
    · have hlt := ih hv
      calc
        cs.length (cs.wordProd (i :: word) * rootReflection P e a) =
            cs.length (cs.simple i * (cs.wordProd word * rootReflection P e a)) := by
              rw [cs.wordProd_cons, mul_assoc]
        _ ≤ cs.length (cs.simple i) + cs.length (cs.wordProd word * rootReflection P e a) :=
          cs.length_mul_le _ _
        _ < (i :: word).length := by
          rw [cs.length_simple]
          simp only [List.length_cons]
          omega

include hsimple in
theorem length_mul_reflection_lt_of_negative (w : W) (a : I) (ha : b.IsPos a)
    (hneg : ¬ b.IsPos (rootAction P e w a)) :
    cs.length (w * rootReflection P e a) < cs.length w := by
  obtain ⟨word, hword, rfl⟩ := cs.exists_isReduced w
  rw [hword.eq]
  exact negative_word_length_lt P b cs e hsimple word a ha hneg

include hsimple in
theorem negative_iff_length_mul_reflection_lt (w : W) (a : I) (ha : b.IsPos a) :
    ¬ b.IsPos (rootAction P e w a) ↔
      cs.length (w * rootReflection P e a) < cs.length w := by
  constructor
  · exact length_mul_reflection_lt_of_negative P b cs e hsimple w a ha
  · intro hlt hp
    have hn : ¬ b.IsPos (rootAction P e (w * rootReflection P e a) a) := by
      rw [rootAction_reflection_self]
      change ¬ 0 < b.height (P.reflectionPerm (rootAction P e w a) (rootAction P e w a))
      have hh : b.height (P.reflectionPerm (rootAction P e w a) (rootAction P e w a)) =
          -b.height (rootAction P e w a) := b.height_reflectionPerm_self _
      rw [hh]
      change 0 < b.height (rootAction P e w a) at hp
      omega
    have hback := length_mul_reflection_lt_of_negative P b cs e hsimple
      (w * rootReflection P e a) a ha hn
    rw [mul_assoc, rootReflection_mul_self, mul_one] at hback
    exact (Nat.lt_asymm hlt hback)

include hsimple in
/-- Actual inversion-root containment for an additive finite gallery. -/
theorem prefix_negative (n : ℕ → W) (k : ℕ)
    (htotal : cs.length (CarterThetaWordInductionR14.representativeWord n k) =
      ∑ i ∈ Finset.range k, cs.length (n i)) (j : ℕ) (hj : j ≤ k)
    (a : I) (ha : b.IsPos a)
    (hneg : ¬ b.IsPos (rootAction P e (CarterThetaWordInductionR14.representativeWord n j) a)) :
    ¬ b.IsPos (rootAction P e (CarterThetaWordInductionR14.representativeWord n k) a) := by
  apply (negative_iff_length_mul_reflection_lt P b cs e hsimple _ a ha).mpr
  apply CoxeterGalleryCertificatesR14.prefix_right_length_decrease cs n k htotal j hj
  exact (negative_iff_length_mul_reflection_lt P b cs e hsimple _ a ha).mp hneg

end Feit.RootCoxeterLengthR14
