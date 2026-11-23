import Feit.TypeA4PairA4RootGeneratedR22

/-! The two original coordinate A4 labels and the action of the SAME literal
positive-lift word on them. The corrected word acts by the inverse power.
No root-parameter word independence or factor-matching hypothesis is used. -/
noncomputable section
namespace Feit.TypeA4PairA4FactorWordActionR22
open TypeADiagonalLatticesR8 TypeA4PairGlueLatticeR20
open TypeA4LatticeOppositionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairPositiveLiftR20
open TypeA4PairPositiveLiftReflectionWordR20 TypeA4PairWordRootTransportR22
open TypeA4PairA4RootGeneratedR22

def a4FactorLabel : Bool → glued → Prop
  | false, x => ∃ j l : Fin 5, j ≠ l ∧ x.val = (root (Fin 5) j l, 0)
  | true, x => ∃ j l : Fin 5, j ≠ l ∧ x.val = (0, root (Fin 5) j l)

theorem a4RootLabel_iff (x : glued) :
    a4RootLabel x ↔ a4FactorLabel false x ∨ a4FactorLabel true x := Iff.rfl

theorem wordAction_append (w v : List (Fin 8)) :
    wordAction (w ++ v) = wordAction v * wordAction w := by
  simp only [wordAction, List.reverse_append, List.map_append, List.prod_append]

theorem wordAction_inverseWord (w : List (Fin 8)) :
    wordAction (inverseWord w) = (wordAction w)⁻¹ := by
  induction w with
  | nil => simp only [inverseWord, wordAction_nil, inv_one]
  | cons i w ih =>
      have hs : simpleReflection i * simpleReflection i = 1 := by
        apply LinearEquiv.ext
        intro x
        exact simpleReflection_involutive i x
      have ht : wordAction [i, i, i] = (simpleReflection i)⁻¹ := by
        apply eq_inv_iff_mul_eq_one.mpr
        simp only [wordAction_cons, wordAction_nil, one_mul]
        calc
          (simpleReflection i * simpleReflection i * simpleReflection i) *
              simpleReflection i =
            (simpleReflection i * simpleReflection i) *
              (simpleReflection i * simpleReflection i) := mul_assoc _ _ _
          _ = 1 := by simp only [hs, one_mul]
      rw [inverseWord, wordAction_append, ht, ih, wordAction_cons, mul_inv_rev]

theorem wordAction_repeatWord (w : List (Fin 8)) (n : ℕ) :
    wordAction (repeatWord w n) = wordAction w ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatWord, wordAction_append, ih, pow_succ']

theorem wordAction_positiveLiftWord :
    wordAction positiveLiftWord = gluedPositiveLift.toIntLinearEquiv := by
  have hq : wordAction TypeA4QuarterTurnWordCertificateR20.reflectionWord =
      TypeA4PairQuarterTurnR20.gluedQuarterTurn.toIntLinearEquiv :=
    gluedQuarterTurn_eq_word.symm
  rw [positiveLiftWord, wordAction_append, hq]
  exact gluedPositiveLift_eq_word.symm

theorem a4FactorLabel_positiveLift (b : Bool) (x : glued)
    (hx : a4FactorLabel b x) :
    a4FactorLabel (!b) (gluedPositiveLift x) := by
  cases b with
  | false =>
      obtain ⟨j, l, hjl, hx⟩ := hx
      refine ⟨l.rev, j.rev, fun h => hjl (Fin.rev_injective h).symm, ?_⟩
      change (x.val.2, opposition x.val.1) = (0, root (Fin 5) l.rev j.rev)
      simp only [hx, opposition_root]
  | true =>
      obtain ⟨j, l, hjl, hx⟩ := hx
      refine ⟨j, l, hjl, ?_⟩
      change (x.val.2, opposition x.val.1) = (root (Fin 5) j l, 0)
      simp only [hx, map_zero]

theorem a4FactorLabel_positiveLift_inv (b : Bool) (x : glued)
    (hx : a4FactorLabel b x) :
    a4FactorLabel (!b) (gluedPositiveLift.symm x) := by
  cases b with
  | false =>
      obtain ⟨j, l, hjl, hx⟩ := hx
      refine ⟨j, l, hjl, ?_⟩
      change (opposition x.val.2, x.val.1) = (0, root (Fin 5) j l)
      simp only [hx, map_zero]
  | true =>
      obtain ⟨j, l, hjl, hx⟩ := hx
      refine ⟨l.rev, j.rev, fun h => hjl (Fin.rev_injective h).symm, ?_⟩
      change (opposition x.val.2, x.val.1) = (root (Fin 5) l.rev j.rev, 0)
      simp only [hx, opposition_root]

theorem a4FactorLabel_positiveLift_pow (b : Bool) (n : ℕ)
    (hn : n = 1 ∨ n = 3) (x : glued) (hx : a4FactorLabel b x) :
    a4FactorLabel (!b) ((gluedPositiveLift.toIntLinearEquiv ^ n) x) := by
  rcases hn with rfl | rfl
  · simpa only [pow_one, AddEquiv.coe_toIntLinearEquiv] using
      a4FactorLabel_positiveLift b x hx
  · have h1 := a4FactorLabel_positiveLift b x hx
    have h2 := a4FactorLabel_positiveLift (!b) _ h1
    have h3 := a4FactorLabel_positiveLift (!(!b)) _ h2
    simpa only [Bool.not_not, pow_succ, pow_zero, one_mul,
      LinearEquiv.mul_apply, AddEquiv.coe_toIntLinearEquiv] using h3

theorem a4FactorLabel_positiveLift_inv_pow (b : Bool) (n : ℕ)
    (hn : n = 1 ∨ n = 3) (x : glued) (hx : a4FactorLabel b x) :
    a4FactorLabel (!b) (((gluedPositiveLift.toIntLinearEquiv ^ n)⁻¹) x) := by
  rcases hn with rfl | rfl
  · simpa only [pow_one, LinearEquiv.coe_inv, AddEquiv.coe_symm_toIntLinearEquiv] using
      a4FactorLabel_positiveLift_inv b x hx
  · have h1 := a4FactorLabel_positiveLift_inv b x hx
    have h2 := a4FactorLabel_positiveLift_inv (!b) _ h1
    have h3 := a4FactorLabel_positiveLift_inv (!(!b)) _ h2
    simpa only [Bool.not_not, pow_succ, pow_zero, one_mul, mul_inv_rev,
      LinearEquiv.mul_apply, LinearEquiv.coe_inv,
      AddEquiv.coe_symm_toIntLinearEquiv] using h3

theorem a4FactorLabel_correctedWord (b : Bool) (n : ℕ)
    (hn : n = 1 ∨ n = 3) (x : glued) (hx : a4FactorLabel b x) :
    a4FactorLabel (!b)
      (wordAction (inverseWord (repeatWord positiveLiftWord n)) x) := by
  rw [wordAction_inverseWord, wordAction_repeatWord, wordAction_positiveLiftWord]
  exact a4FactorLabel_positiveLift_inv_pow b n hn x hx

theorem a4FactorLabel_preimageWord (b : Bool) (n : ℕ)
    (hn : n = 1 ∨ n = 3) (x : glued) (hx : a4FactorLabel b x) :
    a4FactorLabel (!b)
      (wordAction (inverseWord (inverseWord (repeatWord positiveLiftWord n))) x) := by
  rw [wordAction_inverseWord, wordAction_inverseWord, inv_inv,
    wordAction_repeatWord, wordAction_positiveLiftWord]
  exact a4FactorLabel_positiveLift_pow b n hn x hx

end Feit.TypeA4PairA4FactorWordActionR22
