import Feit.CarterGalleryRootCertificatesR14

/-! The actual positive inversion roots of a reduced simple word, in recursive
reversed-suffix order. Enumeration and distinctness are derived from root signs;
neither an inversion dictionary nor an inversion cardinality is an input. -/
noncomputable section
namespace Feit.ReducedWordRootEnumerationR15
open RootCoxeterLengthR14 CarterGalleryRootCertificatesR14

variable {I X Y W : Type*} [Finite I] [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Group W]
  (P : RootPairing I ℚ X Y) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) {M : CoxeterMatrix b.support} (cs : CoxeterSystem M W)
  (e : W ≃* P.weylGroup)

def suffixRoots : List b.support → List I
  | [] => []
  | i :: l => (suffixRoots l).concat (rootAction P e (cs.wordProd l)⁻¹ i)

theorem suffixRoots_length (l : List b.support) :
    (suffixRoots P b cs e l).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [suffixRoots, List.length_concat, ih, List.length_cons]

theorem reduced_cons_additive (i : b.support) (l : List b.support)
    (hl : cs.IsReduced (i :: l)) :
    cs.length (cs.simple i * cs.wordProd l) =
      cs.length (cs.simple i) + cs.length (cs.wordProd l) := by
  have htail : cs.IsReduced l := by simpa only [List.drop_succ_cons, List.drop_zero] using hl.drop 1
  rw [← cs.wordProd_cons, hl.eq, cs.length_simple, htail.eq, List.length_cons]
  omega

variable (hsimple : ∀ i : b.support,
  e (cs.simple i) = RootPairing.weylGroup.ofIdx P i)

include hsimple in
theorem suffixRoots_spec (l : List b.support) (hl : cs.IsReduced l) :
    (suffixRoots P b cs e l).Nodup ∧
      (∀ a : I, a ∈ suffixRoots P b cs e l ↔
        b.IsPos a ∧ ¬ b.IsPos (rootAction P e (cs.wordProd l) a)) := by
  revert hl
  induction l with
  | nil =>
    intro hl
    constructor
    · simp only [suffixRoots, List.nodup_nil]
    · intro a
      simp only [suffixRoots, List.not_mem_nil, cs.wordProd_nil, map_one,
        Equiv.Perm.one_apply, and_not_self]
  | cons i l ih =>
    intro hl
    have htail : cs.IsReduced l := by
      simpa only [List.drop_succ_cons, List.drop_zero] using hl.drop 1
    obtain ⟨hnd, hmem⟩ := ih htail
    let v : W := cs.wordProd l
    let beta : I := rootAction P e v⁻¹ i
    have hadd := reduced_cons_additive (P := P) (b := b) (cs := cs) i l hl
    have hiNeg : ¬ b.IsPos (rootAction P e (cs.simple i) i) := by
      rw [rootAction_simple P b cs e hsimple]
      exact fun h => ((reflected_self_pos_iff P b i).mp h)
        (b.isPos_of_mem_support i.property)
    have hbeta : b.IsPos beta := inverse_wall_root_pos P b cs e hsimple
      (cs.simple i) v i (b.isPos_of_mem_support i.property) hadd hiNeg
    have hcancel : rootAction P e v beta = (i : I) := rootAction_inv_cancel P e v i
    have hnewnot : beta ∉ suffixRoots P b cs e l := by
      intro hb
      have hn := ((hmem beta).mp hb).2
      change ¬ b.IsPos (rootAction P e v beta) at hn
      rw [hcancel] at hn
      exact hn (b.isPos_of_mem_support i.property)
    have hnewneg : ¬ b.IsPos (rootAction P e (cs.wordProd (i :: l)) beta) := by
      rw [cs.wordProd_cons, map_mul, Equiv.Perm.mul_apply]
      change ¬ b.IsPos (rootAction P e (cs.simple i) (rootAction P e v beta))
      rw [hcancel]
      exact hiNeg
    constructor
    · change ((suffixRoots P b cs e l).concat beta).Nodup
      exact (List.nodup_concat _ _).mpr ⟨hnewnot, hnd⟩
    · intro a
      change a ∈ (suffixRoots P b cs e l).concat beta ↔ _
      rw [List.concat_eq_append, List.mem_append, List.mem_singleton]
      constructor
      · rintro (ha | rfl)
        · obtain ⟨hpos, hneg⟩ := (hmem a).mp ha
          refine ⟨hpos, ?_⟩
          simpa only [cs.wordProd_cons] using
            negative_of_additive P b cs e hsimple (cs.simple i) v hadd a hpos hneg
        · exact ⟨hbeta, hnewneg⟩
      · rintro ⟨hpos, hneg⟩
        by_cases hn : ¬ b.IsPos (rootAction P e v a)
        · exact Or.inl ((hmem a).mpr ⟨hpos, hn⟩)
        · have hp : b.IsPos (rootAction P e v a) := not_not.mp hn
          by_cases heq : rootAction P e v a = (i : I)
          · exact Or.inr ((rootAction P e v).injective (heq.trans hcancel.symm))
          · have hreflection := hp.reflectionPerm i.property heq
            exact False.elim (hneg (by
              simpa only [cs.wordProd_cons, map_mul, Equiv.Perm.mul_apply,
                rootAction_simple P b cs e hsimple] using hreflection))

include hsimple in
theorem reduced_suffixRoots (l : List b.support) (hl : cs.IsReduced l) :
    (suffixRoots P b cs e l).Nodup ∧
      (∀ a : I, a ∈ suffixRoots P b cs e l ↔
        b.IsPos a ∧ ¬ b.IsPos (rootAction P e (cs.wordProd l) a)) ∧
      (suffixRoots P b cs e l).length = cs.length (cs.wordProd l) := by
  obtain ⟨hnd, hm⟩ := suffixRoots_spec P b cs e hsimple l hl
  exact ⟨hnd, hm, (suffixRoots_length P b cs e l).trans hl.eq.symm⟩

end Feit.ReducedWordRootEnumerationR15
