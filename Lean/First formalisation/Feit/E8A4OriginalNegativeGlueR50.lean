import Feit.TypeA4PairQuotientQuarterTurnR20

/-! The second glue orientation forced by the given A4-factor isometry in
`e8:a4-normaliser`. The sign change in the second factor identifies the
literal discriminant-three preimage with the already checked discriminant-two
preimage. It sends the SAME quarter-turn to the inverse canonical turn.
This is the missing original coordinate transport, not an identification of
an arbitrary algebraic normalizer with a lattice group. -/
noncomputable section
set_option Elab.async false
set_option maxErrors 5
namespace Feit.E8A4OriginalNegativeGlueR50
open TypeA4PairGlueLatticeR20 TypeA4LatticeDiscriminantR20
open TypeA4PairQuarterTurnR20 TypeA4PairQuotientQuarterTurnR20

def negateSecond : WeightPair ≃+ WeightPair where
  toFun x := (x.1, -x.2)
  invFun x := (x.1, -x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := Prod.ext rfl (neg_add x.2 y.2)

def negativeGlued : AddSubgroup WeightPair :=
  glued.comap negateSecond.toAddMonoidHom

theorem mem_negativeGlued (x : WeightPair) :
    x ∈ negativeGlued ↔ discriminant x.2 = 3 * discriminant x.1 := by
  change discriminant (-x.2) = 2 * discriminant x.1 ↔ _
  rw [map_neg]
  have h32 : (3 : ZMod 5) = -2 := by decide
  rw [h32, neg_mul]
  exact neg_eq_iff_eq_neg

def negativeEquiv : negativeGlued ≃+ glued where
  toFun x := ⟨negateSecond x.val, x.property⟩
  invFun x := ⟨negateSecond x.val, by
    change (x.val.1, -(-x.val.2)) ∈ glued
    simpa only [neg_neg] using x.property⟩
  left_inv x := by apply Subtype.ext; simp [negateSecond]
  right_inv x := by apply Subtype.ext; simp [negateSecond]
  map_add' x y := Subtype.ext (map_add negateSecond x.val y.val)

theorem negativeEquiv_value (x : negativeGlued) :
    (negativeEquiv x).val = (x.val.1, -x.val.2) := rfl

theorem negateSecond_rootPair (x : WeightPair) :
    negateSecond x ∈ rootPair ↔ x ∈ rootPair := by
  rw [rootPair_eq_kernel]
  change (discriminant x.1, discriminant (-x.2)) = (0, 0) ↔
    (discriminant x.1, discriminant x.2) = (0, 0)
  simp only [map_neg, Prod.mk.injEq, neg_eq_zero]

abbrev negativeRootPair : AddSubgroup negativeGlued :=
  rootPair.comap negativeGlued.subtype

theorem negativeRootPair_map :
    negativeRootPair.map negativeEquiv.toAddMonoidHom =
      rootPair.comap glued.subtype := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (negateSecond_rootPair y.val).mpr hy
  · intro hx
    refine ⟨negativeEquiv.symm x, ?_, negativeEquiv.apply_symm_apply x⟩
    exact (negateSecond_rootPair x.val).mpr hx

def negativeQuarterTurn : negativeGlued ≃+ negativeGlued :=
  negativeEquiv.trans (gluedQuarterTurn.symm.trans negativeEquiv.symm)

theorem negativeQuarterTurn_value (x : negativeGlued) :
    (negativeQuarterTurn x).val = (x.val.2, -x.val.1) := by
  change (-(-x.val.2), -x.val.1) = _
  rw [neg_neg]

theorem original_negative_turn_conjugation (x : negativeGlued) :
    negativeEquiv (negativeQuarterTurn x) = gluedQuarterTurn.symm (negativeEquiv x) :=
  negativeEquiv.apply_symm_apply _

theorem negativeQuarterTurn_twice (x : negativeGlued) :
    negativeQuarterTurn (negativeQuarterTurn x) = -x := by
  apply Subtype.ext
  rw [negativeQuarterTurn_value, negativeQuarterTurn_value]
  rfl

abbrev NegativeQuotient := negativeGlued ⧸ negativeRootPair

def negativeQuotientEquiv : NegativeQuotient ≃+ GlueQuotient :=
  QuotientAddGroup.congr negativeRootPair (rootPair.comap glued.subtype)
    negativeEquiv negativeRootPair_map

theorem negativeQuotientEquiv_mk (x : negativeGlued) :
    negativeQuotientEquiv (QuotientAddGroup.mk' negativeRootPair x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype) (negativeEquiv x) := rfl

theorem original_negative_quotient_card : Nat.card NegativeQuotient = 5 := by
  rw [Nat.card_congr negativeQuotientEquiv.toEquiv]
  exact glue_quotient_card

def negativeQuotientTurn : NegativeQuotient ≃+ NegativeQuotient :=
  negativeQuotientEquiv.trans
    (quotientQuarterTurn.symm.trans negativeQuotientEquiv.symm)

private theorem inverse_turn_mk (x : glued) :
    quotientQuarterTurn.symm (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype) (gluedQuarterTurn.symm x) := by
  apply quotientQuarterTurn.injective
  rw [quotientQuarterTurn.apply_symm_apply, quotientQuarterTurn_mk,
    gluedQuarterTurn.apply_symm_apply]

theorem original_negative_quotient_turn_mk (x : negativeGlued) :
    negativeQuotientTurn (QuotientAddGroup.mk' negativeRootPair x) =
      QuotientAddGroup.mk' negativeRootPair (negativeQuarterTurn x) := by
  apply negativeQuotientEquiv.injective
  change negativeQuotientEquiv
    (negativeQuotientEquiv.symm (quotientQuarterTurn.symm
      (negativeQuotientEquiv (QuotientAddGroup.mk' negativeRootPair x)))) = _
  rw [negativeQuotientEquiv.apply_symm_apply, negativeQuotientEquiv_mk,
    inverse_turn_mk, negativeQuotientEquiv_mk, original_negative_turn_conjugation]

theorem original_negative_quotient_order : orderOf negativeQuotientTurn.toEquiv = 4 := by
  have he : negativeQuotientTurn.toEquiv =
      negativeQuotientEquiv.toEquiv.symm.permCongrHom
        quotientQuarterTurn.toEquiv⁻¹ := rfl
  rw [he, MulEquiv.orderOf_eq, orderOf_inv, quotientQuarterTurn_order]

/-- The first factor coordinate is unchanged by the sign correction. -/
def negativeCoordinate : NegativeQuotient ≃+ ZMod 5 :=
  negativeQuotientEquiv.trans coordinate

theorem negativeCoordinate_mk (x : negativeGlued) :
    negativeCoordinate (QuotientAddGroup.mk' negativeRootPair x) =
      discriminant x.val.1 := rfl

theorem original_negative_quotient_scalar (x : NegativeQuotient) :
    negativeCoordinate (negativeQuotientTurn x) = 3 * negativeCoordinate x := by
  change coordinate (negativeQuotientEquiv
    (negativeQuotientEquiv.symm (quotientQuarterTurn.symm
      (negativeQuotientEquiv x)))) = _
  rw [negativeQuotientEquiv.apply_symm_apply]
  change coordinate (coordinate.symm (3 * coordinate (negativeQuotientEquiv x))) = _
  exact coordinate.apply_symm_apply _

#check negateSecond
#check negativeGlued
#check mem_negativeGlued
#check negativeEquiv
#check negativeEquiv_value
#check negateSecond_rootPair
#check negativeRootPair
#check negativeRootPair_map
#check negativeQuarterTurn
#check negativeQuarterTurn_value
#check original_negative_turn_conjugation
#check negativeQuarterTurn_twice
#check NegativeQuotient
#check negativeQuotientEquiv
#check negativeQuotientEquiv_mk
#check original_negative_quotient_card
#check negativeQuotientTurn
#check original_negative_quotient_turn_mk
#check original_negative_quotient_order
#check negativeCoordinate
#check negativeCoordinate_mk
#check original_negative_quotient_scalar
end Feit.E8A4OriginalNegativeGlueR50
