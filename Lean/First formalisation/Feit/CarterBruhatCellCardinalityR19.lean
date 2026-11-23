import Feit.CarterBorelProjectionR15
import Feit.CarterUnipotentNormalizerR16
import Feit.CarterPositiveLeviUR15
import Feit.CarterConjugateSupportCellR16

/-! Count the actual original Borel cell by its inversion subgroup.
The product parametrization and its uniqueness are derived from the original
G1 factorization, the torus defect, and the trivial opposite-unipotent
intersection. No cell cardinality or parabolic index is a premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterBruhatCellCardinalityR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRootGroupsR15 CarterLiftAveragesR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C)

include hBN hproduct in
theorem radical_empty : C.radical b ∅ = D.U := by
  rw [CarterInversionGeneratedR15.U_eq_generated_positive C hBN hproduct]
  unfold RootCoordinates.radical
  rw [CarterTorusPCoreR15.rootsIn_empty C]
  simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true]

variable {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN hproduct pin in
theorem B_inf_negativeU : D.B ⊓ C.negativeU = ⊥ := by
  have hp : IsPGroup p C.negativeU :=
    hBN.U_pgroup.map (MulAut.conj (C.representative C.longest)⁻¹).toMonoidHom
  have hU := CarterBorelProjectionR15.p_subgroup_le_B_le_U C hBN
    (D.B ⊓ C.negativeU) hp.to_inf_right inf_le_left
  apply le_antisymm _ bot_le
  calc
    D.B ⊓ C.negativeU ≤ D.U ⊓ C.negativeU := le_inf hU inf_le_right
    _ = ⊥ := CarterUnipotentNormalizerR16.U_inf_negativeU C pin hproduct

include hBN in
theorem inverse_conjugate_inversion_le_negative (w : D.W) :
    C.conjugate (C.representative w)⁻¹ (C.inversionU w⁻¹) ≤ C.negativeU := by
  have he := conjugate_lift C (C.inversionU w⁻¹)
    (torus_le_normalizer_inversionU C hBN w⁻¹) (C.lift w)⁻¹ w⁻¹
    (by rw [map_inv, C.lift_quotient])
  change C.conjugate (C.representative w)⁻¹ (C.inversionU w⁻¹) = _ at he
  rw [he]
  rintro x ⟨y, hy, rfl⟩
  have hy' : y ∈ C.conjugate (C.representative w⁻¹)⁻¹ C.negativeU := by
    have hi : C.inversionU w⁻¹ =
        D.U ⊓ C.conjugate (C.representative w⁻¹)⁻¹ C.negativeU := by
      change D.U ⊓ C.conjugate
        (C.representative C.longest * C.representative w⁻¹)⁻¹ D.U = _
      rw [mul_inv_rev, conjugate_mul]
      rfl
    rw [hi] at hy
    exact hy.2
  obtain ⟨z, hz, rfl⟩ := hy'
  change C.representative w⁻¹ *
    ((C.representative w⁻¹)⁻¹ * z * ((C.representative w⁻¹)⁻¹)⁻¹) *
      (C.representative w⁻¹)⁻¹ ∈ C.negativeU
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_inv,
    mul_inv_cancel, mul_one, SetLike.mem_coe] using hz

variable (hG1 : FullToReducedGeometry C)

include hBN hproduct hG1 in
theorem cell_inverse_factor (w : D.W) (x : G)
    (hx : x ∈ C.doubleCoset (C.representative w)⁻¹) :
    ∃ b' : D.B, ∃ h : C.inversionU w⁻¹,
      x = (b' : G) * (C.representative w)⁻¹ * (h : G) := by
  obtain ⟨a, d, hd⟩ := hx
  obtain ⟨t, u, htu⟩ := CarterBorelProjectionR15.torus_first_factor C hBN d
  have hf := hG1 ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) w
    (by simp only [RootCoordinates.imageSimple, Finset.map_empty])
  dsimp only at hf
  have hred : C.reducedU ∅ w = C.inversionU w⁻¹ := by
    rw [RootCoordinates.reducedU, radical_empty C hBN hproduct]
    exact inf_eq_right.mpr inf_le_left
  rw [radical_empty C hBN hproduct, hred] at hf
  obtain ⟨v, h, hvh⟩ := hf.2.2.2.1 u
  have htT : (C.representative w)⁻¹ * (t : G) * C.representative w ∈ D.T :=
    (Subgroup.mem_normalizer_iff''.mp
      (normalizer_torus (D := D) (C.lift w).property) (t : G)).mp t.property
  have hvU : (C.representative w)⁻¹ * (v : G) * C.representative w ∈ D.U :=
    hf.2.2.2.2 ⟨v, v.property, by
      change (C.representative w)⁻¹ * (v : G) * ((C.representative w)⁻¹)⁻¹ = _
      rw [inv_inv]⟩
  refine ⟨⟨(a : G) *
    ((C.representative w)⁻¹ * (t : G) * C.representative w) *
    ((C.representative w)⁻¹ * (v : G) * C.representative w),
    D.B.mul_mem (D.B.mul_mem a.property htT.1) (hBN.U_le_B hvU)⟩, h, ?_⟩
  rw [hd, htu, hvh]
  simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]

include hBN hproduct pin hG1 in
theorem cell_inverse_card (w : D.W) :
    Nat.card (C.doubleCoset (C.representative w)⁻¹) =
      Nat.card D.B * Nat.card (C.inversionU w⁻¹) := by
  let H := C.inversionU w⁻¹
  let K := C.conjugate (C.representative w)⁻¹ H
  have hK : K ≤ C.negativeU := inverse_conjugate_inversion_le_negative C hBN w
  have hdis : Disjoint D.B K := disjoint_iff.mpr (by
    apply le_antisymm _ bot_le
    calc D.B ⊓ K ≤ D.B ⊓ C.negativeU := inf_le_inf_left _ hK
         _ = ⊥ := B_inf_negativeU C hBN hproduct pin)
  let conjH : H → K := fun h =>
    ⟨(MulAut.conj (C.representative w)⁻¹) (h : G), ⟨h, h.property, rfl⟩⟩
  let f : D.B × H → C.doubleCoset (C.representative w)⁻¹ := fun z =>
    ⟨(z.1 : G) * (C.representative w)⁻¹ * (z.2 : G),
      ⟨z.1, ⟨z.2, hBN.U_le_B z.2.property.1⟩, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hv := congrArg (fun z : C.doubleCoset (C.representative w)⁻¹ =>
        (z : G) * C.representative w) hxy
      have hm : (x.1 : G) * (conjH x.2 : G) =
          (y.1 : G) * (conjH y.2 : G) := by
        simpa only [f, conjH, MulAut.conj_apply, inv_inv, mul_assoc] using hv
      have hp : (x.1, conjH x.2) = (y.1, conjH y.2) :=
        Subgroup.mul_injective_of_disjoint hdis hm
      refine Prod.ext ?_ ?_
      · exact congrArg (fun z : D.B × K => z.1) hp
      · apply Subtype.ext
        exact (MulAut.conj (C.representative w)⁻¹).injective
          (congrArg (fun z : D.B × K => (z.2 : G)) hp)
    · intro x
      obtain ⟨a, h, he⟩ := cell_inverse_factor C hBN hproduct hG1 w x x.property
      exact ⟨(a, h), Subtype.ext he.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_prod _ _)

include hBN hproduct pin hG1 in
theorem cell_card (w : D.W) :
    Nat.card (C.doubleCoset (C.representative w)) =
      Nat.card D.B * Fintype.card k ^ C.coxeter.length w := by
  have he : C.doubleCoset (C.representative w⁻¹)⁻¹ =
      C.doubleCoset (C.representative w) := by
    ext x
    exact CarterConjugateSupportCellR16.double_coset_lift_iff C D.B inf_le_left
      (C.lift w⁻¹)⁻¹ w (by rw [map_inv, C.lift_quotient, inv_inv]) x
  rw [← he, cell_inverse_card C hBN hproduct pin hG1,
    CarterOriginalIndexR15.inversion_card C pin hproduct, inv_inv]

end Feit.CarterBruhatCellCardinalityR19
