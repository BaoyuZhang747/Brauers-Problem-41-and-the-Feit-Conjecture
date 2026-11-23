import Feit.TitsOriginalMovedRowsR44
import Feit.TitsOriginalFixedSourceR44

/-! The moved Tits rows retain the original ordinary X=rho, one chosen
cyclic line Y, and the SAME native pair P. This additive export keeps the
upper/lower traces and both extension-field bounds omitted by the old
existential relation endpoint. All cyclic and field engines are reused. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TitsOriginalMovedWitnessR44
open FiniteCyclicCarrier TitsOriginalMovedRowsR44
open scoped BigOperators

variable {G : Type} [Group G] [Finite G]

/-- Ambient G, normal top, and X=rho are literal in this witness. -/
def MovedWitness (rho : OrdinaryIrreducibleCharacter G) : Prop :=
  ∃ (H : Subgroup G) (Y : H →* ℂˣ),
    ∃ P : CyclotomicMatchedPairData (⊤ : Subgroup G) H
        (FiniteCyclicInnerAction.normalCharacter rho) (conjugationImage (⊤ : Subgroup G)),
      P.lowerDimension = 1 ∧ rho.field ≤ P.alpha.field ∧
      characterField (fun y => (Y y : ℂ)) = P.alpha.field ∧
      (∀ g, (P.upper.character g : ℂ) = rho.character g) ∧
      (∀ y, (P.lower.character y : ℂ) = (Y y : ℂ))

/-- Export the witnesses of the already-established cyclic constructor. -/
theorem original_inner_witness [IsSimpleGroup G]
    (rho : OrdinaryIrreducibleCharacter G) (hnonabelian : ¬ IsMulCommutative G)
    (x : G) (m : ℕ) (horder : orderOf x = m)
    (hfield : rho.field ≤ cyclotomicField m) (hB : BrauerRealisationInput G) :
    MovedWitness rho := by
  have hcenter := (TitsAutomorphismGeometryR37.center_and_inner_centralizer G hnonabelian).1
  have hfaithful : Function.Injective rho.centralCharacter := by
    intro a b _
    apply Subtype.ext
    exact (Subgroup.mem_bot.mp (hcenter ▸ a.property)).trans
      (Subgroup.mem_bot.mp (hcenter ▸ b.property)).symm
  letI : IsCyclic (Subgroup.center G) := CyclicCentreSourceR12.center_isCyclic rho hfaithful
  have hcard : Nat.card (Subgroup.center G) = 1 := by rw [hcenter]; exact Nat.card_unique
  obtain ⟨c,hc,hp⟩ := CyclicCentreInnerMatchedPairR12.exists_compatible_primitive rho hfaithful x
  have hv := CyclicCentreInnerMatchedPairR12.compatible_valueField rho hfaithful x c hc
  rw [horder,hcard,Nat.lcm_one_right] at hv
  have hle : rho.field ≤ valueField (Subgroup.center G) rho.centralCharacter c :=
    hfield.trans_eq hv.symm
  let R := hB.realise rho
  let Y := FiniteCyclicInnerAction.line rho x c hp
  let P := FiniteCyclicInnerAction.matchedPair rho x c hp R.representation R.affords
    (CyclicCentreInnerMatchedPairR12.carrier_proper x hnonabelian) hle
  have ha : P.alpha.field = valueField (Subgroup.center G) rho.centralCharacter c :=
    FiniteCyclicInnerAction.lower_normal_field rho x c hp
  refine ⟨carrier (Subgroup.center G) x,Y,P,rfl,hle.trans_eq ha.symm,?_,?_,?_⟩
  · exact (FiniteCyclicInnerAction.line_field rho x c hp).trans ha.symm
  · exact R.affords
  · intro y
    exact CyclotomicLinearCharacter.character_coe Y y

/-- Literal five-field case selection, with the original row unchanged. -/
theorem original_moved_witness [IsSimpleGroup G]
    (hnonabelian : ¬ IsMulCommutative G) (rows : Fin 22 ≃ Irr G)
    (hindex : (innerAutomorphisms G).index = 2)
    (a : MulAut G) (ha : a ∉ innerAutomorphisms G)
    (haction : ∀ i g, rows (outsideRow i) (a g) = rows i g)
    (i : Fin 22) (k : MovedKind) (hi : rowKind i = .moved k)
    (hfield : LiteralField k (rows i).field)
    (h8 : ∃ x : G, orderOf x = 8) (h12 : ∃ x : G, orderOf x = 12)
    (h13 : ∃ x : G, orderOf x = 13)
    (z : ℂ) (hz : z ^ 13 = 1)
    (hperiod : (2 * (∑ j ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ), z ^ j) + 1) ^ 2 = 13)
    (hB : BrauerRealisationInput G) :
    (rows i).realization.automorphismStabilizer = innerAutomorphisms G ∧
      MovedWitness (rows i).realization := by
  refine ⟨original_moved_stabilizer rows hindex a ha haction i k hi,?_⟩
  have hf : LiteralField k (rows i).realization.field := by
    simpa only [Irr.realization_field] using hfield
  cases k with
  | negativeTwo =>
    obtain ⟨b,hb,hf⟩ := hf
    obtain ⟨x,hx⟩ := h8
    apply original_inner_witness (rows i).realization hnonabelian x 8 hx ?_ hB
    rw [hf]
    exact DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight b hb
  | positiveThree =>
    obtain ⟨b,hb,hf⟩ := hf
    obtain ⟨x,hx⟩ := h12
    apply original_inner_witness (rows i).realization hnonabelian x 12 hx ?_ hB
    rw [hf, ← SmallUnitaryTwelfthFieldJoinR27.three_sup_adjoin_of_sq_three b hb]
    exact le_sup_right
  | positiveTwo =>
    obtain ⟨b,hb,hf⟩ := hf
    obtain ⟨x,hx⟩ := h8
    apply original_inner_witness (rows i).realization hnonabelian x 8 hx ?_ hB
    rw [hf]
    exact DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight b hb
  | rational =>
    apply original_inner_witness (rows i).realization hnonabelian 1 1 orderOf_one ?_ hB
    rw [show (rows i).realization.field = ⊥ from hf]
    exact bot_le
  | positiveThirteen =>
    obtain ⟨b,hb,hf⟩ := hf
    obtain ⟨x,hx⟩ := h13
    apply original_inner_witness (rows i).realization hnonabelian x 13 hx ?_ hB
    rw [hf]
    exact DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square
      13 z hz {1,3,4,9,10,12} b hb hperiod

end Feit.TitsOriginalMovedWitnessR44
