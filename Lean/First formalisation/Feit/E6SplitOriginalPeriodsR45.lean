import Feit.E6ActualQuadraticMatchedR44
import Feit.AbelianTwoSemidirectGeometry
import Feit.E6OriginalTwistedLineR38
import Feit.CyclicNormSplitQuotient

/-! The actual split C2 x Cf actor supplies the lower construction's periods,
powers, commutation and quotient generation. The retained product semidirect
geometry is specialized, not rebuilt. The remaining cyclic/diagonal equations
are the original E6 structural source; no lower character or field is input. -/
noncomputable section
namespace Feit.E6SplitOriginalPeriodsR45
open E6SplitGraphFieldRangeR43 AbelianTwoSemidirectGeometry CyclicNormCarrier
open E6ActualQuadraticMatchedR44 E6InvolutionGaussFieldR44

variable {G : Type} [Group G] [Finite G] (f : ℕ) [NeZero f]
  (a : Actors f →* MulAut G)

abbrev base : Subgroup (G ⋊[a] Actors f) := SemidirectProduct.inl.range
abbrev middle : Subgroup (G ⋊[a] Actors f) := middleL a
abbrev graph : G ⋊[a] Actors f := oddInclusion a (Multiplicative.ofAdd 1)
abbrev field : G ⋊[a] Actors f := twoInclusion a (Multiplicative.ofAdd 1)

instance baseNormal : (base f a).Normal := by
  rw [base, ← normalN_eq_range a]
  infer_instance

private theorem generator_spans (n : ℕ) [NeZero n] :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n)) = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨(x.toAdd.val : ℤ), ?_⟩
  change Multiplicative.ofAdd (1 : ZMod n) ^ (x.toAdd.val : ℤ) = x
  rw [zpow_natCast, ← ofAdd_nsmul, Nat.smul_one_eq_cast,
    ZMod.natCast_zmod_val]
  rfl

private theorem graphComplement : oddComplement a = Subgroup.zpowers (graph f a) := by
  rw [oddComplement, MonoidHom.range_eq_map, ← generator_spans 2, MonoidHom.map_zpowers]

private theorem fieldComplement : twoComplement a = Subgroup.zpowers (field f a) := by
  rw [twoComplement, MonoidHom.range_eq_map, ← generator_spans f, MonoidHom.map_zpowers]

theorem middle_eq_graph_cover : base f a ⊔ Subgroup.zpowers (graph f a) = middle f a := by
  rw [middle, middleL_eq_sup, normalN_eq_range, graphComplement]

theorem graph_period : period (base f a) (graph f a) = 2 := by
  rw [E6OriginalTwistedLineR38.period_of_projection
    (SemidirectProduct.rightHom : (G ⋊[a] Actors f) →* Actors f) (base f a)
    (by exact (normalN_eq_range a)) (graph f a)]
  change orderOf ((MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod f)))
    (Multiplicative.ofAdd (1 : ZMod 2))) = 2
  rw [orderOf_injective _ (fun _ _ h => congrArg Prod.fst h)]
  exact ZMod.addOrderOf_one 2

theorem field_period : period (middle f a) (field f a) = f := by
  rw [E6OriginalTwistedLineR38.period_of_projection (twoProjection a) (middle f a)
    rfl (field f a)]
  exact ZMod.addOrderOf_one f

theorem graph_square : graph f a ^ 2 = 1 := by
  have ho : orderOf (graph f a) = 2 := by
    rw [graph, orderOf_injective (oddInclusion a)
      (fun _ _ h => congrArg (fun x : G ⋊[a] Actors f => x.right.1) h)]
    exact ZMod.addOrderOf_one 2
  simpa only [ho] using pow_orderOf_eq_one (graph f a)

theorem field_power : field f a ^ f = 1 := by
  have ho : orderOf (field f a) = f := by
    rw [field, orderOf_injective (twoInclusion a)
      (fun _ _ h => congrArg (fun x : G ⋊[a] Actors f => x.right.2) h)]
    exact ZMod.addOrderOf_one f
  simpa only [ho] using pow_orderOf_eq_one (field f a)

theorem actors_commute : Commute (graph f a) (field f a) :=
  (Commute.all (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod f)))
    ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod f))).map SemidirectProduct.inr

theorem field_generates : Subgroup.zpowers (QuotientGroup.mk' (middle f a) (field f a)) = ⊤ := by
  apply split_quotient_generator
  rw [← fieldComplement f a]
  exact middleL_complement a

/-- Canonical actor clauses are derived; only original cyclic/diagonal source
geometry remains in the input. The output is the exact existing LowerSource. -/
def originalLowerSource (S Delta : Subgroup (G ⋊[a] Actors f))
    [S.Normal] [IsMulCommutative Delta] (a0 : G ⋊[a] Actors f) (p : ℕ)
    (hp : 0 < lowerPeriod p) (ha0 : orderOf a0 = lowerPeriod p)
    (hSD : S ⊔ Delta = base f a) (haS : a0 ∈ S)
    (hcomm : ∀ l : Subgroup.zpowers a0, ∀ d : Delta, Commute (l : G ⋊[a] Actors f) d)
    (hdisjoint : Subgroup.zpowers a0 ⊓ Delta = ⊥)
    (hgL : graph f a ∈ Subgroup.centralizer (Subgroup.zpowers a0 : Set (G ⋊[a] Actors f)))
    (hgD : graph f a ∈ Subgroup.normalizer (Delta : Set (G ⋊[a] Actors f)))
    (hfL : field f a ∈ Subgroup.centralizer (Subgroup.zpowers a0 : Set (G ⋊[a] Actors f)))
    (hfD : field f a ∈ Subgroup.normalizer (Delta : Set (G ⋊[a] Actors f)))
    (hnoncomm : ¬ IsMulCommutative S) :
    LowerSource S (base f a) (middle f a) (graph f a) (field f a) p f where
  Delta := Delta
  delta_commutative := inferInstance
  a0 := a0
  lower_positive := hp
  generator_order := ha0
  diagonal_cover := hSD
  graph_cover := middle_eq_graph_cover f a
  generator_mem := haS
  commute := hcomm
  disjoint := hdisjoint
  graph_centralizes := hgL
  graph_normalizes := hgD
  field_centralizes := hfL
  field_normalizes := hfD
  actors_commute := actors_commute f a
  graph_square := graph_square f a
  field_power := field_power f a
  graph_period := graph_period f a
  field_period := field_period f a
  field_generates := field_generates f a
  noncommutative := hnoncomm

end Feit.E6SplitOriginalPeriodsR45
