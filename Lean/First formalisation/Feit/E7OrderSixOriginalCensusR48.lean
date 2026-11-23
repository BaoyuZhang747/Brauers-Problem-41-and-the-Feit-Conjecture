import Feit.E7OrderSixOriginalLabelsR48
import Feit.E7D4OriginalCentralCensusR45

/-! Actual order-six restriction census on the same original group.
The fixed-factor form has 27 actual constituents (18 paired and9 single),
and the factor-swapped form has18. Exact original scalar-source alternatives
supply opposite central signs in either orientation, so the union has45.
Which form has the rational lift depends on q modulo twelve; no order-four
sign assignment is reused. The generic ComponentSource/SignSource interfaces
carry the precise GM restriction and central-duality applications. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalCensusR48
open scoped BigOperators
open E7OrderSixOriginalLabelsR48 E7D4OriginalSeriesCensusR45
open E7D4OriginalCentralCensusR45 E7A7OriginalFamilyR44

/-- The factor-fixed form's 27 actual characters from 27 original labels. -/
theorem original_factor_fixed27 (P : ComponentSource FactorFixedLabel component) :
    Nat.card P.EN = 27 ∧
    (∀ i : PairedIndex, Nat.card (P.Packet (pairedLabel i)) = 2) ∧
    (∀ i : SingleIndex, Nat.card (P.Packet (singleLabel i)) = 1) := by
  classical
  have hp (i : PairedIndex) : Nat.card (P.Packet (pairedLabel i)) = 2 := by
    rw [P.packet_card component_involutive, if_pos (paired_fixed i)]
  have hs (i : SingleIndex) : Nat.card (P.Packet (singleLabel i)) = 1 := by
    rw [P.packet_card component_involutive, if_neg (single_moved i)]
  letI (r : PacketIndex) : Finite (P.Packet (representative r)) :=
    Nat.finite_of_card_ne_zero (by
      rcases r with i | i
      · change Nat.card (P.Packet (pairedLabel i)) ≠ 0
        rw [hp]; decide
      · change Nat.card (P.Packet (singleLabel i)) ≠ 0
        rw [hs]; decide)
  have hcount : Nat.card (Σ r : PacketIndex, P.Packet (representative r)) = 27 := by
    rw [Nat.card_sigma, Fintype.sum_sum_type]
    change (∑ i : PairedIndex, Nat.card (P.Packet (pairedLabel i))) +
      (∑ i : SingleIndex, Nat.card (P.Packet (singleLabel i))) = 27
    simp only [hp, hs, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      paired_index_card, single_index_card]
  refine ⟨?_, hp, hs⟩
  exact (Nat.card_congr (P.seriesEquiv component_involutive representative packetIndex
    packetIndex_representative packetIndex_component representative_exhausts)).symm.trans hcount

/-- The factor-swapped form's nine fixed labels each have two constituents. -/
theorem original_factor_swapped18 (P : ComponentSource FactorSwappedLabel id) :
    Nat.card P.EN = 18 ∧ ∀ i : FactorSwappedLabel, Nat.card (P.Packet i) = 2 := by
  classical
  have htau : Function.Involutive (id : FactorSwappedLabel → FactorSwappedLabel) := fun _ => rfl
  have hp (i : FactorSwappedLabel) : Nat.card (P.Packet i) = 2 := by
    rw [P.packet_card htau]
    exact if_pos rfl
  letI (i : FactorSwappedLabel) : Finite (P.Packet i) :=
    Nat.finite_of_card_ne_zero (by rw [hp]; decide)
  have hcount : Nat.card (Σ i : FactorSwappedLabel, P.Packet i) = 18 := by
    rw [Nat.card_sigma]
    simp only [hp, Finset.sum_const, Finset.card_univ, smul_eq_mul, factor_swapped_label_card]
  refine ⟨?_, hp⟩
  exact (Nat.card_congr (P.seriesEquiv htau id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => Or.inl rfl))).symm.trans hcount


variable (P : ComponentSource FactorFixedLabel component)

def pairedSeries : Set (Irr P.M) :=
  {rho | ∃ i : PairedIndex, Irr.LiesAbove P.M.subtype rho (P.character P.s (pairedLabel i))}

def singleSeries : Set (Irr P.M) :=
  {rho | ∃ i : SingleIndex, Irr.LiesAbove P.M.subtype rho (P.character P.s (singleLabel i))}

private def allPackets := P.seriesEquiv component_involutive representative packetIndex
  packetIndex_representative packetIndex_component representative_exhausts

def pairedEquiv : (Σ i : PairedIndex, P.Packet (pairedLabel i)) ≃ pairedSeries P := by
  classical
  apply Equiv.ofBijective (fun x => ⟨x.2.val, x.1, x.2.property⟩)
  constructor
  · rintro ⟨i,rho⟩ ⟨j,chi⟩ he
    have hv : rho.val = chi.val := congrArg Subtype.val he
    have h := (allPackets P).injective
      (show allPackets P ⟨.inl i,rho⟩ = allPackets P ⟨.inl j,chi⟩ from Subtype.ext hv)
    have hij : i = j := Sum.inl.inj (congrArg Sigma.fst h)
    subst j
    have hc : rho = chi := Subtype.ext hv
    subst chi
    rfl
  · rintro ⟨rho,i,hi⟩
    exact ⟨⟨i,⟨rho,hi⟩⟩,rfl⟩

def singleEquiv : (Σ i : SingleIndex, P.Packet (singleLabel i)) ≃ singleSeries P := by
  classical
  apply Equiv.ofBijective (fun x => ⟨x.2.val, x.1, x.2.property⟩)
  constructor
  · rintro ⟨i,rho⟩ ⟨j,chi⟩ he
    have hv : rho.val = chi.val := congrArg Subtype.val he
    have h := (allPackets P).injective
      (show allPackets P ⟨.inr i,rho⟩ = allPackets P ⟨.inr j,chi⟩ from Subtype.ext hv)
    have hij : i = j := Sum.inr.inj (congrArg Sigma.fst h)
    subst j
    have hc : rho = chi := Subtype.ext hv
    subst chi
    rfl
  · rintro ⟨rho,i,hi⟩
    exact ⟨⟨i,⟨rho,hi⟩⟩,rfl⟩

theorem original_factor_fixed_partition :
    Disjoint (pairedSeries P) (singleSeries P) ∧
    pairedSeries P ∪ singleSeries P = P.EN ∧
    Nat.card (pairedSeries P) = 18 ∧ Nat.card (singleSeries P) = 9 := by
  classical
  obtain ⟨_,hp,hs⟩ := original_factor_fixed27 P
  have hd : Disjoint (pairedSeries P) (singleSeries P) := by
    apply Set.disjoint_left.mpr
    rintro rho ⟨i,hi⟩ ⟨j,hj⟩
    have he := (allPackets P).injective
      (show allPackets P ⟨.inl i,⟨rho,hi⟩⟩ = allPackets P ⟨.inr j,⟨rho,hj⟩⟩ from rfl)
    have hidx : (Sum.inl i : PacketIndex) = Sum.inr j :=
      congrArg (fun x : Σ r : PacketIndex, P.Packet (representative r) => x.1) he
    cases hidx
  have hu : pairedSeries P ∪ singleSeries P = P.EN := by
    ext rho
    constructor
    · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · exact P.hocc (pairedLabel i) rho hi
      · exact P.hocc (singleLabel i) rho hi
    · intro hrho
      obtain ⟨⟨i,chi⟩,he⟩ := (allPackets P).surjective ⟨rho,hrho⟩
      have hv : chi.val = rho := congrArg Subtype.val he
      rcases i with i | i
      · exact Or.inl ⟨i,hv ▸ chi.property⟩
      · exact Or.inr ⟨i,hv ▸ chi.property⟩
  letI (i : PairedIndex) : Finite (P.Packet (pairedLabel i)) :=
    Nat.finite_of_card_ne_zero (by rw [hp]; decide)
  letI (i : SingleIndex) : Finite (P.Packet (singleLabel i)) :=
    Nat.finite_of_card_ne_zero (by rw [hs]; decide)
  have hpc : Nat.card (pairedSeries P) = 18 := by
    rw [← Nat.card_congr (pairedEquiv P), Nat.card_sigma]
    simp only [hp, Finset.sum_const, Finset.card_univ, smul_eq_mul, paired_index_card]
  have hsc : Nat.card (singleSeries P) = 9 := by
    rw [← Nat.card_congr (singleEquiv P), Nat.card_sigma]
    simp only [hs, Finset.sum_const, Finset.card_univ, smul_eq_mul, single_index_card]
  exact ⟨hd,hu,hpc,hsc⟩

theorem original_factor_fixed_partition_on_group {N : Type} [Group N] (e : N ≃* P.M) :
    Disjoint (originalSeries e (pairedSeries P)) (originalSeries e (singleSeries P)) ∧
    originalSeries e (pairedSeries P) ∪ originalSeries e (singleSeries P) =
      originalSeries e P.EN ∧
    Nat.card (originalSeries e (pairedSeries P)) = 18 ∧
    Nat.card (originalSeries e (singleSeries P)) = 9 := by
  obtain ⟨hd,hu,hp,hs⟩ := original_factor_fixed_partition P
  refine ⟨?_,?_,(Nat.card_congr (seriesEquiv e _)).trans hp,
    (Nat.card_congr (seriesEquiv e _)).trans hs⟩
  · apply Set.disjoint_left.mpr
    intro chi hchi hchi'
    exact Set.disjoint_left.mp hd hchi hchi'
  · ext chi
    change (VirtualFiberProduct.pullbackIrr e.symm chi ∈ pairedSeries P ∪ singleSeries P) ↔ _
    rw [hu]
    rfl


/-- The source alternatives allow either rational form to carry positive sign. -/
theorem original_census45 {N : Type} [Group N] (zN : Subgroup.center N)
    (fixed : SignSource N zN FactorFixedLabel component)
    (swapped : SignSource N zN FactorSwappedLabel id)
    (hforms :
      (fixed.t = 1 ∧ ∃ v m : ℕ, Odd m ∧
        Nat.card swapped.Fscalarˣ = 2 ^ (v + 1) * m ∧ orderOf swapped.t = 2 ^ (v + 2)) ∨
      (swapped.t = 1 ∧ ∃ v m : ℕ, Odd m ∧
        Nat.card fixed.Fscalarˣ = 2 ^ (v + 1) * m ∧ orderOf fixed.t = 2 ^ (v + 2))) :
    Nat.card fixed.series = 27 ∧ Nat.card swapped.series = 18 ∧
    Disjoint fixed.series swapped.series ∧
    Nat.card (fixed.series ∪ swapped.series : Set (Irr N)) = 45 := by
  classical
  have hf : Nat.card fixed.series = 27 :=
    (Nat.card_congr (seriesEquiv fixed.embedding fixed.base.EN)).trans
      (original_factor_fixed27 fixed.base).1
  have hs : Nat.card swapped.series = 18 :=
    (Nat.card_congr (seriesEquiv swapped.embedding swapped.base.EN)).trans
      (original_factor_swapped18 swapped.base).1
  have hd : Disjoint fixed.series swapped.series := by
    apply Set.disjoint_left.mpr
    intro chi hchi hchi'
    rcases hforms with ⟨ht,v,m,hm,hcard,ho⟩ | ⟨ht,v,m,hm,hcard,ho⟩
    · have hpositive := fixed.original_positive ht ⟨chi,hchi⟩
      have hnegative := swapped.original_negative v m hm hcard ho ⟨chi,hchi'⟩
      have bad : (1 : ℂ) = -1 := hpositive.symm.trans hnegative
      norm_num at bad
    · have hpositive := swapped.original_positive ht ⟨chi,hchi'⟩
      have hnegative := fixed.original_negative v m hm hcard ho ⟨chi,hchi⟩
      have bad : (1 : ℂ) = -1 := hpositive.symm.trans hnegative
      norm_num at bad
  letI : Finite fixed.series := Nat.finite_of_card_ne_zero (by omega)
  letI : Finite swapped.series := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨hf,hs,hd,?_⟩
  calc
    Nat.card (fixed.series ∪ swapped.series : Set (Irr N)) =
        Nat.card (fixed.series ⊕ swapped.series) := Nat.card_congr (Equiv.Set.union hd)
    _ = Nat.card fixed.series + Nat.card swapped.series := Nat.card_sum
    _ = 45 := by omega

end Feit.E7OrderSixOriginalCensusR48
