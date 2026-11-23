import Feit.E7OrderFourOriginalLabelsR46
import Feit.E7D4OriginalCentralCensusR45

/-! Actual order-four constituent census and branch partition, retaining
literal restriction occurrence in the original Jordan family. Generic
cyclic-quotient Clifford theory proves packet sizes; the new50 labels give
40 actual split characters (20 paired and20 single) and the new10 twisted
labels give20 actual twisted characters. Actual central-sign duality
proves the two original series disjoint. Neither character counts nor
matched/rationality conclusions are source premises. The generic source
structures from the D4-named files are used only at their arbitrary-label
interfaces; their D4 label action and source application are not reused. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderFourOriginalCensusR46
open scoped BigOperators
open E7OrderFourOriginalLabelsR46 E7D4OriginalSeriesCensusR45
open E7D4OriginalCentralCensusR45 E7A7OriginalFamilyR44

/-- The split form's 40 ACTUAL characters, not its 50 upper labels. -/
theorem original_split40 (P : ComponentSource SplitLabel component) :
    Nat.card P.EN = 40 ∧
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
  have hcount : Nat.card (Σ r : PacketIndex, P.Packet (representative r)) = 40 := by
    rw [Nat.card_sigma, Fintype.sum_sum_type]
    change (∑ i : PairedIndex, Nat.card (P.Packet (pairedLabel i))) +
      (∑ i : SingleIndex, Nat.card (P.Packet (singleLabel i))) = 40
    simp only [hp, hs, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      paired_index_card, single_index_card]
  refine ⟨?_, hp, hs⟩
  exact (Nat.card_congr (P.seriesEquiv component_involutive representative packetIndex
    packetIndex_representative packetIndex_component representative_exhausts)).symm.trans hcount

/-- The twisted form's ten fixed labels each have two constituents. -/
theorem original_twisted20 (P : ComponentSource TwistedLabel id) :
    Nat.card P.EN = 20 ∧ ∀ i : TwistedLabel, Nat.card (P.Packet i) = 2 := by
  classical
  have htau : Function.Involutive (id : TwistedLabel → TwistedLabel) := fun _ => rfl
  have hp (i : TwistedLabel) : Nat.card (P.Packet i) = 2 := by
    rw [P.packet_card htau]
    exact if_pos rfl
  letI (i : TwistedLabel) : Finite (P.Packet i) :=
    Nat.finite_of_card_ne_zero (by rw [hp]; decide)
  have hcount : Nat.card (Σ i : TwistedLabel, P.Packet i) = 20 := by
    rw [Nat.card_sigma]
    simp only [hp, Finset.sum_const, Finset.card_univ, smul_eq_mul, twisted_label_card]
  refine ⟨?_, hp⟩
  exact (Nat.card_congr (P.seriesEquiv htau id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => Or.inl rfl))).symm.trans hcount


variable (P : ComponentSource SplitLabel component)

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

theorem original_split_partition :
    Disjoint (pairedSeries P) (singleSeries P) ∧
    pairedSeries P ∪ singleSeries P = P.EN ∧
    Nat.card (pairedSeries P) = 20 ∧ Nat.card (singleSeries P) = 20 := by
  classical
  obtain ⟨_,hp,hs⟩ := original_split40 P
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
  have hpc : Nat.card (pairedSeries P) = 20 := by
    rw [← Nat.card_congr (pairedEquiv P), Nat.card_sigma]
    simp only [hp, Finset.sum_const, Finset.card_univ, smul_eq_mul, paired_index_card]
  have hsc : Nat.card (singleSeries P) = 20 := by
    rw [← Nat.card_congr (singleEquiv P), Nat.card_sigma]
    simp only [hs, Finset.sum_const, Finset.card_univ, smul_eq_mul, single_index_card]
  exact ⟨hd,hu,hpc,hsc⟩

theorem original_split_partition_on_group {N : Type} [Group N] (e : N ≃* P.M) :
    Disjoint (originalSeries e (pairedSeries P)) (originalSeries e (singleSeries P)) ∧
    originalSeries e (pairedSeries P) ∪ originalSeries e (singleSeries P) =
      originalSeries e P.EN ∧
    Nat.card (originalSeries e (pairedSeries P)) = 20 ∧
    Nat.card (originalSeries e (singleSeries P)) = 20 := by
  obtain ⟨hd,hu,hp,hs⟩ := original_split_partition P
  refine ⟨?_,?_,(Nat.card_congr (seriesEquiv e _)).trans hp,
    (Nat.card_congr (seriesEquiv e _)).trans hs⟩
  · apply Set.disjoint_left.mpr
    intro chi hchi hchi'
    exact Set.disjoint_left.mp hd hchi hchi'
  · ext chi
    change (VirtualFiberProduct.pullbackIrr e.symm chi ∈ pairedSeries P ∪ singleSeries P) ↔ _
    rw [hu]
    rfl


theorem original_census60 {N : Type} [Group N] (zN : Subgroup.center N)
    (split : SignSource N zN SplitLabel component)
    (twisted : SignSource N zN TwistedLabel id)
    (hsplit : split.t = 1) (v m : ℕ) (hm : Odd m)
    (hcard : Nat.card twisted.Fscalarˣ = 2 ^ (v + 1) * m)
    (htwisted : orderOf twisted.t = 2 ^ (v + 2)) :
    Nat.card split.series = 40 ∧ Nat.card twisted.series = 20 ∧
    Disjoint split.series twisted.series ∧
    Nat.card (split.series ∪ twisted.series : Set (Irr N)) = 60 ∧
    (∀ chi : split.series, chi.val zN.val / chi.val 1 = 1) ∧
    (∀ chi : twisted.series, chi.val zN.val / chi.val 1 = -1) := by
  classical
  have hs : Nat.card split.series = 40 :=
    (Nat.card_congr (seriesEquiv split.embedding split.base.EN)).trans (original_split40 split.base).1
  have ht : Nat.card twisted.series = 20 :=
    (Nat.card_congr (seriesEquiv twisted.embedding twisted.base.EN)).trans (original_twisted20 twisted.base).1
  have hpositive := split.original_positive hsplit
  have hnegative := twisted.original_negative v m hm hcard htwisted
  have hd : Disjoint split.series twisted.series := by
    apply Set.disjoint_left.mpr
    intro chi hchi hchi'
    have h1 := hpositive ⟨chi,hchi⟩
    have hn := hnegative ⟨chi,hchi'⟩
    have bad : (1 : ℂ) = -1 := h1.symm.trans hn
    norm_num at bad
  letI : Finite split.series := Nat.finite_of_card_ne_zero (by omega)
  letI : Finite twisted.series := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨hs, ht, hd, ?_, hpositive, hnegative⟩
  calc
    Nat.card (split.series ∪ twisted.series : Set (Irr N)) = Nat.card (split.series ⊕ twisted.series) :=
      Nat.card_congr (Equiv.Set.union hd)
    _ = Nat.card split.series + Nat.card twisted.series := Nat.card_sum
    _ = 60 := by omega


end Feit.E7OrderFourOriginalCensusR46
