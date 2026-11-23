import Feit.E7D4OriginalCentralCensusR45

/-! Partition the actual split series into its forty paired characters and
eighteen singleton characters. The sets use literal restriction occurrence,
not a second character labelling. The existing original packet equivalence
proves disjointness and exhaustion. Adding the twisted forty gives the
actual eighty paired and eighteen singleton characters on the same group.
Matched constructions and rational adjoint-parent applicability remain
separate; no matched or rationality conclusion is a counting input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7D4OriginalBranchCensusR46
open scoped BigOperators
open E7D4OriginalLabelActionR45 E7D4OriginalSeriesCensusR45
open E7D4OriginalCentralCensusR45 E7A7OriginalFamilyR44

variable (P : ComponentSource SplitLabel component)

def pairedSeries : Set (Irr P.M) :=
  {rho | ∃ i : Fin 10 × Bool, Irr.LiesAbove P.M.subtype rho (P.character P.s (pairedLabel i))}

def singleSeries : Set (Irr P.M) :=
  {rho | ∃ i : SingleIndex, Irr.LiesAbove P.M.subtype rho (P.character P.s (singleLabel i))}

private def allPackets := P.seriesEquiv component_involutive representative packetIndex
  packetIndex_representative packetIndex_component representative_exhausts

def pairedEquiv : (Σ i : Fin 10 × Bool, P.Packet (pairedLabel i)) ≃ pairedSeries P := by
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
    Nat.card (pairedSeries P) = 40 ∧ Nat.card (singleSeries P) = 18 := by
  classical
  obtain ⟨_,hp,hs⟩ := original_split58 P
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
  letI (i : Fin 10 × Bool) : Finite (P.Packet (pairedLabel i)) :=
    Nat.finite_of_card_ne_zero (by rw [hp]; decide)
  letI (i : SingleIndex) : Finite (P.Packet (singleLabel i)) :=
    Nat.finite_of_card_ne_zero (by rw [hs]; decide)
  have hpc : Nat.card (pairedSeries P) = 40 := by
    rw [← Nat.card_congr (pairedEquiv P), Nat.card_sigma]
    simp only [hp, Finset.sum_const, Finset.card_univ, smul_eq_mul, paired_index_card]
  have hsc : Nat.card (singleSeries P) = 18 := by
    rw [← Nat.card_congr (singleEquiv P), Nat.card_sigma]
    simp only [hs, Finset.sum_const, Finset.card_univ, smul_eq_mul, single_index_card]
  exact ⟨hd,hu,hpc,hsc⟩

theorem original_split_partition_on_group {N : Type} [Group N] (e : N ≃* P.M) :
    Disjoint (originalSeries e (pairedSeries P)) (originalSeries e (singleSeries P)) ∧
    originalSeries e (pairedSeries P) ∪ originalSeries e (singleSeries P) =
      originalSeries e P.EN ∧
    Nat.card (originalSeries e (pairedSeries P)) = 40 ∧
    Nat.card (originalSeries e (singleSeries P)) = 18 := by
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

theorem original_eighty_eighteen {N : Type} [Group N] (zN : Subgroup.center N)
    (split : SignSource N zN SplitLabel component)
    (twisted : SignSource N zN TwistedLabel id)
    (hsplit : split.t = 1) (v m : ℕ) (hm : Odd m)
    (hcard : Nat.card twisted.Fscalarˣ = 2 ^ (v + 1) * m)
    (htwisted : orderOf twisted.t = 2 ^ (v + 2)) :
    let paired := originalSeries split.embedding (pairedSeries split.base) ∪ twisted.series
    let single := originalSeries split.embedding (singleSeries split.base)
    Disjoint paired single ∧ paired ∪ single = split.series ∪ twisted.series ∧
    Nat.card paired = 80 ∧ Nat.card single = 18 := by
  classical
  dsimp only
  obtain ⟨_,ht,hd,_,_,_⟩ := original_census98 zN split twisted hsplit v m hm hcard htwisted
  obtain ⟨hds,hunion,hp,hs⟩ := original_split_partition_on_group split.base split.embedding
  change originalSeries split.embedding (pairedSeries split.base) ∪
    originalSeries split.embedding (singleSeries split.base) = split.series at hunion
  have hple : originalSeries split.embedding (pairedSeries split.base) ≤ split.series := by
    intro chi hchi
    rw [← hunion]
    exact Or.inl hchi
  have hsle : originalSeries split.embedding (singleSeries split.base) ≤ split.series := by
    intro chi hchi
    rw [← hunion]
    exact Or.inr hchi
  have hpt : Disjoint (originalSeries split.embedding (pairedSeries split.base)) twisted.series := by
    apply Set.disjoint_left.mpr
    intro chi hchi htchi
    exact Set.disjoint_left.mp hd (hple hchi) htchi
  have htotal : Disjoint
      (originalSeries split.embedding (pairedSeries split.base) ∪ twisted.series)
      (originalSeries split.embedding (singleSeries split.base)) := by
    apply Set.disjoint_left.mpr
    intro chi hchi hsingle
    rcases hchi with hpaired | htwist
    · exact Set.disjoint_left.mp hds hpaired hsingle
    · exact Set.disjoint_left.mp hd (hsle hsingle) htwist
  have heq : (originalSeries split.embedding (pairedSeries split.base) ∪ twisted.series) ∪
      originalSeries split.embedding (singleSeries split.base) = split.series ∪ twisted.series := by
    rw [← hunion]
    ext chi
    simp only [Set.mem_union]
    tauto
  letI : Finite (originalSeries split.embedding (pairedSeries split.base)) :=
    Nat.finite_of_card_ne_zero (by omega)
  letI : Finite twisted.series := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨htotal,heq,?_,hs⟩
  calc
    Nat.card (originalSeries split.embedding (pairedSeries split.base) ∪ twisted.series : Set (Irr N)) =
        Nat.card ((originalSeries split.embedding (pairedSeries split.base)) ⊕ twisted.series) :=
      Nat.card_congr (Equiv.Set.union hpt)
    _ = Nat.card (originalSeries split.embedding (pairedSeries split.base)) + Nat.card twisted.series :=
      Nat.card_sum
    _ = 80 := by omega

end Feit.E7D4OriginalBranchCensusR46
