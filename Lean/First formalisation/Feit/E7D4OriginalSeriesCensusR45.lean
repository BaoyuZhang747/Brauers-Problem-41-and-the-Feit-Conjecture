import Feit.E7D4OriginalComponentTwistsR45
import Feit.E7D4OriginalLabelActionR45

/-! The actual 58/40-character restriction census, from the original
component-Jordan source and literal occurrence/exhaustion. The split form
has twenty two-character packets and eighteen singleton packets. The
twisted form has twenty two-character packets. The raw source contains no
packet cardinality, downstairs bijection or actual-series count. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.E7D4OriginalSeriesCensusR45
attribute [local instance] Classical.propDecidable
open EndomorphismFixedPeriodR11 E7A7OriginalSelfTwistsR44
open E7D4OriginalLabelActionR45

structure ComponentSource (I : Type) (tau : I → I) where
  K : Type
  D : Type
  H : Type
  [fieldK : Field K]
  [groupD : Group D]
  [groupH : Group H]
  [finiteH : Finite H]
  iota : Kˣ →* D
  sigma : MulAut Kˣ
  F : MulAut D
  s : D
  M : Subgroup H
  [normalM : M.Normal]
  [cyclicQuotient : IsCyclic (H ⧸ M)]
  character : D → I → Irr H
  hJ : Function.Injective (character s)
  hminus : sigma (-1) = -1
  lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ)
  norm : D →* Kˣ
  hnorm : ∀ c : Kˣ, norm (iota c) = c ^ 2
  hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : I,
    (character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      character s j → ∃ g : D, g * (iota c.val * s) * g⁻¹ = s
  nw : D
  hnw : F nw = nw
  hswap : nw * s * nw⁻¹ = iota (-1) * s
  hconjugation : F nw = nw → ∀ i,
    character (nw * s * nw⁻¹) (tau i) = character s i
  hcentral : ∀ i h, character (iota (-1) * s) i h =
    (lineEquiv (minus sigma hminus) (QuotientGroup.mk' M h) : ℂ) * character s i h
  hodd : (-1 : K) ≠ 1
  EN : Set (Irr M)
  hocc : ∀ i rho, Irr.LiesAbove M.subtype rho (character s i) → rho ∈ EN
  hcover : ∀ rho ∈ EN, ∃ i, Irr.LiesAbove M.subtype rho (character s i)

attribute [instance] ComponentSource.fieldK ComponentSource.groupD ComponentSource.groupH
  ComponentSource.finiteH ComponentSource.normalM ComponentSource.cyclicQuotient

namespace ComponentSource
variable {I : Type} {tau : I → I}

def Packet (P : ComponentSource I tau) (i : I) :=
  {rho : Irr P.M // Irr.LiesAbove P.M.subtype rho (P.character P.s i)}

theorem packet_card (P : ComponentSource I tau) (htau : Function.Involutive tau) (i : I) :
    Nat.card (P.Packet i) = if tau i = i then 2 else 1 := by
  exact E7D4OriginalComponentTwistsR45.original_constituents_card
    P.iota P.sigma P.F P.s P.M P.character tau htau P.hJ P.hminus P.lineEquiv
    P.norm P.hnorm P.hclass P.nw P.hnw P.hswap P.hconjugation P.hcentral i P.hodd

theorem packets_eq (P : ComponentSource I tau) (htau : Function.Involutive tau) (i j : I) :
    {rho : Irr P.M | Irr.LiesAbove P.M.subtype rho (P.character P.s i)} =
      {rho : Irr P.M | Irr.LiesAbove P.M.subtype rho (P.character P.s j)} ↔
        j = i ∨ j = tau i := by
  exact E7D4OriginalComponentTwistsR45.original_packets_eq_iff
    P.iota P.sigma P.F P.s P.M P.character tau htau P.hJ P.hminus P.lineEquiv
    P.norm P.hnorm P.hclass P.nw P.hnw P.hswap P.hconjugation P.hcentral i j

/-- Representatives are used only after the original component action has
been proved. The resulting equivalence retains literal constituent values. -/
def seriesEquiv (P : ComponentSource I tau) (htau : Function.Involutive tau)
    {R : Type} (rep : R → I) (index : I → R)
    (hindex : ∀ r, index (rep r) = r) (haction : ∀ i, index (tau i) = index i)
    (hexhaust : ∀ i, i = rep (index i) ∨ i = tau (rep (index i))) :
    (Σ r, P.Packet (rep r)) ≃ P.EN := by
  classical
  let f : (Σ r, P.Packet (rep r)) → P.EN :=
    fun x => ⟨x.2.val, P.hocc (rep x.1) x.2.val x.2.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨r,rho⟩ ⟨t,chi⟩ he
    have hv : rho.val = chi.val := congrArg Subtype.val he
    have hp : {x : Irr P.M | Irr.LiesAbove P.M.subtype x (P.character P.s (rep r))} =
        {x : Irr P.M | Irr.LiesAbove P.M.subtype x (P.character P.s (rep t))} :=
      (OrdinaryCliffordOrbitR3.constituents_eq_orbit P.M (P.character P.s (rep r))
        rho.val rho.property).trans
      (OrdinaryCliffordOrbitR3.constituents_eq_orbit P.M (P.character P.s (rep t))
        rho.val (hv.symm ▸ chi.property)).symm
    have hrt : r = t := by
      rcases (P.packets_eq htau (rep r) (rep t)).mp hp with hh | hh
      · exact ((hindex t).symm.trans ((congrArg index hh).trans (hindex r))).symm
      · have hh' := congrArg index hh
        rw [hindex, haction, hindex] at hh'
        exact hh'.symm
    subst t
    have hc : rho = chi := Subtype.ext hv
    subst chi
    rfl
  · intro rho
    obtain ⟨i,hi⟩ := P.hcover rho.val rho.property
    have hp := (P.packets_eq htau (rep (index i)) i).mpr (hexhaust i)
    have hr : Irr.LiesAbove P.M.subtype rho.val (P.character P.s (rep (index i))) := by
      change rho.val ∈ {x : Irr P.M | Irr.LiesAbove P.M.subtype x (P.character P.s (rep (index i)))}
      rw [hp]
      exact hi
    exact ⟨⟨index i, ⟨rho.val, hr⟩⟩, Subtype.ext rfl⟩

end ComponentSource

/-- The split form's 58 ACTUAL characters, not its 56 upper labels. -/
theorem original_split58 (P : ComponentSource SplitLabel component) :
    Nat.card P.EN = 58 ∧
    (∀ i : Fin 10 × Bool, Nat.card (P.Packet (pairedLabel i)) = 2) ∧
    (∀ i : SingleIndex, Nat.card (P.Packet (singleLabel i)) = 1) := by
  classical
  have hp (i : Fin 10 × Bool) : Nat.card (P.Packet (pairedLabel i)) = 2 := by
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
  have hcount : Nat.card (Σ r : PacketIndex, P.Packet (representative r)) = 58 := by
    rw [Nat.card_sigma, Fintype.sum_sum_type]
    change (∑ i : Fin 10 × Bool, Nat.card (P.Packet (pairedLabel i))) +
      (∑ i : SingleIndex, Nat.card (P.Packet (singleLabel i))) = 58
    simp only [hp, hs, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      paired_index_card, single_index_card]
  refine ⟨?_, hp, hs⟩
  exact (Nat.card_congr (P.seriesEquiv component_involutive representative packetIndex
    packetIndex_representative packetIndex_component representative_exhausts)).symm.trans hcount

/-- The twisted form's twenty fixed labels each have two constituents. -/
theorem original_twisted40 (P : ComponentSource TwistedLabel id) :
    Nat.card P.EN = 40 ∧ ∀ i : TwistedLabel, Nat.card (P.Packet i) = 2 := by
  classical
  have htau : Function.Involutive (id : TwistedLabel → TwistedLabel) := fun _ => rfl
  have hp (i : TwistedLabel) : Nat.card (P.Packet i) = 2 := by
    rw [P.packet_card htau]
    exact if_pos rfl
  letI (i : TwistedLabel) : Finite (P.Packet i) :=
    Nat.finite_of_card_ne_zero (by rw [hp]; decide)
  have hcount : Nat.card (Σ i : TwistedLabel, P.Packet i) = 40 := by
    rw [Nat.card_sigma]
    simp only [hp, Finset.sum_const, Finset.card_univ, smul_eq_mul, twisted_label_card]
  refine ⟨?_, hp⟩
  exact (Nat.card_congr (P.seriesEquiv htau id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => Or.inl rfl))).symm.trans hcount

end Feit.E7D4OriginalSeriesCensusR45
