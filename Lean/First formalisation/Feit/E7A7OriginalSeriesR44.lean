import Feit.E7A7OriginalSelfTwistsR44
import Feit.E7A7PartitionCensusR44
import Feit.CyclicRestrictionPacketsR5

/-! Original A7 family exhaustion in either rational form. The same scalar
map bounds a cross-label quotient twist by ±1. Both lines fix each original
label, so distinct Jordan labels have disjoint actual restriction packets.
Each packet has two constituents by the original selftwist calculation.
Only occurrence and exhaustion of the actual downstairs series are supplied
by the precise regular-embedding/Jordan source. The 22×2 bijection and count44
are derived; no downstairs label bijection or disjointness is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalSeriesR44
open B3OriginalJordanTwistR44 EndomorphismFixedPeriodR11
open E7A7OriginalSelfTwistsR44 PartitionJordanStringsR3

variable {K D U W : Type*} {H : Type}
  [Field K] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal] [IsCyclic (H ⧸ M)]
  (J : JordanSource (U := U) (W := W) (I := PartitionOf 8) iota sigma F s M)
  (hJ : Function.Injective (J.character s))
  (hminus : sigma (-1) = -1)
  (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
  (hline : ∀ c : fixed sigma.toMonoidHom 1,
    J.quotientLine c.val c.property = lineEquiv c)
  (norm : D →* Kˣ) (hnorm : ∀ c : Kˣ, norm (iota c) = c ^ 2)
  (hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : PartitionOf 8,
    (J.character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s j → ∃ g : D, g * (iota c.val * s) * g⁻¹ = s)
  (n0 : D) (hn0 : F n0 = n0) (hswap : n0 * s * n0⁻¹ = iota (-1) * s)

include hJ hminus hline hnorm hclass hn0 hswap in
theorem quotient_twist_same_label (i j : PartitionOf 8) (ell : H ⧸ M →* ℂˣ)
    (he : J.character s j = (J.character s i).twist (ell.comp (QuotientGroup.mk' M))) :
    i = j := by
  let c := lineEquiv.symm ell
  have hc : (J.character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s j := by simpa only [c, lineEquiv.apply_symm_apply] using he.symm
  obtain ⟨g, hg⟩ := hclass c i j hc
  have hs := scalar_square_of_conjugacy iota s norm hnorm c.val g hg
  have hv : (c.val : K) ^ 2 = 1 := congrArg Units.val hs
  have hchoices : c = 1 ∨ c = minus sigma hminus := by
    rcases sq_eq_one_iff.mp hv with h | h
    · exact Or.inl (Subtype.ext (Units.ext h))
    · exact Or.inr (Subtype.ext (Units.ext h))
  have hself := (self_twist_iff iota sigma F s M J i hminus lineEquiv hline
    norm hnorm (fun c hc => hclass c i i hc) n0 hn0 hswap c).mpr hchoices
  have heq : J.character s i = J.character s j := hself.symm.trans hc
  exact hJ heq

include hJ hminus hline hnorm hclass hn0 hswap in
theorem packets_disjoint (i j : PartitionOf 8) (hne : i ≠ j) :
    Disjoint {rho : Irr M | Irr.LiesAbove M.subtype rho (J.character s i)}
      {rho : Irr M | Irr.LiesAbove M.subtype rho (J.character s j)} := by
  apply Set.disjoint_left.mpr
  intro rho hi hj
  have hp : {tau : Irr M | Irr.LiesAbove M.subtype tau (J.character s i)} =
      {tau : Irr M | Irr.LiesAbove M.subtype tau (J.character s j)} :=
    (OrdinaryCliffordOrbitR3.constituents_eq_orbit M (J.character s i) rho hi).trans
      (OrdinaryCliffordOrbitR3.constituents_eq_orbit M (J.character s j) rho hj).symm
  obtain ⟨ell, he⟩ :=
    (CyclicRestrictionPacketsR5.packets_eq_iff_quotient_twist M
      (J.character s i) (J.character s j)).mp hp
  exact hne (quotient_twist_same_label iota sigma F s M J hJ hminus lineEquiv hline
    norm hnorm hclass n0 hn0 hswap i j ell he)

include hJ hminus hline hnorm hclass hn0 hswap in
/-- Derive the actual 44-character census and literal constituent-label map
from occurrence/exhaustion, rather than assuming a downstairs bijection. -/
theorem original_series (hodd : (-1 : K) ≠ 1) (EN : Set (Irr M))
    (hocc : ∀ i rho, Irr.LiesAbove M.subtype rho (J.character s i) → rho ∈ EN)
    (hcover : ∀ rho ∈ EN, ∃ i, Irr.LiesAbove M.subtype rho (J.character s i)) :
    Nat.card EN = 44 ∧ ∃ labels : (PartitionOf 8 × Fin 2) ≃ EN,
      ∀ ij, Irr.LiesAbove M.subtype (labels ij).val (J.character s ij.1) := by
  classical
  let Packet (i : PartitionOf 8) := {rho : Irr M // Irr.LiesAbove M.subtype rho (J.character s i)}
  have hcard (i : PartitionOf 8) : Nat.card (Packet i) = 2 :=
    original_constituents_card iota sigma F s M J i hminus lineEquiv hline
      norm hnorm (fun c hc => hclass c i i hc) n0 hn0 hswap hodd
  letI (i : PartitionOf 8) : Finite (Packet i) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  letI (i : PartitionOf 8) : Fintype (Packet i) := Fintype.ofFinite (Packet i)
  let pair (i : PartitionOf 8) : Fin 2 ≃ Packet i :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard i)).symm
  let f : (Σ i, Packet i) → EN := fun x => ⟨x.2.val, hocc x.1 x.2.val x.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, rho⟩ ⟨j, tau⟩ he
      have hv : rho.val = tau.val := congrArg Subtype.val he
      have hij : i = j := by
        by_contra hne
        have hd := packets_disjoint iota sigma F s M J hJ hminus lineEquiv hline
          norm hnorm hclass n0 hn0 hswap i j hne
        exact Set.disjoint_left.mp hd rho.property (hv.symm ▸ tau.property)
      subst j
      have hr : rho = tau := Subtype.ext hv
      subst tau
      rfl
    · intro rho
      obtain ⟨i, hi⟩ := hcover rho.val rho.property
      exact ⟨⟨i, ⟨rho.val, hi⟩⟩, Subtype.ext rfl⟩
  let labelToPacket : (PartitionOf 8 × Fin 2) ≃ (Σ i, Packet i) := {
    toFun := fun x => ⟨x.1, pair x.1 x.2⟩
    invFun := fun x => (x.1, (pair x.1).symm x.2)
    left_inv := by rintro ⟨i, j⟩; simp only [Equiv.symm_apply_apply]
    right_inv := by rintro ⟨i, rho⟩; simp only [Equiv.apply_symm_apply] }
  let labels := labelToPacket.trans (Equiv.ofBijective f hf)
  refine ⟨E7A7PartitionCensusR44.original_series_card EN labels, labels, ?_⟩
  intro ij
  exact (pair ij.1 ij.2).property

end Feit.E7A7OriginalSeriesR44
