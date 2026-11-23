import Feit.CyclicRestrictionCountsR4

/-! Literal value expansion of a cyclic restriction as the sum of its actual
distinct constituents. Multiplicity freedom is proved upstream, and no packet
enumeration or decomposition is a hypothesis. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryCyclicPacketSumR6

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (rho : Irr G)

abbrev Packet := {chi : Irr N // Irr.LiesAbove N.subtype chi rho}

instance : Fintype (Packet N rho) := Fintype.ofFinite _

theorem restriction_value (n : N) : rho n = ∑ chi : Packet N rho, chi.val n := by
  classical
  let : Fintype (Irr N) := Fintype.ofFinite _
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp N.subtype)
  have hc (chi : Irr N) : (v chi : ℂ) =
      if Irr.LiesAbove N.subtype chi rho then 1 else 0 := by
    have h := OrdinaryVirtualExpansionR2.coefficient_pairing
      (rho.realization.representation.comp N.subtype) chi
    change (v chi : ℂ) = characterInnerProduct (chi : N → ℂ)
      (rho.realization.character ∘ N.subtype) at h
    rw [Irr.realization_character] at h
    rw [h]
    by_cases ha : Irr.LiesAbove N.subtype chi rho
    · rw [if_pos ha]
      exact CyclicOrdinaryRestrictionR3.pairing_eq_one N rho chi ha
    · rw [if_neg ha]
      exact not_ne_iff.mp ha
  have hv : VirtualCharacter.character v n = rho n := by
    have h := congrFun (OrdinaryVirtualExpansionR2.character_values
      (rho.realization.representation.comp N.subtype)) n
    exact h.trans (congrFun rho.realization_character n)
  rw [← hv]
  change v.sum (fun chi z => (z : ℂ) * chi n) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp_rw [hc]
  have hs := Finset.sum_subtype
    (p := fun chi : Irr N => Irr.LiesAbove N.subtype chi rho)
    (F := (inferInstance : Fintype (Packet N rho)))
    (Finset.univ.filter (fun chi : Irr N => Irr.LiesAbove N.subtype chi rho))
    (fun chi => by simp) (fun chi => chi n)
  simpa only [Finset.sum_filter, ite_mul, one_mul, zero_mul] using hs

theorem restriction_eq_sum :
    (rho : G → ℂ) ∘ N.subtype = fun n => ∑ chi : Packet N rho, chi.val n := by
  funext n
  exact restriction_value N rho n

end Feit.OrdinaryCyclicPacketSumR6
