import Feit.PerfectCentralDefect
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The central involution in the Sylow derived subgroup

This is the group-theoretic transfer step in `twice_odd_degree.tex43–50`.
The actual transfer to the abelianization is evaluated using centrality,
and is trivial because the ambient group is perfect. The source corollary
derives both Sylow membership and the square-one relation from the centre
having order two. No character selection or matched pair is asserted here.
-/

namespace Feit.TwiceOddSylowTransferR2

variable {G : Type*} [Group G] [Group.IsPerfect G]

/-- In a perfect group, a central involution in a subgroup of odd finite
index belongs to that subgroup's actual commutator subgroup. -/
theorem central_involution_mem_commutator (H : Subgroup G) [H.FiniteIndex]
    (hindex : Odd H.index) (z : H) (hcentral : (z : G) ∈ Subgroup.center G)
    (hsquare : z ^ 2 = 1) : z ∈ commutator H := by
  have hkey : ∀ (k : ℕ) (g : G), g⁻¹ * (z : G) ^ k * g ∈ H →
      g⁻¹ * (z : G) ^ k * g = (z : G) ^ k := by
    intro k g _
    have hc := Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hcentral k) g
    rw [mul_assoc, ← hc, inv_mul_cancel_left]
  have htransfer := MonoidHom.transfer_eq_pow (Abelianization.of : H →* Abelianization H)
    (z : G) hkey
  have htrivial := Feit.perfect_hom_to_abelian_eq_one
    (MonoidHom.transfer (Abelianization.of : H →* Abelianization H)) (z : G)
  have hpower : z ^ H.index = z := by
    obtain ⟨k, hk⟩ := hindex
    rw [hk, pow_add, pow_mul, hsquare, one_pow, pow_one, one_mul]
  have hpowerG : (z : G) ^ H.index = (z : G) := congrArg Subtype.val hpower
  have hclass : Abelianization.of z = 1 := by
    rw [htrivial] at htransfer
    have hz : (⟨(z : G) ^ H.index,
        MonoidHom.transfer_eq_pow_aux (z : G) hkey⟩ : H) = z :=
      Subtype.ext hpowerG
    rw [hz] at htransfer
    exact htransfer.symm
  rw [← Abelianization.ker_of H]
  exact hclass

variable [Finite G]

/-- The Sylow index is odd, so the preceding transfer argument applies to
every central involution in an actual Sylow two-subgroup. -/
theorem sylow_central_involution_mem_commutator (P : Sylow 2 G) (z : P)
    (hcentral : (z : G) ∈ Subgroup.center G) (hsquare : z ^ 2 = 1) :
    z ∈ commutator P := by
  apply central_involution_mem_commutator (P : Subgroup G) _ z hcentral hsquare
  exact Nat.not_even_iff_odd.mp (fun h => P.not_dvd_index h.two_dvd)

omit [Group.IsPerfect G] [Finite G] in
/-- A centre of order two lies in every Sylow two-subgroup. -/
theorem center_le_sylow (P : Sylow 2 G) (hcenter : Nat.card (Subgroup.center G) = 2) :
    Subgroup.center G ≤ (P : Subgroup G) := by
  have htwo : IsPGroup 2 (Subgroup.center G) :=
    IsPGroup.of_card (n := 1) (by simpa using hcenter)
  exact htwo.le_sylow_of_normal P

/-- Literal source form: for the prescribed central element of the original
group, both its membership in P and its membership in P' are derived. -/
theorem source_central_mem_sylow_commutator (P : Sylow 2 G)
    (hcenter : Nat.card (Subgroup.center G) = 2) (z : G)
    (hz : z ∈ Subgroup.center G) :
    ∃ hzP : z ∈ (P : Subgroup G), (⟨z, hzP⟩ : P) ∈ commutator P := by
  have hzP := center_le_sylow P hcenter hz
  refine ⟨hzP, sylow_central_involution_mem_commutator P ⟨z, hzP⟩ hz ?_⟩
  have hc : (⟨z, hz⟩ : Subgroup.center G) ^ 2 = 1 := by
    simpa only [hcenter] using (pow_card_eq_one' (x := (⟨z, hz⟩ : Subgroup.center G)))
  have hcG : z ^ 2 = 1 := congrArg (fun x : Subgroup.center G => (x : G)) hc
  exact Subtype.ext hcG

end Feit.TwiceOddSylowTransferR2
