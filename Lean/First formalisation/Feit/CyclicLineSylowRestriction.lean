import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Sylow

/-!
# Prime-order lines on subgroups containing a Sylow subgroup

The finite-group step in `two_prime_extensions.tex`, lines 80--85:
an actual line of order r stays nontrivial, and retains order r, on any
subgroup containing a Sylow r-subgroup. The proof works for every finite
group, so it also applies to the manuscript's cyclic quotient. No action
on characters, freeness, or orbit-length hypothesis is assumed here.
-/

namespace Feit.CyclicLineSylowRestriction

variable {E C : Type*} [Group E] [CommGroup C]

/-- The order of an actual line divides the index of its actual kernel. -/
theorem orderOf_dvd_kernel_index (ν : E →* C) :
    orderOf ν ∣ ν.ker.index := by
  apply orderOf_dvd_of_pow_eq_one
  apply MonoidHom.ext
  intro x
  have hx : ν (x ^ ν.ker.index) = 1 := ν.ker.pow_index_mem x
  simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, map_pow] using hx

/-- A prime-order line is nontrivial on any subgroup containing a Sylow
subgroup for that prime. Neither the ambient group nor H needs to be cyclic
or normal. -/
theorem restriction_ne_one [Finite E] {r : ℕ} [Fact r.Prime]
    (ν : E →* C) (hν : orderOf ν = r)
    (P : Sylow r E) (H : Subgroup E) (hPH : (P : Subgroup E) ≤ H) :
    ν.comp H.subtype ≠ 1 := by
  intro htrivial
  have hH : H ≤ ν.ker := by
    intro x hx
    exact DFunLike.congr_fun htrivial ⟨x, hx⟩
  have hdiv : r ∣ ν.ker.index := hν ▸ orderOf_dvd_kernel_index ν
  exact P.not_dvd_index (hdiv.trans (Subgroup.index_dvd_of_le (hPH.trans hH)))

/-- The restricted line has precisely the original prime order. -/
theorem restriction_orderOf [Finite E] {r : ℕ} [Fact r.Prime]
    (ν : E →* C) (hν : orderOf ν = r)
    (P : Sylow r E) (H : Subgroup E) (hPH : (P : Subgroup E) ≤ H) :
    orderOf (ν.comp H.subtype) = r := by
  have hpow : (ν.comp H.subtype) ^ r = 1 := by
    apply MonoidHom.ext
    intro x
    have hx := DFunLike.congr_fun (pow_orderOf_eq_one ν) (x : E)
    simpa only [hν, MonoidHom.pow_apply, MonoidHom.one_apply,
      MonoidHom.comp_apply, Subgroup.coe_subtype] using hx
  rcases (Nat.dvd_prime (Fact.out : r.Prime)).mp
      (orderOf_dvd_of_pow_eq_one hpow) with horder | horder
  · exact False.elim (restriction_ne_one ν hν P H hPH (orderOf_eq_one_iff.mp horder))
  · exact horder

/-- In particular there is an actual element of H detected by the line. -/
theorem exists_restriction_ne_one [Finite E] {r : ℕ} [Fact r.Prime]
    (ν : E →* C) (hν : orderOf ν = r)
    (P : Sylow r E) (H : Subgroup E) (hPH : (P : Subgroup E) ≤ H) :
    ∃ x : H, ν x ≠ 1 := by
  by_contra! h
  apply restriction_ne_one ν hν P H hPH
  exact MonoidHom.ext h

end Feit.CyclicLineSylowRestriction
