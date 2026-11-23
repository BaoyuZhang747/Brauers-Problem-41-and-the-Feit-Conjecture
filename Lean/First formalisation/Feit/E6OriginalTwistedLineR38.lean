import Feit.E7DiagonalNormalizedCarrierLineR38

/-! The actual twisted E6 relation is h^f=c*gamma, with gamma^2=1.
The same cyclic extension gives the prescribed gamma value; it is not an input. -/

noncomputable section
namespace Feit.E6OriginalTwistedLineR38
open CyclicNormCarrier

variable {G Q : Type*} [Group G] [Finite G] [Group Q]

/-- The actual outer projection computes the quotient period. -/
theorem period_of_projection (q : G →* Q) (D : Subgroup G) [D.Normal]
    (hker : q.ker = D) (h : G) : period D h = orderOf (q h) := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  change (QuotientGroup.mk' D h) ^ n = 1 ↔ (q h) ^ n = 1
  rw [← map_pow, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    ← MonoidHom.mem_ker, hker]

/-- Squaring the SAME twisted power retains the original c. -/
theorem twice_power (h gamma c : G) (f : ℕ) (hg : gamma ^ 2 = 1)
    (hc : Commute c gamma) (hh : h ^ f = c * gamma) :
    h ^ (2 * f) = c ^ 2 := by
  calc
    h ^ (2 * f) = h ^ (f * 2) := by rw [Nat.mul_comm]
    _ = (h ^ f) ^ 2 := pow_mul h f 2
    _ = c ^ 2 := by rw [hh, hc.mul_pow, hg, mul_one]

/-- The SAME Y includes gamma and has its forced alpha^f/beta(c) value. -/
theorem twisted_line (D C : Subgroup G) [D.Normal] (hCD : C ≤ D)
    (h gamma : G) (f : ℕ) (c : C)
    (hn : h ∈ Subgroup.normalizer (C : Set G))
    (hg : gamma ^ 2 = 1) (hc : Commute (c : G) gamma)
    (hperiod : period D h = 2 * f) (hpower : h ^ f = (c : G) * gamma)
    (beta : C →* ℂˣ) (alpha : ℂˣ)
    (hinv : ∀ x : C, ∀ hx : h * (x : G) * h⁻¹ ∈ C,
      beta ⟨h * (x : G) * h⁻¹, hx⟩ = beta x)
    (halpha : alpha ^ (2 * f) = (beta c) ^ 2) :
    carrier C h ⊓ D = C ∧
      ∃ hgamma : gamma ∈ carrier C h,
      ∃ Y : carrier C h →* ℂˣ,
        (∀ x : C, Y (Subgroup.inclusion (le_carrier C h) x) = beta x) ∧
        Y (generator C h) = alpha ∧
        Y ⟨gamma, hgamma⟩ = alpha ^ f / beta c := by
  have hh2 := twice_power h gamma (c : G) f hg hc hpower
  have hp : h ^ period D h ∈ C := by
    rw [hperiod, hh2]
    exact C.pow_mem c.property 2
  have hcel : (⟨h ^ period D h, hp⟩ : C) = c ^ 2 := by
    apply Subtype.ext
    change h ^ period D h = (c : G) ^ 2
    rw [hperiod, hh2]
  have hv : alpha ^ period D h = beta ⟨h ^ period D h, hp⟩ := by
    rw [hcel, map_pow, hperiod, halpha]
  obtain ⟨hinter, Y, hY, hYh⟩ :=
    E7DiagonalNormalizedCarrierLineR38.exists_line D C h hCD hn hp beta alpha hinv hv
  have hgamma : gamma ∈ carrier C h := by
    apply ((carrier C h).mul_mem_cancel_left (le_carrier C h c.property)).mp
    rw [← hpower]
    exact (carrier C h).pow_mem (generator_mem C h) f
  have he : (generator C h) ^ f =
      Subgroup.inclusion (le_carrier C h) c * ⟨gamma, hgamma⟩ :=
    Subtype.ext hpower
  have hvalue := congrArg Y he
  rw [map_pow, hYh, map_mul, hY] at hvalue
  refine ⟨hinter, hgamma, Y, hY, hYh, ?_⟩
  exact eq_div_iff_mul_eq''.mpr hvalue.symm

end Feit.E6OriginalTwistedLineR38
