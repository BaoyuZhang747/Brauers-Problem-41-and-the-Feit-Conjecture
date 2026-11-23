import Feit.IsotypicStabilizerTraceR2
import Feit.OrdinaryVirtualExpansionR2

/-! The original packet assignment in odd_d_equal_cusps.tex334-342.
Apply the literal U/theta projector to the actual ordinary expansion of
rho restricted to N. A character eta occurring once in this SAME projected
representation selects exactly one constituent of rho|N, with both
multiplicities one. The total pairing here is on the projected space, never
on the whole restriction. Actual U/theta, lower-group embedding and the
identification with the manuscript projector remain INTERNAL geometry.
Base-pair population, enriched transport and packet cardinality are separate. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OddDOriginalProjectedPacketR55
open IsotypicStabilizerTraceR2

variable {G N B : Type} [Group G] [Group N] [Group B]
  [Finite G] [Finite N] [Finite B]

local instance (U : Subgroup N) : Fintype U := Fintype.ofFinite U

private def projectedTrace (U : Subgroup N) (theta : Irr U)
    (j : B →* stabilizer U theta) (f : N → ℂ) : B → ℂ :=
  fun b => theta 1 / (Nat.card U : ℂ) *
    ∑ u : U, theta u⁻¹ * f (inclusion U theta (j b) * u)

private theorem projectedTrace_add (U : Subgroup N) (theta : Irr U)
    (j : B →* stabilizer U theta) (f g : N → ℂ) :
    projectedTrace U theta j (f + g) = projectedTrace U theta j f +
      projectedTrace U theta j g := by
  funext b
  simp [projectedTrace, mul_add, Finset.sum_add_distrib]

private theorem projectedTrace_smul (U : Subgroup N) (theta : Irr U)
    (j : B →* stabilizer U theta) (z : ℂ) (f : N → ℂ) :
    projectedTrace U theta j (fun n => z * f n) =
      fun b => z * projectedTrace U theta j f b := by
  funext b
  unfold projectedTrace
  simp_rw [mul_left_comm (theta _) z]
  rw [← Finset.mul_sum]
  ring

private theorem projected_trace_formula {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ N V) (U : Subgroup N) (theta : Irr U)
    (j : B →* stabilizer U theta) :
    Representation.character ((representation R U theta).comp j) =
      projectedTrace U theta j R.character := by
  funext b
  exact character_formula R U theta (j b)

private theorem projected_pairing_sum (U : Subgroup N) (theta : Irr U)
    (j : B →* stabilizer U theta) (eta : Irr B) (v : VirtualCharacter N) :
    characterInnerProduct (eta : B → ℂ)
      (projectedTrace U theta j (VirtualCharacter.character v)) =
      v.sum (fun chi z => (z : ℂ) * characterInnerProduct (eta : B → ℂ)
        (projectedTrace U theta j (chi : N → ℂ))) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [projectedTrace, characterInnerProduct]
  | add v w hv hw =>
    rw [VirtualCharacter.character_add, projectedTrace_add]
    have hadd (f g : B → ℂ) :
        characterInnerProduct (eta : B → ℂ) (f + g) =
          characterInnerProduct (eta : B → ℂ) f +
            characterInnerProduct (eta : B → ℂ) g := by
      simp [characterInnerProduct, add_mul, Finset.sum_add_distrib, mul_add]
    rw [hadd, hv, hw, Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
  | single chi z =>
    rw [VirtualCharacter.character_single, projectedTrace_smul,
      Finsupp.sum_single_index (by simp)]
    unfold characterInnerProduct
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

variable (i : N →* G) (rho : Irr G) (U : Subgroup N) (theta : Irr U)
  (j : B →* stabilizer U theta) (eta : Irr B)

/-- Literal application of the projector formula to the actual ordinary
decomposition. Every weight is an actual nonnegative intertwiner dimension. -/
theorem projected_multiplicity_sum
    (htotal : characterInnerProduct (eta : B → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp i) U theta).comp j)) = 1) :
    (OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)).sum
      (fun chi z => z * (Module.finrank ℂ (Representation.IntertwiningMap
        eta.realization.representation
        ((representation chi.realization.representation U theta).comp j)) : ℤ)) = 1 := by
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  have hs := projected_pairing_sum U theta j eta v
  rw [OrdinaryVirtualExpansionR2.character_values, ← projected_trace_formula, htotal] at hs
  have hp (chi : Irr N) : characterInnerProduct (eta : B → ℂ)
      (projectedTrace U theta j (chi : N → ℂ)) =
      (Module.finrank ℂ (Representation.IntertwiningMap eta.realization.representation
        ((representation chi.realization.representation U theta).comp j)) : ℂ) := by
    have ht := projected_trace_formula chi.realization.representation U theta j
    have hc := congrArg (projectedTrace U theta j) chi.realization_character
    have hp := characterInnerProduct_eq_finrank eta.realization.representation
      ((representation chi.realization.representation U theta).comp j)
    exact (congrArg₂ characterInnerProduct eta.realization_character
      (ht.trans hc)).symm.trans hp
  simp_rw [hp] at hs
  change (∑ chi ∈ v.support, v chi * (Module.finrank ℂ
    (Representation.IntertwiningMap eta.realization.representation
      ((representation chi.realization.representation U theta).comp j)) : ℤ)) = 1
  exact_mod_cast hs.symm

/-- An actual eta of weight one on the SAME projector determines the unique
ordinary packet constituent. Neither a chosen constituent nor uniqueness is
assumed; the two multiplicities are also derived. -/
theorem exists_unique_projected_packet
    (htotal : characterInnerProduct (eta : B → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp i) U theta).comp j)) = 1) :
    ∃ chi : Irr N,
      characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ i) = 1 ∧
      characterInnerProduct (eta : B → ℂ)
        (Representation.character
          ((representation chi.realization.representation U theta).comp j)) = 1 ∧
      ∀ psi : Irr N, Irr.LiesAbove i psi rho →
        characterInnerProduct (eta : B → ℂ)
          (Representation.character
            ((representation psi.realization.representation U theta).comp j)) ≠ 0 →
        psi = chi := by
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  let m (xi : Irr N) : ℤ := Module.finrank ℂ (Representation.IntertwiningMap
    eta.realization.representation
    ((representation xi.realization.representation U theta).comp j))
  have hv (xi : Irr N) : 0 ≤ v xi := OrdinaryVirtualExpansionR2.coefficient_nonnegative _ xi
  have hm (xi : Irr N) : 0 ≤ m xi := Int.natCast_nonneg _
  have hs := projected_multiplicity_sum i rho U theta j eta htotal
  change ∑ xi ∈ v.support, v xi * m xi = 1 at hs
  have hvpair (xi : Irr N) : (v xi : ℂ) =
      characterInnerProduct (xi : N → ℂ) ((rho : G → ℂ) ∘ i) := by
    have h := OrdinaryVirtualExpansionR2.coefficient_pairing
      (rho.realization.representation.comp i) xi
    change (v xi : ℂ) = characterInnerProduct (xi : N → ℂ)
      (rho.realization.character ∘ i) at h
    rwa [Irr.realization_character] at h
  have hmpair (xi : Irr N) : (m xi : ℂ) =
      characterInnerProduct (eta : B → ℂ)
        (Representation.character
          ((representation xi.realization.representation U theta).comp j)) := by
    have hp := characterInnerProduct_eq_finrank eta.realization.representation
      ((representation xi.realization.representation U theta).comp j)
    have he := congrArg (fun f : B → ℂ => characterInnerProduct f
      (Representation.character
        ((representation xi.realization.representation U theta).comp j)))
      eta.realization_character
    simpa only [m, Int.cast_natCast] using (he.symm.trans hp).symm
  obtain ⟨chi, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ xi ∈ v.support, v xi * m xi) ≠ 0 by rw [hs]; exact one_ne_zero)
  have hbound : v chi * m chi ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun xi _ => mul_nonneg (hv xi) (hm xi)) hc
  have hvpos : 1 ≤ v chi := by
    have hn := (mul_ne_zero_iff.mp hne).1
    have hz := hv chi
    omega
  have hmpos : 1 ≤ m chi := by
    have hn := (mul_ne_zero_iff.mp hne).2
    have hz := hm chi
    omega
  have hvone : v chi = 1 := by nlinarith
  have hmone : m chi = 1 := by nlinarith
  refine ⟨chi, ?_, ?_, ?_⟩
  · rw [← hvpair, hvone, Int.cast_one]
  · rw [← hmpair, hmone, Int.cast_one]
  · intro psi hpsi heta
    have hpv : v psi ≠ 0 := by
      intro hz
      apply hpsi
      rw [← hvpair, hz, Int.cast_zero]
    have hpm : m psi ≠ 0 := by
      intro hz
      apply heta
      rw [← hmpair, hz, Int.cast_zero]
    have hp : 1 ≤ v psi * m psi := by
      have hpv0 := hv psi
      have hpm0 := hm psi
      have ha : 1 ≤ v psi := by omega
      have hb : 1 ≤ m psi := by omega
      nlinarith
    by_contra hneq
    have hsub : ({chi, psi} : Finset (Irr N)) ⊆ v.support := by
      intro xi hxi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
      rcases hxi with rfl | rfl
      · exact hc
      · exact Finsupp.mem_support_iff.mpr hpv
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun xi _ _ => mul_nonneg (hv xi) (hm xi))
    have hpair : ∑ xi ∈ ({chi, psi} : Finset (Irr N)), v xi * m xi =
        v chi * m chi + v psi * m psi := by simp [Ne.symm hneq]
    rw [hpair, hs, hvone, hmone] at hsum
    omega

end Feit.OddDOriginalProjectedPacketR55
