import Feit.B3OriginalJordanTwistR44
import Feit.B3PerfectQuotientActionsR44
import Feit.E7DiagonalPairFieldActorR44

/-! The ordinary positive-field step for the SAME GSpin diagonal pair.
This is separate from coefficient Galois covariance. The source records the
actual finite field automorphism, its dual rational-torus power convention,
and its action on the same full unipotent family. Published ordinary field
fixation of classical unipotents (GM 4.5.11) fixes that label; the retained
original power geometry and Jordan conjugation/central covariance produce
a quotient twist. Restriction to the literal Spin subgroup kills this line.
The rational-torus/Spin compatibility and exact source applicability remain
original binding obligations; no dual symplectic element is used in Spin. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3OriginalPositiveFieldR44

variable {C D H U W I : Type*} [CommGroup C] [Group D]
  [Group H] [Finite H] [Group U] [Finite U] [Group W]

variable (iota : C →* D) (sigma : MulAut C) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal]
  (J : B3OriginalJordanTwistR44.JordanSource (U := U) (W := W) (I := I)
    iota sigma F s M)

/-- The ordinary field source on the same Jordan family. `powerIndex`
allows the actual dual-action convention; it is not coefficient Galois.
The two unipotent fields are exact canonical transport and the separately
cited ordinary field-fixation theorem for this classical family. -/
structure PositiveFieldSource where
  field : MulAut H
  powerIndex : ℕ
  fieldLabel : Equiv.Perm I
  character_transport : ∀ i x, J.character s i (field x) =
    J.character (s ^ (2 * powerIndex + 1)) (fieldLabel i) x
  unipotentField : MulAut U
  unipotent_transport : ∀ i u, J.unipotent (fieldLabel i) u =
    J.unipotent i (unipotentField u)
  unipotent_fixed : ∀ i u, J.unipotent i (unipotentField u) = J.unipotent i u

variable (P : PositiveFieldSource iota sigma F s M J)

theorem field_label_fixed (i : I) : P.fieldLabel i = i := by
  apply J.unipotent_injective
  apply Irr.ext
  intro u
  exact (P.unipotent_transport i u).trans (P.unipotent_fixed i u)

/-- The field twist follows from the original odd-power rational conjugacy,
not from an assumed pair permutation or field-fixed character. -/
theorem quotient_twist
    (hpower : ∀ m : ℕ, ∃ c : C, sigma c = c ∧
      ∃ g : D, F g = g ∧ g * s ^ (2 * m + 1) * g⁻¹ = iota c * s)
    (i : I) :
    ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
      J.character s i (P.field x) =
        (nu (QuotientGroup.mk' M x) : ℂ) * J.character s i x := by
  obtain ⟨c, hc, g, hg, hp⟩ := hpower P.powerIndex
  have hlabel := field_label_fixed iota sigma F s M J P i
  have hconj := B3OriginalJordanTwistR44.conjugation_label_fixed
    iota sigma F s M J P.powerIndex g hg ⟨c, hc, hp⟩ i
  have hcent := B3OriginalJordanTwistR44.central_label_fixed
    iota sigma F s M J c hc i
  refine ⟨J.quotientLine c hc, ?_⟩
  intro x
  have hchar := congrArg (fun chi : Irr H => chi x)
    (J.conjugation_character (s ^ (2 * P.powerIndex + 1)) g hg i)
  rw [hp, hconj] at hchar
  calc
    J.character s i (P.field x) = J.character (s ^ (2 * P.powerIndex + 1)) i x := by
      rw [P.character_transport, hlabel]
    _ = J.character (iota c * s) i x := hchar.symm
    _ = (J.quotientLine c hc (QuotientGroup.mk' M x) : ℂ) * J.character s i x := by
      simpa only [hcent] using J.central_character c hc i x

theorem restricted_pair_field
    (hpower : ∀ m : ℕ, ∃ c : C, sigma c = c ∧
      ∃ g : D, F g = g ∧ g * s ^ (2 * m + 1) * g⁻¹ = iota c * s)
    (i : I) {N : Type*} [Group N] [Finite N]
    (spin : N ≃* M) (phi delta : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (Theta : Irr H) (hTheta : Theta = J.character s i)
    (hrestriction : ∀ n : M, Theta (n : H) =
      rho.character (spin.symm n) + rho.character (delta (spin.symm n)))
    (hspinField : ∀ n : N, P.field (spin n : H) = (spin (phi n) : H)) :
    ∀ n, rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n) := by
  obtain ⟨nu, hnu⟩ := quotient_twist iota sigma F s M J P hpower i
  intro n
  have hquot : QuotientGroup.mk' M (spin n : H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (spin n).property
  have he := hnu (spin n : H)
  rw [hspinField, hquot, map_one, Units.val_one, one_mul, ← hTheta] at he
  simpa only [hrestriction, spin.symm_apply_apply] using he

/-- Exact simple-quotient diagonal square lifted to the same perfect cover.
No universal-cover or automorphism-surjectivity hypothesis is used. -/
theorem diagonal_square_from_quotient
    {N S : Type*} [Group N] [Group S] [Fintype N] [Fintype S]
    [Group.IsPerfect N] (pi : N →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N) (delta : MulAut N) (deltaS : MulAut S)
    (hlift : ∀ n, pi (delta n) = deltaS (pi n))
    (hsquare : ∃ s : S, deltaS * deltaS = MulAut.conj s) :
    ∃ n : N, delta * delta = MulAut.conj n := by
  obtain ⟨s, hs⟩ := hsquare
  obtain ⟨n, rfl⟩ := hpi s
  refine ⟨n, ?_⟩
  apply CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
  rw [map_mul, B3PerfectQuotientActionsR44.descent_from_square pi hpi hker delta deltaS hlift,
    B3PerfectQuotientActionsR44.descent_conjugation pi hpi hker]
  exact hs

end Feit.B3OriginalPositiveFieldR44
