import Feit.CyclicAutomorphismCharacters
import Feit.CyclicLiftSourceTransportR14
import Feit.CyclotomicMatchedRealization

/-! The last step of b3:faithful-pair: the actual inner-field ambient induces
the full stabilizer of a diagonally paired character. The group-theoretic
input is the precise inner/field/diagonal normal form, independently of rho.
The character inputs are field invariance and noninvariance under the chosen
diagonal automorphism. No stabilizer equality or matched relation is assumed.
The final transport retains the already constructed lower subgroup and both
coefficient representations. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3PairedStabilizerR44
open CyclicAutomorphismAmbient

variable {N : Type*} [Group N] [Fintype N]
  (phi delta : MulAut N) (chi : Irr N)

/-- The structural normal form has exactly two diagonal cosets. It is a
group statement, not a character stabilizer or extension assertion. -/
def InnerFieldDiagonalNormalForm : Prop :=
  ∀ alpha : MulAut N, ∃ n : N, ∃ q : Subgroup.zpowers phi,
    alpha = MulAut.conj n * q.val ∨ alpha = (MulAut.conj n * q.val) * delta

theorem stabilizer_eq_action_range
    (hform : InnerFieldDiagonalNormalForm phi delta)
    (hfield : ∀ x, chi (phi x) = chi x)
    (hdiagonal : ¬ ∀ x, chi (delta x) = chi x) :
    characterStabilizer chi = (CyclicLiftSourceTransportR14.action phi).range := by
  apply le_antisymm
  · intro alpha halpha
    obtain ⟨n, q, h | h⟩ := hform alpha
    · refine ⟨⟨n, q⟩, ?_⟩
      rw [h]
      apply MulEquiv.ext
      intro x
      exact CyclicLiftSourceTransportR14.action_apply phi ⟨n, q⟩ x
    · exfalso
      apply hdiagonal
      intro x
      have ha := halpha x
      rw [h] at ha
      simpa only [MulAut.mul_apply, MulAut.conj_apply, Irr.apply_conj,
        character_zpowers_invariant phi chi hfield] using ha
  · rintro _ ⟨a, rfl⟩ x
    rw [CyclicLiftSourceTransportR14.action_apply, Irr.apply_conj,
      character_zpowers_invariant phi chi hfield]

theorem full_action_image
    (hform : InnerFieldDiagonalNormalForm phi delta)
    (hfield : ∀ x, chi (phi x) = chi x)
    (hdiagonal : ¬ ∀ x, chi (delta x) = chi x) :
    (conjugationImage (normal phi)).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom = characterStabilizer chi := by
  rw [← MonoidHom.range_comp]
  exact (stabilizer_eq_action_range phi delta chi hform hfield hdiagonal).symm

/-- This is only the final normal-group and action identification of an
already constructed pair; it preserves its literal lower and matrices. -/
def preserve_pair (rho : OrdinaryIrreducibleCharacter N)
    (hform : InnerFieldDiagonalNormalForm phi delta)
    (hfield : ∀ x, rho.character (phi x) = rho.character x)
    (hdiagonal : ¬ ∀ x, rho.character (delta x) = rho.character x)
    {H : Subgroup (Ambient phi)}
    (P : CyclotomicMatchedPairData (normal phi) H
      (rho.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage (normal phi))) :
    CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)) := {
  ambient := Ambient phi
  normal := normal phi
  lower := H
  normalEquiv := (normalEquiv phi).symm
  actionGroup := conjugationImage (normal phi)
  pair := P
  action_image := full_action_image phi delta (Irr.ofOrdinary rho) hform hfield hdiagonal }

@[simp] theorem preserve_pair_field (rho : OrdinaryIrreducibleCharacter N)
    (hform : InnerFieldDiagonalNormalForm phi delta)
    (hfield : ∀ x, rho.character (phi x) = rho.character x)
    (hdiagonal : ¬ ∀ x, rho.character (delta x) = rho.character x)
    {H : Subgroup (Ambient phi)}
    (P : CyclotomicMatchedPairData (normal phi) H
      (rho.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage (normal phi))) :
    (preserve_pair phi delta rho hform hfield hdiagonal P).pair.alpha.field = P.alpha.field := rfl

end Feit.B3PairedStabilizerR44
