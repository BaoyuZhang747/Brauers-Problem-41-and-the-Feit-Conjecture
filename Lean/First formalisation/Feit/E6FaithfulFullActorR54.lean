import Feit.E6FaithfulOddLowerR54
import Feit.B3PairedStabilizerR44
import Feit.CyclicAutomorphismRepresentationR14

/-! The original faithful E6 full-actor attachment. The structural normal
form describes the POINTWISE CENTRE kernel with three diagonal cosets; it
does not assert a character stabilizer. Faithfulness forces every stabilizer
element into that kernel. Distinctness of the actual three diagonal
constituents excludes its two nontrivial cosets. The constructed matched
pair itself supplies field-generator invariance, and all its matrices and
its lower subgroup are preserved. Actual E6 normal-form/orbit population
remains an original internal obligation, not published background. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulFullActorR54
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {N : Type*} [Group N] [Fintype N]
  (phi delta : MulAut N) (rho : OrdinaryIrreducibleCharacter N)

/-- Structural kernel normal form only. In particular the central-inverting
outer cosets are not assumed to belong to the selected character actor. -/
def CenterKernelNormalForm : Prop :=
  ∀ alpha : MulAut N, (∀ z : Subgroup.center N, alpha (z : N) = z) →
    ∃ n : N, ∃ q : Subgroup.zpowers phi, ∃ j : Fin 3,
      alpha = (MulAut.conj n * q.val) * delta ^ (j : ℕ)

theorem stabilizer_eq_action_range
    (hform : CenterKernelNormalForm phi delta)
    (hfaithful : Function.Injective rho.centralCharacter)
    (hfield : ∀ x, rho.character (phi x) = rho.character x)
    (hdiagonal : ∀ j : Fin 3, j ≠ 0 →
      ¬ ∀ x, rho.character ((delta ^ (j : ℕ)) x) = rho.character x) :
    characterStabilizer (Irr.ofOrdinary rho) =
      (CyclicLiftSourceTransportR14.action phi).range := by
  apply le_antisymm
  · intro alpha halpha
    have hcenter := E6FaithfulOddLowerR54.center_fixed alpha rho hfaithful halpha
    obtain ⟨n,q,j,heq⟩ := hform alpha hcenter
    have hj : j = 0 := by
      by_contra hj
      apply hdiagonal j hj
      intro x
      change (Irr.ofOrdinary rho) ((delta ^ (j : ℕ)) x) = (Irr.ofOrdinary rho) x
      have ha := halpha x
      rw [heq] at ha
      simpa only [MulAut.mul_apply, MulAut.conj_apply, Irr.apply_conj,
        character_zpowers_invariant phi (Irr.ofOrdinary rho) hfield] using ha
    subst j
    refine ⟨⟨n,q⟩,?_⟩
    rw [heq, Fin.val_zero, pow_zero, mul_one]
    apply MulEquiv.ext
    intro x
    exact CyclicLiftSourceTransportR14.action_apply phi ⟨n,q⟩ x
  · rintro _ ⟨a,rfl⟩ x
    rw [CyclicLiftSourceTransportR14.action_apply, Irr.apply_conj,
      character_zpowers_invariant phi (Irr.ofOrdinary rho) hfield]

theorem full_action_image
    (hform : CenterKernelNormalForm phi delta)
    (hfaithful : Function.Injective rho.centralCharacter)
    (hfield : ∀ x, rho.character (phi x) = rho.character x)
    (hdiagonal : ∀ j : Fin 3, j ≠ 0 →
      ¬ ∀ x, rho.character ((delta ^ (j : ℕ)) x) = rho.character x) :
    (conjugationImage (normal phi)).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom =
        characterStabilizer (Irr.ofOrdinary rho) := by
  rw [← MonoidHom.range_comp]
  exact (stabilizer_eq_action_range phi delta rho hform hfaithful hfield hdiagonal).symm

/-- Invariance is derived from the SAME existing pair and its literal
ambient conjugation, without a second character or extension selection. -/
theorem pair_field_invariant {H : Subgroup (Ambient phi)}
    (P : CyclotomicMatchedPairData (normal phi) H
      (rho.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage (normal phi))) :
    ∀ n, rho.character (phi n) = rho.character n := by
  intro n
  let a := generatorElement phi
  have he : ((P.action a : MulAut (normal phi)) (normalEquiv phi n)) =
      conjugationAction (normal phi) a (normalEquiv phi n) :=
    Subtype.ext (P.action_conjugation a (normalEquiv phi n))
  have ht := P.theta_invariant (P.action a) (normalEquiv phi n)
  rw [he] at ht
  change rho.character ((normalEquiv phi).symm
    (conjugationAction (normal phi) a (normalEquiv phi n))) = rho.character n at ht
  rw [normalEquiv_conjugation] at ht
  simpa only [a, generatorElement, generatorAut, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, one_mul, inv_one, mul_one] using ht

/-- Only the actor identification is attached; the literal subgroup and
coefficient representations from the original EF4 or EF5/6 pair remain. -/
def preserve_pair
    (hform : CenterKernelNormalForm phi delta)
    (hfaithful : Function.Injective rho.centralCharacter)
    (hdiagonal : ∀ j : Fin 3, j ≠ 0 →
      ¬ ∀ x, rho.character ((delta ^ (j : ℕ)) x) = rho.character x)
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
  action_image := full_action_image phi delta rho hform hfaithful
    (pair_field_invariant phi rho P) hdiagonal }

variable (hform : CenterKernelNormalForm phi delta)
  (hfaithful : Function.Injective rho.centralCharacter)
  (hdiagonal : ∀ j : Fin 3, j ≠ 0 →
    ¬ ∀ x, rho.character ((delta ^ (j : ℕ)) x) = rho.character x)
  {H : Subgroup (Ambient phi)}
  (P : CyclotomicMatchedPairData (normal phi) H
    (rho.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage (normal phi)))

@[simp] theorem preserve_pair_upper :
    (preserve_pair phi delta rho hform hfaithful hdiagonal P).pair.upper = P.upper := rfl

@[simp] theorem preserve_pair_lower :
    (preserve_pair phi delta rho hform hfaithful hdiagonal P).pair.lower = P.lower := rfl

@[simp] theorem preserve_pair_field :
    (preserve_pair phi delta rho hform hfaithful hdiagonal P).pair.alpha.field =
      P.alpha.field := rfl

end Feit.E6FaithfulFullActorR54
