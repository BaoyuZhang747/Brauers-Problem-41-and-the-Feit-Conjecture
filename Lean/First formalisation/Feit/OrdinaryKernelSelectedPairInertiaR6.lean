import Feit.OrdinarySelectedPairInertiaR6
import Feit.OrdinaryKernelSelectedConjugationR6

/-! The selected-pair inertia inclusion in an original subgroup H, identified
with a literal determinant kernel. The ambient action is constructed from
actual conjugation and that identification. Original restriction pairings
and the actual representation inertia are transported, not assumed. Total
eta multiplicity one remains an explicit OPEN manuscript obligation. -/

noncomputable section
namespace Feit.OrdinaryKernelSelectedPairInertiaR6
open DeterminantRestrictionCountsR4

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (delta : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : delta.ker = j.range)

/-- Literal ambient conjugation in the original H coordinates. -/
def conjugationHom : G →* MulAut H :=
  (MulAut.congr (kernelEquiv delta j hj hker).symm).toMonoidHom.comp
    (MulAut.conjNormal : G →* MulAut delta.ker)

@[simp] theorem conjugationHom_apply (g : G) :
    conjugationHom delta j hj hker g =
      OrdinaryKernelSelectedConjugationR6.conjugation delta j hj hker g := rfl

theorem conjugation_original (g : G) (x : H) :
    j (conjugationHom delta j hj hker g x) = g * j x * g⁻¹ :=
  OrdinaryKernelSelectedConjugationR6.conjugation_original delta j hj hker g x

/-- Character conjugation commutes with the proved kernel identification. -/
theorem kernelCharacter_automorphism (theta : Irr H) (g : G) :
    kernelCharacter delta j hj hker
      (Irr.automorphism (conjugationHom delta j hj hker g) theta) =
    Irr.automorphism (MulAut.conjNormal g) (kernelCharacter delta j hj hker theta) := by
  ext n
  simp only [kernelCharacter, VirtualFiberProduct.pullbackIrr_apply, Irr.automorphism_apply]
  change theta ((kernelEquiv delta j hj hker).symm
    ((MulAut.conjNormal g).symm ((kernelEquiv delta j hj hker)
      ((kernelEquiv delta j hj hker).symm n)))) =
    theta ((kernelEquiv delta j hj hker).symm ((MulAut.conjNormal g).symm n))
  rw [MulEquiv.apply_symm_apply]

theorem pairing_conjugate (rho : Irr G) (theta : Irr H) (g : G) :
    characterInnerProduct (Irr.automorphism (conjugationHom delta j hj hker g) theta : H → ℂ)
      ((rho : G → ℂ) ∘ j) =
    characterInnerProduct (theta : H → ℂ) ((rho : G → ℂ) ∘ j) := by
  rw [← kernel_pairing delta j hj hker rho,
    kernelCharacter_automorphism, OrdinaryCliffordOrbitR3.pairing_conjugate,
    kernel_pairing]

/-- The original fixed-character equation is the actual kernel inertia. -/
theorem mem_inertia_iff_fixed (theta : Irr H) (g : G) :
    g ∈ inertia delta j hj hker theta ↔
      Irr.automorphism (conjugationHom delta j hj hker g) theta = theta := by
  change g ∈ NormalRepresentationInertia.inertia delta.ker
    (kernelCharacter delta j hj hker theta).realization.representation ↔ _
  rw [← OrdinaryCliffordOrbitR3.stabilizer_eq_inertia delta.ker
    (kernelCharacter delta j hj hker theta)]
  change Irr.automorphism (MulAut.conjNormal g) (kernelCharacter delta j hj hker theta) =
    kernelCharacter delta j hj hker theta ↔ _
  rw [← kernelCharacter_automorphism]
  constructor
  · intro h
    ext x
    have hx := congrArg (fun chi : Irr delta.ker => chi (kernelEquiv delta j hj hker x)) h
    simpa only [kernelCharacter_original] using hx
  · exact congrArg (kernelCharacter delta j hj hker)

variable (U : Subgroup H) (eta : Irr U)

/-- The ambient stabilizer of the literal original-coordinate pair. -/
def ambientPairStabilizer : Subgroup G :=
  (EmbeddedPairAutomorphismsR3.pairStabilizer U eta).comap
    (conjugationHom delta j hj hker)

@[simp] theorem mem_ambientPairStabilizer (g : G) :
    g ∈ ambientPairStabilizer delta j hj hker U eta ↔
      conjugationHom delta j hj hker g ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U eta :=
  Iff.rfl

theorem selected_fixed (rho : Irr G) (theta : Irr H)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : G → ℂ) ∘ j ∘ U.subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho) (heta : Irr.LiesAbove U.subtype eta theta)
    (g : G) (hg : g ∈ ambientPairStabilizer delta j hj hker U eta) :
    Irr.automorphism (conjugationHom delta j hj hker g) theta = theta := by
  apply OrdinarySelectedPacketR6.selected_unique j U.subtype rho eta htotal
    theta (Irr.automorphism (conjugationHom delta j hj hker g) theta) htheta heta
  · change characterInnerProduct (Irr.automorphism (conjugationHom delta j hj hker g) theta : H → ℂ)
      ((rho : G → ℂ) ∘ j) ≠ 0
    rwa [pairing_conjugate]
  · change characterInnerProduct (eta : U → ℂ)
      ((Irr.automorphism (conjugationHom delta j hj hker g) theta : H → ℂ) ∘ U.subtype) ≠ 0
    rwa [OrdinarySelectedPairInertiaR6.pairing_automorphism U eta theta
      (conjugationHom delta j hj hker g) hg]

theorem pairStabilizer_le_inertia (rho : Irr G) (theta : Irr H)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : G → ℂ) ∘ j ∘ U.subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho) (heta : Irr.LiesAbove U.subtype eta theta) :
    ambientPairStabilizer delta j hj hker U eta ≤ inertia delta j hj hker theta := by
  intro g hg
  exact (mem_inertia_iff_fixed delta j hj hker theta g).mpr
    (selected_fixed delta j hj hker U eta rho theta htotal htheta heta g hg)

theorem kernel_sup_pairStabilizer_le_inertia (rho : Irr G) (theta : Irr H)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : G → ℂ) ∘ j ∘ U.subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho) (heta : Irr.LiesAbove U.subtype eta theta) :
    delta.ker ⊔ ambientPairStabilizer delta j hj hker U eta ≤
      inertia delta j hj hker theta :=
  sup_le (NormalRepresentationInertia.normal_le_inertia delta.ker
    (kernelCharacter delta j hj hker theta).realization.representation)
    (pairStabilizer_le_inertia delta j hj hker U eta rho theta htotal htheta heta)

end Feit.OrdinaryKernelSelectedPairInertiaR6
