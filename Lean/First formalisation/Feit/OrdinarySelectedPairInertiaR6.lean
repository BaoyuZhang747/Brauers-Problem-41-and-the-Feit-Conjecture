import Feit.OrdinarySelectedPacketR6
import Feit.OrdinaryCliffordOrbitR3
import Feit.EmbeddedPairAutomorphismsR3
import Feit.ComplementFixedOddExtension

/-! An ambient element preserving the literal subgroup-character pair fixes
the actual selected normal constituent. The proof transports the restriction
pairing and applies actual constituent uniqueness. The total eta multiplicity
one premise remains an OPEN manuscript obligation; no theta-fixed conclusion
or inertia containment is supplied as input. -/

noncomputable section
namespace Feit.OrdinarySelectedPairInertiaR6

section Pairing

variable {H : Type} [Group H] [Finite H] (U : Subgroup H) (eta : Irr U)

/-- Literal pair preservation transports eta's actual restriction pairing. -/
theorem pairing_automorphism (theta : Irr H) (a : MulAut H)
    (ha : a ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U eta) :
    characterInnerProduct (eta : U → ℂ)
      ((Irr.automorphism a theta : H → ℂ) ∘ U.subtype) =
    characterInnerProduct (eta : U → ℂ) ((theta : H → ℂ) ∘ U.subtype) := by
  obtain ⟨hU, heta⟩ := (EmbeddedPairAutomorphismsR3.mem_pairStabilizer_iff U eta a).mp ha
  let b : MulAut U := BKNT.restrictedAutomorphism U ⟨a, hU⟩
  have hfixed : (fun u : U => eta (b.symm u)) = (eta : U → ℂ) := by
    funext u
    have h := heta (b.symm u)
    change eta (b (b.symm u)) = eta (b.symm u) at h
    simpa only [MulEquiv.apply_symm_apply] using h.symm
  have htheta : (fun u : U => theta (b.symm u : H)) =
      (Irr.automorphism a theta : H → ℂ) ∘ U.subtype := by
    funext u
    rw [Function.comp_apply, Irr.automorphism_apply]
    rfl
  have hp := VirtualFiberProduct.pairing_comp_equiv b.symm
    (eta : U → ℂ) ((theta : H → ℂ) ∘ U.subtype)
  change characterInnerProduct (fun u : U => eta (b.symm u))
    (fun u : U => theta (b.symm u : H)) = _ at hp
  rwa [hfixed, htheta] at hp

end Pairing

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (U : Subgroup N) (eta : Irr U)

/-- Ambient elements whose literal conjugation preserves U and eta. -/
def ambientPairStabilizer : Subgroup G :=
  (EmbeddedPairAutomorphismsR3.pairStabilizer U eta).comap
    (MulAut.conjNormal : G →* MulAut N)

@[simp] theorem mem_ambientPairStabilizer (g : G) :
    g ∈ ambientPairStabilizer N U eta ↔
      MulAut.conjNormal g ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U eta := Iff.rfl

/-- An actual selected constituent is fixed by every literal pair stabilizer. -/
theorem selected_fixed (rho : Irr G) (theta : Irr N)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : G → ℂ) ∘ N.subtype ∘ U.subtype) = 1)
    (htheta : Irr.LiesAbove N.subtype theta rho)
    (heta : Irr.LiesAbove U.subtype eta theta)
    (g : G) (hg : g ∈ ambientPairStabilizer N U eta) :
    Irr.automorphism (MulAut.conjNormal g) theta = theta := by
  apply OrdinarySelectedPacketR6.selected_unique N.subtype U.subtype rho eta htotal
    theta (Irr.automorphism (MulAut.conjNormal g) theta) htheta heta
  · change characterInnerProduct (Irr.automorphism (MulAut.conjNormal g) theta : N → ℂ)
      ((rho : G → ℂ) ∘ N.subtype) ≠ 0
    rwa [OrdinaryCliffordOrbitR3.pairing_conjugate]
  · change characterInnerProduct (eta : U → ℂ)
      ((Irr.automorphism (MulAut.conjNormal g) theta : N → ℂ) ∘ U.subtype) ≠ 0
    rwa [pairing_automorphism U eta theta (MulAut.conjNormal g) hg]

/-- The pair stabilizer lies in the actual representation inertia subgroup. -/
theorem pairStabilizer_le_inertia (rho : Irr G) (theta : Irr N)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : G → ℂ) ∘ N.subtype ∘ U.subtype) = 1)
    (htheta : Irr.LiesAbove N.subtype theta rho)
    (heta : Irr.LiesAbove U.subtype eta theta) :
    ambientPairStabilizer N U eta ≤
      NormalRepresentationInertia.inertia N theta.realization.representation := by
  rw [← OrdinaryCliffordOrbitR3.stabilizer_eq_inertia N theta]
  intro g hg
  exact selected_fixed N U eta rho theta htotal htheta heta g hg

/-- Inner conjugation together with pair preservation fixes the constituent. -/
theorem normal_sup_pairStabilizer_le_inertia (rho : Irr G) (theta : Irr N)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : G → ℂ) ∘ N.subtype ∘ U.subtype) = 1)
    (htheta : Irr.LiesAbove N.subtype theta rho)
    (heta : Irr.LiesAbove U.subtype eta theta) :
    N ⊔ ambientPairStabilizer N U eta ≤
      NormalRepresentationInertia.inertia N theta.realization.representation :=
  sup_le (NormalRepresentationInertia.normal_le_inertia N theta.realization.representation)
    (pairStabilizer_le_inertia N U eta rho theta htotal htheta heta)

end Feit.OrdinarySelectedPairInertiaR6
