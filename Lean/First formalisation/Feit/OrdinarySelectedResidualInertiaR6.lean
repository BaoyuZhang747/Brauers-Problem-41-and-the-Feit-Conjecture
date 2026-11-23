import Feit.OrdinaryKernelSelectedPairInertiaR6

/-! A geometrically pair-preserving factor in an automorphism fixing the
selected character forces the remaining ambient conjugator into actual
inertia. The pair factor's occurrence in the original restriction packet
is derived from the factorization and literal conjugation invariance.
Original total eta multiplicity one remains OPEN. Neither pair-factor
invariance of theta nor residual inertia membership is supplied. -/

noncomputable section
namespace Feit.OrdinarySelectedResidualInertiaR6
open OrdinaryKernelSelectedPairInertiaR6

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (delta : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : delta.ker = j.range)

/-- The pair factor stays in the actual packet because its conjugate is theta. -/
theorem residual_pairing (rho : Irr G) (theta : Irr H)
    (g : G) (alpha b : MulAut H)
    (hfactor : alpha = conjugationHom delta j hj hker g * b)
    (hfixed : Irr.automorphism alpha theta = theta) :
    characterInnerProduct (Irr.automorphism b theta : H → ℂ) ((rho : G → ℂ) ∘ j) =
      characterInnerProduct (theta : H → ℂ) ((rho : G → ℂ) ∘ j) := by
  rw [← pairing_conjugate delta j hj hker rho (Irr.automorphism b theta) g,
    ← Irr.automorphism_mul, ← hfactor, hfixed]

/-- Selection forces the pair factor to fix theta, and the residual ambient
conjugator to belong to theta's actual representation inertia subgroup. -/
theorem pair_factor_fixed_and_inertia (U : Subgroup H) (eta : Irr U)
    (rho : Irr G) (theta : Irr H)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : G → ℂ) ∘ j ∘ U.subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho) (heta : Irr.LiesAbove U.subtype eta theta)
    (g : G) (alpha b : MulAut H)
    (hfactor : alpha = conjugationHom delta j hj hker g * b)
    (hfixed : Irr.automorphism alpha theta = theta)
    (hb : b ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U eta) :
    Irr.automorphism b theta = theta ∧
      g ∈ DeterminantRestrictionCountsR4.inertia delta j hj hker theta := by
  have hbtheta : Irr.LiesAbove j (Irr.automorphism b theta) rho := by
    change characterInnerProduct (Irr.automorphism b theta : H → ℂ)
      ((rho : G → ℂ) ∘ j) ≠ 0
    rw [residual_pairing delta j hj hker rho theta g alpha b hfactor hfixed]
    exact htheta
  have hbeta : Irr.LiesAbove U.subtype eta (Irr.automorphism b theta) := by
    change characterInnerProduct (eta : U → ℂ)
      ((Irr.automorphism b theta : H → ℂ) ∘ U.subtype) ≠ 0
    rw [OrdinarySelectedPairInertiaR6.pairing_automorphism U eta theta b hb]
    exact heta
  have hbfix : Irr.automorphism b theta = theta :=
    OrdinarySelectedPacketR6.selected_unique j U.subtype rho eta htotal theta
      (Irr.automorphism b theta) htheta heta hbtheta hbeta
  refine ⟨hbfix, (mem_inertia_iff_fixed delta j hj hker theta g).mpr ?_⟩
  rw [hfactor, Irr.automorphism_mul, hbfix] at hfixed
  exact hfixed

end Feit.OrdinarySelectedResidualInertiaR6
