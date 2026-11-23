import Feit.FiniteRepresentationHermitianFormR25
import Feit.CyclicLiftSourceTransportR14

/-! The SAME chosen finite H0 extension supplies one positive Hermitian form.
Its literal source unit and inverse-pullback operator preserve this form.
The rho-averaged form and arbitrary wall intertwiners are not identified with it. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CyclicLiftSourceHermitianR25
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open FiniteFunctionHermitianAverageR25 FiniteRepresentationHermitianFormR25

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (L : Subgroup S) (n : S)

local instance carrierFintype : Fintype (carrier phi L n) := Fintype.ofFinite _

variable {d : ℕ} (Xi : Representation ℂ (carrier phi L n) (Fin d → ℂ))

def sourceForm (v w : Fin d → ℂ) : ℂ := form Xi v w

def sourcePair (f g : S → Fin d → ℂ) : ℂ := finitePair (fun a => Xi a) f g

theorem sourceForm_conjugate (v w : Fin d → ℂ) :
    starRingEnd ℂ (sourceForm phi L n Xi v w) = sourceForm phi L n Xi w v :=
  form_conjugate Xi v w

theorem sourceForm_diagonal (v : Fin d → ℂ) :
    sourceForm phi L n Xi v v = (energy Xi v : ℂ) := form_diagonal Xi v

theorem sourceForm_pos (v : Fin d → ℂ) (hv : v ≠ 0) :
    0 < (sourceForm phi L n Xi v v).re := by
  rw [sourceForm_diagonal]
  exact energy_pos Xi v hv

theorem sourceForm_invariant (a : carrier phi L n) (v w : Fin d → ℂ) :
    sourceForm phi L n Xi (Xi a v) (Xi a w) = sourceForm phi L n Xi v w :=
  form_invariant Xi a v w

theorem sourceUnit_invariant (v w : Fin d → ℂ) :
    sourceForm phi L n Xi ((sourceUnit phi L n Xi).val v)
        ((sourceUnit phi L n Xi).val w) = sourceForm phi L n Xi v w :=
  sourceForm_invariant phi L n Xi (generator phi L n) v w

theorem raw_isometry (f g : S → Fin d → ℂ) :
    sourcePair phi L n Xi (raw phi L n Xi f) (raw phi L n Xi g) =
      sourcePair phi L n Xi f g := by
  change (∑ x : S, sourceForm phi L n Xi (raw phi L n Xi f x)
    (raw phi L n Xi g x)) = ∑ x : S, sourceForm phi L n Xi (f x) (g x)
  calc
    _ = ∑ x : S, sourceForm phi L n Xi
        (f ((MulAut.conj n * phi).symm x)) (g ((MulAut.conj n * phi).symm x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [raw_apply, raw_apply, sourceUnit_invariant]
    _ = _ := by
      apply Fintype.sum_equiv (MulAut.conj n * phi).symm.toEquiv
      intro x
      rfl

variable (rho : Representation ℂ L (Fin d → ℂ))
  (hext : ∀ l : L, Xi (lowerHom phi L n l) = rho l)

include hext in
theorem restriction_eq : Xi.comp (lowerHom phi L n) = rho := by
  apply MonoidHom.ext
  intro l
  exact hext l

include hext in
theorem lower_invariant (l : L) (v w : Fin d → ℂ) :
    sourceForm phi L n Xi (rho l v) (rho l w) = sourceForm phi L n Xi v w := by
  rw [← hext l]
  exact sourceForm_invariant phi L n Xi (lowerHom phi L n l) v w

include hext in
theorem lower_comp_invariant {H : Type*} [Monoid H] (j : H →* L)
    (a : H) (v w : Fin d → ℂ) :
    sourceForm phi L n Xi ((rho.comp j) a v) ((rho.comp j) a w) =
      sourceForm phi L n Xi v w :=
  lower_invariant phi L n Xi rho hext (j a) v w

end Feit.CyclicLiftSourceHermitianR25
