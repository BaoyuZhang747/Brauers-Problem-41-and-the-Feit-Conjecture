import Feit.CoinducedCoefficientTransportR13
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! Powers of the original coefficient/inverse-pullback operator, and its
actual moving source. No period or covariance of a normalized average is an input. -/
noncomputable section
namespace Feit.CoefficientTransportPowerR14
open RadicalSemilinearReturnR13 (transport)
open CoinducedAutomorphismTransportR13 (subgroupEquiv)

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

theorem transport_one :
    transport (1 : MulAut G) (1 : Module.End K V) = 1 := by
  apply LinearMap.ext
  intro f
  funext x
  rfl

theorem transport_mul (a b : MulAut G) (q t : Module.End K V) :
    transport a q * transport b t = transport (a * b) (q * t) := by
  apply LinearMap.ext
  intro f
  funext x
  rfl

theorem transport_pow (a : MulAut G) (q : Module.End K V) (r : ℕ) :
    transport a q ^ r = transport (a ^ r) (q ^ r) := by
  induction r with
  | zero => simpa only [pow_zero] using (transport_one (K := K) (G := G) (V := V)).symm
  | succ r ih => simp only [pow_succ, ih, transport_mul]

theorem coinduced_power (a : MulAut G) (q : Module.End K V) (r : ℕ)
    (P : Subgroup G) (ρ : Representation K P V) (t : P)
    (ha : a ^ r = MulAut.conj (t : G)) (hq : q ^ r = ρ t)
    (f : Representation.coindV P.subtype ρ) :
    (transport a q ^ r) f.val = (Representation.coind P.subtype ρ (t : G) f).val := by
  funext x
  rw [transport_pow, ha, hq]
  change ρ t (f.val ((MulAut.conj (t : G)).symm x)) = f.val (x * (t : G))
  rw [MulAut.conj_symm_apply]
  have hf := f.property t ((t : G)⁻¹ * x * (t : G))
  simpa only [Subgroup.subtype_apply, mul_assoc, mul_inv_cancel_left] using hf.symm

variable (a : MulAut G) (P Q : Subgroup G) (hPQ : P.map a.toMonoidHom = Q)
  (ρ : Representation K P V) (e : V ≃ₗ[K] V)

def movingSource : Representation K Q V :=
  e.conjRingEquiv.toMonoidHom.comp
    (ρ.comp (subgroupEquiv a P Q hPQ).symm.toMonoidHom)

theorem movingSource_covariance (p : P) (v : V) :
    e (ρ p v) = movingSource a P Q hPQ ρ e (subgroupEquiv a P Q hPQ p) (e v) := by
  change e (ρ p v) = e (ρ ((subgroupEquiv a P Q hPQ).symm
    (subgroupEquiv a P Q hPQ p)) (e.symm (e v)))
  rw [MulEquiv.symm_apply_apply, e.symm_apply_apply]

def movingEquiv : Representation.Equiv (Representation.coind P.subtype ρ)
    ((Representation.coind Q.subtype (movingSource a P Q hPQ ρ e)).comp a.toMonoidHom) :=
  CoinducedCoefficientTransportR13.equiv a P Q hPQ ρ (movingSource a P Q hPQ ρ e)
    e (movingSource_covariance a P Q hPQ ρ e)

theorem movingEquiv_apply (f : Representation.coindV P.subtype ρ) (x : G) :
    (movingEquiv a P Q hPQ ρ e f).val x = e (f.val (a.symm x)) := rfl

theorem movingEquiv_right (g : G) (f : Representation.coindV P.subtype ρ) :
    movingEquiv a P Q hPQ ρ e (Representation.coind P.subtype ρ g f) =
      Representation.coind Q.subtype (movingSource a P Q hPQ ρ e) (a g)
        (movingEquiv a P Q hPQ ρ e f) :=
  CoinducedCoefficientTransportR13.map_right a P Q hPQ ρ
    (movingSource a P Q hPQ ρ e) e.toLinearMap (movingSource_covariance a P Q hPQ ρ e) g f

end Feit.CoefficientTransportPowerR14
