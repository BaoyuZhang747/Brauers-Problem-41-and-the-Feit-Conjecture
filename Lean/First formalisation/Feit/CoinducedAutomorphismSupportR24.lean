import Feit.CoinducedCoefficientTransportR13
import Feit.CarterCoefficientSupportSpaceR16
import Feit.CarterUnitConjugateIntertwinerR16

/-! The prescribed group-automorphism pullback transports literal coinduced
support kernels. Its conjugation preserves a fixed double-coset support
space, with no support-invariance or commutant-centrality premise. -/
noncomputable section
open scoped Classical
namespace Feit.CoinducedAutomorphismSupportR24
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CarterCoefficientSupportR15 CarterCoefficientSupportSpaceR16
open CoinducedAutomorphismTransportR13 (subgroupEquiv subgroupEquiv_val)

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]
  (a : MulAut G) (P : Subgroup G) (hP : P.map a.toMonoidHom = P)
  (rho : Representation K P V) (T : V ≃ₗ[K] V)
  (hT : ∀ (p : P) (v : V), T (rho p v) =
    rho (subgroupEquiv a P P hP p) (T v))

local notation "E" => CoinducedCoefficientTransportR13.equiv a P P hP rho rho T hT
local notation "R" => Representation.coind P.subtype rho
local notation "CP" => Representation.coindV P.subtype rho

theorem supportedUnit_transport (v : V) :
    E (supportedUnit P rho v) = supportedUnit P rho (T v) := by
  apply Subtype.ext
  funext x
  change T ((supportedUnit P rho v).val (a.symm x)) =
    (supportedUnit P rho (T v)).val x
  by_cases hx : x ∈ P
  · obtain ⟨p, hp⟩ := (subgroupEquiv a P P hP).surjective ⟨x, hx⟩
    have hpx : a (p : G) = x := congrArg Subtype.val hp
    have hback : a.symm x = (p : G) := by rw [← hpx, a.symm_apply_apply]
    rw [hback, supportedUnit_apply, dif_pos p.property,
      supportedUnit_apply, dif_pos hx]
    exact (hT p v).trans (congrArg (fun q : P => rho q (T v)) hp)
  · have hback : a.symm x ∉ P := by
      intro hp
      apply hx
      have hm : a (a.symm x) ∈ P.map a.toMonoidHom := ⟨a.symm x, hp, rfl⟩
      simpa only [hP, a.apply_symm_apply] using hm
    rw [supportedUnit_apply, dif_neg hback, supportedUnit_apply, dif_neg hx, map_zero]

theorem supportedUnit_inverse (v : V) :
    (E).symm (supportedUnit P rho v) = supportedUnit P rho (T.symm v) := by
  apply (E).injective
  change (E) ((E).symm (supportedUnit P rho v)) =
    (E) (supportedUnit P rho (T.symm v))
  rw [(E).apply_symm_apply, supportedUnit_transport, T.apply_symm_apply]

def transportUnit : (Module.End K CP)ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (E).toLinearEquiv

theorem transportUnit_covariance (g : G) :
    (transportUnit a P hP rho T hT).val * R g =
      R (a g) * (transportUnit a P hP rho T hT).val := by
  apply LinearMap.ext
  intro f
  exact CoinducedCoefficientTransportR13.map_right a P P hP rho rho
    T.toLinearMap hT g f

def conjugate (A : IntertwiningMap R R) : IntertwiningMap R R :=
  CarterUnitConjugateIntertwinerR16.conjugate R a
    (transportUnit a P hP rho T hT)
    (transportUnit_covariance a P hP rho T hT) A

theorem conjugate_kernel (A : IntertwiningMap R R) (x : G) (v : V) :
    kernel P rho (conjugate a P hP rho T hT A) x v =
      T (kernel P rho A (a.symm x) (T.symm v)) := by
  change T ((A ((E).symm (supportedUnit P rho v))).val (a.symm x)) = _
  rw [supportedUnit_inverse]
  rfl

theorem conjugate_support (n : G) (A : IntertwiningMap R R)
    (hA : A ∈ supportSpace P rho n) :
    conjugate a P hP rho T hT A ∈ supportSpace P rho (a n) := by
  intro v x hx
  rw [conjugate_kernel]
  have hback : ¬ ∃ p : P, ∃ q : P, a.symm x = (p : G) * n * (q : G) := by
    rintro ⟨p, q, hpq⟩
    apply hx
    refine ⟨subgroupEquiv a P P hP p, subgroupEquiv a P P hP q, ?_⟩
    have he := congrArg a hpq
    simpa only [a.apply_symm_apply, map_mul, subgroupEquiv_val] using he
  rw [hA (T.symm v) (a.symm x) hback, map_zero]

theorem conjugate_fixed_support (n : G) (hn : a n = n)
    (A : IntertwiningMap R R) (hA : A ∈ supportSpace P rho n) :
    conjugate a P hP rho T hT A ∈ supportSpace P rho n := by
  simpa only [hn] using conjugate_support a P hP rho T hT n A hA

end Feit.CoinducedAutomorphismSupportR24
