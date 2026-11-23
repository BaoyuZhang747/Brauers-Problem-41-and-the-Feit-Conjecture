import Feit.QuadraticFrobeniusDescentR2
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Bilinear descent along genuine quadratic-Frobenius skew spaces. The
descent leaves the value of the original pairing unchanged after algebraMap.
Concrete matrix pairings supply the injectivity hypotheses in applications. -/

noncomputable section
namespace Feit.QuadraticSkewPairingDescentR2
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [Module F V] [Module F W]
    [IsScalarTower F K V] [IsScalarTower F K W]
    (J : V →ₗ[F] V) (I : W →ₗ[F] W)
    (B : V →ₗ[K] W →ₗ[K] K)
    (hB : ∀ x y, B (J x) (I y) = sigma F K hquad (B x y))

include hB in
theorem skew_value_fixed (x : skewSpace F J) (y : skewSpace F I) :
    sigma F K hquad (B x.val y.val) = B x.val y.val := by
  rw [← hB, x.property, y.property]
  simp

/-- Restrict both domains and descend the already rational values. -/
def pairing : skewSpace F J →ₗ[F] skewSpace F I →ₗ[F] F :=
  LinearMap.restrictScalarsRange₂ (skewSpace F J).subtype (skewSpace F I).subtype
    (Algebra.linearMap F K) (algebraMap F K).injective B
    (fun x y => fixed_mem_range F K hquad _ (skew_value_fixed F K hquad J I B hB x y))

@[simp] theorem algebraMap_pairing (x : skewSpace F J) (y : skewSpace F I) :
    algebraMap F K (pairing F K hquad J I B hB x y) = B x.val y.val := by
  unfold pairing
  exact LinearMap.restrictScalarsRange₂_apply (skewSpace F J).subtype (skewSpace F I).subtype
    (Algebra.linearMap F K) (algebraMap F K).injective B _ x y

variable (hI : Function.Involutive I)
    (hIsemi : ∀ (a : K) (y : W), I (a • y) = sigma F K hquad a • I y)

include hI hIsemi in
theorem eq_zero_of_pairing (hleft : Function.Injective B) (x : skewSpace F J)
    (hx : ∀ y, pairing F K hquad J I B hB x y = 0) : x = 0 := by
  have hker : Submodule.span K (skewSpace F I : Set W) ≤ LinearMap.ker (B x.val) := by
    apply Submodule.span_le.mpr
    intro y hy
    change B x.val y = 0
    have hh := congrArg (algebraMap F K) (hx ⟨y, hy⟩)
    simpa only [algebraMap_pairing, map_zero] using hh
  rw [span_skewSpace F K hquad I hI hIsemi] at hker
  apply Subtype.ext
  apply hleft
  ext y
  have hh : B x.val y = 0 := hker (Submodule.mem_top : y ∈ ⊤)
  simpa only [map_zero, LinearMap.zero_apply, Submodule.coe_zero] using hh

include hI hIsemi in
theorem pairing_injective (hleft : Function.Injective B) :
    Function.Injective (pairing F K hquad J I B hB) := by
  intro x y hxy
  have hz : x - y = 0 := eq_zero_of_pairing F K hquad J I B hB hI hIsemi hleft (x - y) (by
    intro z
    simp only [map_sub, LinearMap.sub_apply, LinearMap.congr_fun hxy z, sub_self])
  exact sub_eq_zero.mp hz

variable (hJ : Function.Involutive J)
    (hJsemi : ∀ (a : K) (x : V), J (a • x) = sigma F K hquad a • J x)

include hI hIsemi hJ hJsemi in
theorem pairing_bijective [FiniteDimensional K V] [FiniteDimensional K W]
    (hleft : Function.Injective B) (hright : Function.Injective B.flip) :
    Function.Bijective (pairing F K hquad J I B hB) := by
  let : FiniteDimensional F K := finiteDimensional F K hquad
  let : FiniteDimensional F V := Module.Finite.trans K V
  let : FiniteDimensional F W := Module.Finite.trans K W
  have hinj := pairing_injective F K hquad J I B hB hI hIsemi hleft
  have hflip := pairing_injective F K hquad I J B.flip
    (fun y x => hB x y) hJ hJsemi hright
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hge := LinearMap.finrank_le_finrank_of_injective hflip
  rw [Subspace.dual_finrank_eq] at hle hge
  have heq : Module.finrank F (skewSpace F J) =
      Module.finrank F (Module.Dual F (skewSpace F I)) := by
    rw [Subspace.dual_finrank_eq]
    exact Nat.le_antisymm hle hge
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩

/-- Perfect duality descends once the concrete pairing is known to separate
both arguments. No nondegeneracy of the descended form is assumed. -/
def dualEquiv [FiniteDimensional K V] [FiniteDimensional K W]
    (hleft : Function.Injective B) (hright : Function.Injective B.flip) :
    skewSpace F J ≃ₗ[F] Module.Dual F (skewSpace F I) :=
  LinearEquiv.ofBijective (pairing F K hquad J I B hB)
    (pairing_bijective F K hquad J I B hB hI hIsemi hJ hJsemi hleft hright)

@[simp] theorem algebraMap_dualEquiv [FiniteDimensional K V] [FiniteDimensional K W]
    (hleft : Function.Injective B) (hright : Function.Injective B.flip)
    (x : skewSpace F J) (y : skewSpace F I) :
    algebraMap F K (dualEquiv F K hquad J I B hB hI hIsemi hJ hJsemi hleft hright x y) =
      B x.val y.val := algebraMap_pairing F K hquad J I B hB x y

end Feit.QuadraticSkewPairingDescentR2
