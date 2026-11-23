import Feit.F4EqualTorusTraceCoordinatesR35
import Feit.F4EqualCohomologyR35

/-! Original right-torus convention in the A2 triality construction.
On the raw normal fibre rho(n,t) acts by left n and right t^-1. Thus the
ordinary torus constituent selected inside rho is bar(eta), while eta is
the unchanged manuscript parameter. Reindexing the actual torus-only
projector yields the eta(t)-weighted raw trace and retains the full original
actor group. No averaging over that actor group is performed.

The fixed compact-support action is explicit input here; construction of
the original skew scheme action and its DL restriction comparison remains
separate. The stabilizer lift, projector and original-coordinate trace
formula are derived rather than supplied. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDRightTorusProjectorR44
open F4EqualTorusStabilizerR35 ClassicalCompactSupportInterfaceR8

variable {S T E : Type} [Group S] [CommGroup T] [Group E]
  [Finite S] [Finite T] [Finite E]
  (a : E →* MulAut S) (b : E →* MulAut T) (eta : Irr T)
  (heta : ∀ e : E, ∀ t : T, eta (b e t) = eta t)

local instance finiteActing : Finite (S ⋊[a] E) :=
  Finite.of_equiv (S × E) SemidirectProduct.equivProd.symm

/-- This internal contragredient realizes the right-module convention;
the original manuscript character eta is not replaced. -/
def rightParameter : Irr T := VirtualFiberProduct.pullbackIrr (MulEquiv.inv T) eta

@[simp] theorem rightParameter_apply (t : T) :
    rightParameter eta t = eta t⁻¹ := VirtualFiberProduct.pullbackIrr_apply _ _ _

theorem rightParameter_field : (rightParameter eta).field = eta.field := by
  simp [rightParameter, VirtualFiberProduct.pullbackIrr]

theorem rightParameter_degree : (rightParameter eta).degree = eta.degree :=
  VirtualFiberProduct.pullbackIrr_degree _ _

include heta in
theorem rightParameter_invariant (e : E) (t : T) :
    rightParameter eta (b e t) = rightParameter eta t := by
  simp only [rightParameter_apply, ← map_inv]
  exact heta e t⁻¹

local notation "etabar" => rightParameter eta
local notation "etatorus" => torusCharacter a b etabar
local notation "j" => stabilizerMap a b etabar (rightParameter_invariant b eta heta)

theorem projector_weight (t : T) : etatorus (torusEquiv a b t)⁻¹ = eta t := by
  simp only [torusCharacter_apply, map_inv, MulEquiv.symm_apply_apply,
    rightParameter_apply, inv_inv]

/-- The full original S semidirect E action on the projected subspaces. -/
def projected (omega : VirtualCharacter (Carrier a b)) : VirtualCharacter (S ⋊[a] E) :=
  F4EqualVirtualProjectorR35.projected (torus a b) etatorus j omega

local instance torusFintype : Fintype (torus a b) := Fintype.ofFinite _
local instance originalTorusFintype : Fintype T := Fintype.ofFinite _

/-- Literal eta-weighted trace in the ORIGINAL torus coordinates.
In particular the original eta, not eta^-1, is the DL parameter. -/
theorem projected_character (omega : VirtualCharacter (Carrier a b))
    (hdegree : eta.degree = 1) (x : S ⋊[a] E) :
    VirtualCharacter.character (projected a b eta heta omega) x =
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        VirtualCharacter.character omega (embed a b x * SemidirectProduct.inl (1,t)) := by
  rw [projected, F4EqualVirtualProjectorR35.character_formula]
  rw [Irr.apply_one, torusCharacter_degree, rightParameter_degree, hdegree,
    Nat.cast_one, one_div]
  rw [F4EqualTorusTraceCoordinatesR35.normalized_sum_reindex a b (Equiv.refl T)]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Equiv.refl_apply, inclusion_stabilizerMap, torusCharacter_apply,
    map_inv, MulEquiv.symm_apply_apply, rightParameter_apply, inv_inv, torusEquiv_val]

theorem projected_field (omega : VirtualCharacter (Carrier a b))
    (hints : ∀ g, ∃ z : ℤ, VirtualCharacter.character omega g = (z : ℂ))
    (K : IntermediateField ℚ ℂ) (hfield : eta.field ≤ K) (x : S ⋊[a] E) :
    VirtualCharacter.character (projected a b eta heta omega) x ∈ K := by
  apply F4EqualVirtualProjectorR35.values_mem_of_integer (torus a b) etatorus j omega hints K
  simpa only [torusCharacter_field, rightParameter_field] using hfield

variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  (action : Carrier a b →* CategoryTheory.Aut X.obj)

/-- The right-module operator is rho(1,t^-1), on the same raw action. -/
def rightAction : T →* CategoryTheory.Aut X.obj :=
  ((action.comp (torus a b).subtype).comp (torusEquiv a b).toMonoidHom).comp
    (MulEquiv.inv T).toMonoidHom

@[simp] theorem rightAction_apply (t : T) :
    rightAction a b X action t = action (SemidirectProduct.inl (1,t⁻¹)) := rfl

/-- Actual alternating compact-support representations, with full actors,
give an integral virtual character after projection only on the right torus. -/
def cohomological : VirtualCharacter (S ⋊[a] E) :=
  projected a b eta heta (F4EqualCohomologyR35.omega C X ell action)

theorem cohomological_field [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) (K : IntermediateField ℚ ℂ)
    (hfield : eta.field ≤ K) (x : S ⋊[a] E) :
    VirtualCharacter.character (cohomological a b eta heta C X ell action) x ∈ K :=
  projected_field a b eta heta _
    (F4EqualCohomologyR35.omega_integer C X ell action hp hInt) K hfield x

/-- The exact ordinary DL raw-trace formula supplies the restriction to S.
No independently chosen isotypic stabilizer or projected trace is input. -/
theorem cohomological_restriction (hdegree : eta.degree = 1)
    (R : VirtualCharacter S)
    (hDL : ∀ n : S, (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
      eulerTrace C X ell action (SemidirectProduct.inl (n,t)) =
        VirtualCharacter.character R n) (n : S) :
    VirtualCharacter.character (cohomological a b eta heta C X ell action)
      (SemidirectProduct.inl n) = VirtualCharacter.character R n := by
  rw [cohomological, projected_character a b eta heta _ hdegree]
  simp only [F4EqualCohomologyR35.omega_values]
  have hm (t : T) : embed a b (SemidirectProduct.inl n) *
      SemidirectProduct.inl (1,t) = SemidirectProduct.inl (n,t) := by
    change SemidirectProduct.inl (n, (1 : T)) *
      SemidirectProduct.inl ((1 : S), t) = SemidirectProduct.inl (n,t)
    rw [← map_mul]
    congr 1
    exact Prod.ext (mul_one n) (one_mul t)
  simp_rw [hm]
  exact hDL n

end Feit.EvenDRightTorusProjectorR44
