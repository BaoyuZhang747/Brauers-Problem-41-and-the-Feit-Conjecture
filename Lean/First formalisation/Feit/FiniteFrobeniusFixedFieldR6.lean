import Feit.ScalarTorusCardinalityR3
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Finite.Trace

/-! The literal q^r-fixed subfield inside the SAME algebraic closure L.
Its units are the existing scalar fixed torus, with the original inclusion
into L. For r>0 its cardinality and F-dimension are proved, giving an actual
Fin r basis. No geometric-torus, DL, or character comparison is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.FiniteFrobeniusFixedFieldR6
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteFrobeniusPowerTransformR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def frobenius : L ≃ₐ[F] L := by
  letI : Fintype F := Fintype.ofFinite F
  exact FiniteField.frobeniusAlgEquivOfAlgebraic F L

theorem frobenius_apply (x : L) : frobenius F L x=x^Nat.card F := by
  letI : Fintype F := Fintype.ofFinite F
  change (FiniteField.frobeniusAlgEquivOfAlgebraic F L) x=_
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,Nat.card_eq_fintype_card]

theorem frobenius_pow_apply (r : ℕ) (x : L) :
    (frobenius F L^r) x=x^(Nat.card F^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',AlgEquiv.mul_apply,frobenius_apply,ih,← pow_mul,pow_succ]

/-- The actual fixed points form an intermediate field by the literal
field operations and the fact that this Frobenius fixes F. -/
def field (r : ℕ) : IntermediateField F L where
  carrier := {x | (frobenius F L^r) x=x}
  zero_mem' := map_zero _
  one_mem' := map_one _
  add_mem' := by intro x y hx hy; change (frobenius F L^r) (x+y)=x+y; rw [map_add,hx,hy]
  mul_mem' := by intro x y hx hy; change (frobenius F L^r) (x*y)=x*y; rw [map_mul,hx,hy]
  algebraMap_mem' := fun x => (frobenius F L^r).commutes x
  inv_mem' := by intro x hx; change (frobenius F L^r) x⁻¹=x⁻¹; rw [map_inv₀,hx]

theorem mem_field_iff (r : ℕ) (x : L) :
    x∈field F L r ↔ x^(Nat.card F^r)=x := by
  change (frobenius F L^r) x=x ↔ _
  rw [frobenius_pow_apply]

def unitsToTorus (r : ℕ) : (field F L r)ˣ →* fixedTorus (scalarFrobenius F L) r where
  toFun u := ⟨Units.map (field F L r).subtype.toMonoidHom u,by
    change (scalarFrobenius F L)^[r] _ = _
    rw [linear_iterate]
    apply Units.ext
    exact (mem_field_iff F L r _).mp (u.val.property)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ u v)

theorem unitsToTorus_injective (r : ℕ) : Function.Injective (unitsToTorus F L r) := by
  intro u v huv
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun x : fixedTorus (scalarFrobenius F L) r => (x.val:L)) huv

theorem unitsToTorus_surjective (r : ℕ) : Function.Surjective (unitsToTorus F L r) := by
  intro x
  have hx : (x.val:L)∈field F L r := by
    apply (mem_field_iff F L r _).mpr
    have hh := x.property
    change (scalarFrobenius F L)^[r] x.val=x.val at hh
    rw [linear_iterate] at hh
    exact congrArg (fun u : Lˣ => (u:L)) hh
  let a : field F L r := ⟨x.val,hx⟩
  have ha : a≠0 := by
    intro he
    exact x.val.ne_zero (congrArg (fun z : field F L r => (z:L)) he)
  refine ⟨Units.mk0 a ha,?_⟩
  apply Subtype.ext
  apply Units.ext
  rfl

def unitsEquiv (r : ℕ) : (field F L r)ˣ ≃* fixedTorus (scalarFrobenius F L) r :=
  MulEquiv.ofBijective (unitsToTorus F L r)
    ⟨unitsToTorus_injective F L r,unitsToTorus_surjective F L r⟩

@[simp] theorem unitsEquiv_val (r : ℕ) (u : (field F L r)ˣ) :
    ((unitsEquiv F L r u).val:L)=((u:field F L r):L) := rfl

theorem unitsEquiv_symm_val (r : ℕ) (x : fixedTorus (scalarFrobenius F L) r) :
    (((unitsEquiv F L r).symm x : field F L r):L)=(x.val:L) := by
  have hh := unitsEquiv_val F L r ((unitsEquiv F L r).symm x)
  rw [MulEquiv.apply_symm_apply] at hh
  exact hh.symm

variable [IsAlgClosed L] (r : ℕ) (hr : 0<r)

include hr in
theorem finite : Finite (field F L r) := by
  letI : Finite (fixedTorus (scalarFrobenius F L) r) :=
    (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L r hr).to_subtype
  letI : Finite (field F L r)ˣ :=
    Finite.of_injective (unitsEquiv F L r) (unitsEquiv F L r).injective
  apply Finite.of_surjective (fun u : Option (field F L r)ˣ => u.elim 0 (fun x => x.val))
  intro x
  by_cases hx : x=0
  · exact ⟨none,hx.symm⟩
  · exact ⟨some (Units.mk0 x hx),rfl⟩

include hr in
theorem card : Nat.card (field F L r)=Nat.card F^r := by
  letI := finite F L r hr
  have hq : 1≤Nat.card F^r := pow_pos (Nat.card_pos (α:=F)) r
  rw [Nat.card_eq_card_units_add_one,Nat.card_congr (unitsEquiv F L r).toEquiv,
    ScalarTorusCardinalityR3.linear_card L F r hr]
  have habs : ((Nat.card F:ℤ)^r-1).natAbs=Nat.card F^r-1 := by
    rw [← Nat.cast_pow]
    have hh := Int.natCast_sub hq
    simp only [Int.natCast_one] at hh
    rw [← hh]
    rfl
  rw [habs,Nat.sub_add_cancel hq]

include hr in
theorem finrank : Module.finrank F (field F L r)=r := by
  letI := finite F L r hr
  apply Nat.pow_right_injective (Finite.one_lt_card : 2≤Nat.card F)
  change Nat.card F ^ Module.finrank F (field F L r) = Nat.card F ^ r
  rw [← Module.natCard_eq_pow_finrank,card F L r hr]

def basis : Module.Basis (Fin r) F (field F L r) := by
  letI := finite F L r hr
  exact Module.finBasisOfFinrankEq F (field F L r) (finrank F L r hr)

end Feit.FiniteFrobeniusFixedFieldR6
