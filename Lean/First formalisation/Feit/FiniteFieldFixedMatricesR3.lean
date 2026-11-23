import Feit.FiniteFieldFrobeniusCayleyR2
import Feit.MatrixGraphFrobeniusR3

/-! Exact finite-field coefficients of Frobenius-fixed matrices. The scalar
descent follows from the roots of X^q-X, rather than a fixed-field premise.
The unit equivalence retains the literal coefficient embedding and inverse. -/

noncomputable section
namespace Feit.FiniteFieldFixedMatricesR3
open Polynomial MatrixGraphFrobeniusR3

variable {E L : Type*} [Field E] [Finite E] [Field L]

theorem pow_card_eq_iff_range (e : E →+* L) (x : L) :
    x ^ Nat.card E = x ↔ x ∈ Set.range e := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let P : E[X] := X ^ Fintype.card E - X
  have hdeg : P.natDegree = Fintype.card E :=
    FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card
  have hroots : P.roots.card = P.natDegree := by
    rw [hdeg, FiniteField.roots_X_pow_card_sub_X]
    exact Finset.card_univ
  have hmap := Polynomial.roots_map_of_injective_of_card_eq_natDegree e.injective hroots
  constructor
  · intro hx
    have hxroot : x ∈ (P.map e).roots := by
      apply (Polynomial.mem_roots (Polynomial.map_ne_zero
        (FiniteField.X_pow_card_sub_X_ne_zero E Fintype.one_lt_card))).2
      simpa [P, Polynomial.IsRoot.def, Nat.card_eq_fintype_card] using sub_eq_zero.mpr hx
    rw [← hmap] at hxroot
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hxroot
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

variable {I : Type*} [Fintype I] [DecidableEq I]

def unitEmbedding (e : E →+* L) : (Matrix I I E)ˣ →* (Matrix I I L)ˣ :=
  Units.map e.mapMatrix.toMonoidHom

omit [Finite E] in
@[simp] theorem unitEmbedding_val (e : E →+* L) (u : (Matrix I I E)ˣ) :
    (unitEmbedding e u).val = u.val.map e := rfl

omit [Finite E] in
@[simp] theorem unitEmbedding_inv (e : E →+* L) (u : (Matrix I I E)ˣ) :
    (unitEmbedding e u).inv = u.inv.map e := rfl

omit [Finite E] in
theorem unitEmbedding_injective (e : E →+* L) :
    Function.Injective (unitEmbedding (I := I) e) := by
  intro u v h
  apply Units.ext
  ext i j
  exact e.injective (congrArg (fun z : (Matrix I I L)ˣ => z.val i j) h)

theorem exists_unit_of_entries (e : E →+* L) (u : (Matrix I I L)ˣ)
    (hv : ∀ i j, u.val i j ∈ Set.range e)
    (hi : ∀ i j, u.inv i j ∈ Set.range e) :
    ∃ v : (Matrix I I E)ˣ, unitEmbedding e v = u := by
  choose f hA using hv
  choose g hB using hi
  let A : Matrix I I E := f
  let B : Matrix I I E := g
  have hAm : e.mapMatrix A = u.val := Matrix.ext fun i j => hA i j
  have hBm : e.mapMatrix B = u.inv := Matrix.ext fun i j => hB i j
  have hinj : Function.Injective (e.mapMatrix : Matrix I I E →+* Matrix I I L) := by
    intro X Y h
    ext i j
    exact e.injective (congrFun (congrFun h i) j)
  have hAB : A * B = 1 := hinj (by
    rw [e.mapMatrix.map_mul, hAm, hBm, u.val_inv, e.mapMatrix.map_one])
  have hBA : B * A = 1 := hinj (by
    rw [e.mapMatrix.map_mul, hBm, hAm, u.inv_val, e.mapMatrix.map_one])
  exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hAm⟩

def fixedUnits (σ : L ≃+* L) : Subgroup (Matrix I I L)ˣ :=
  (coefficients σ).toMonoidHom.eqLocus (MonoidHom.id _)

@[simp] theorem mem_fixedUnits (σ : L ≃+* L) (u : (Matrix I I L)ˣ) :
    u ∈ fixedUnits σ ↔ coefficients σ u = u := Iff.rfl

theorem fixed_iff_exists_unit (e : E →+* L) (σ : L ≃+* L)
    (hσ : ∀ x, σ x = x ^ Nat.card E) (u : (Matrix I I L)ˣ) :
    coefficients σ u = u ↔ ∃ v : (Matrix I I E)ˣ, unitEmbedding e v = u := by
  constructor
  · intro hu
    apply exists_unit_of_entries e u
    · intro i j
      apply (pow_card_eq_iff_range e _).mp
      simpa only [← hσ, coefficients_val, Matrix.map_apply] using
        congrArg (fun z : (Matrix I I L)ˣ => z.val i j) hu
    · intro i j
      apply (pow_card_eq_iff_range e _).mp
      have hi := congrArg (fun z : (Matrix I I L)ˣ => z.inv i j) hu
      simpa only [← hσ, coefficients_inv, Matrix.map_apply] using hi
  · rintro ⟨v, rfl⟩
    apply Units.ext
    ext i j
    change σ (e (v.val i j)) = e (v.val i j)
    rw [hσ]
    exact (pow_card_eq_iff_range e _).mpr ⟨_, rfl⟩

def finiteGeneralLinearEquiv (e : E →+* L) (σ : L ≃+* L)
    (hσ : ∀ x, σ x = x ^ Nat.card E) :
    (Matrix I I E)ˣ ≃* fixedUnits (I := I) σ :=
  MulEquiv.ofBijective
    ((unitEmbedding e).codRestrict _ (fun v =>
      (fixed_iff_exists_unit e σ hσ _).mpr ⟨v, rfl⟩))
    ⟨fun _ _ h => unitEmbedding_injective e (congrArg Subtype.val h), by
      intro u
      obtain ⟨v, hv⟩ := (fixed_iff_exists_unit e σ hσ u.val).mp u.property
      exact ⟨v, Subtype.ext hv⟩⟩

@[simp] theorem finiteGeneralLinearEquiv_val (e : E →+* L) (σ : L ≃+* L)
    (hσ : ∀ x, σ x = x ^ Nat.card E) (u : (Matrix I I E)ˣ) :
    (finiteGeneralLinearEquiv e σ hσ u).val.val = u.val.map e := rfl

section Algebraic
variable (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L]

def qFrobeniusEquiv : L ≃+* L := by
  letI : Fintype F := Fintype.ofFinite F
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic F L).toRingEquiv

@[simp] theorem qFrobeniusEquiv_apply (x : L) :
    qFrobeniusEquiv F L x = x ^ Nat.card F := by
  let : Fintype F := Fintype.ofFinite F
  change (FiniteField.frobeniusAlgEquivOfAlgebraic F L) x = x ^ Nat.card F
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

def generalLinearFixedEquiv : (Matrix I I F)ˣ ≃* fixedUnits (I := I) (qFrobeniusEquiv F L) :=
  finiteGeneralLinearEquiv (algebraMap F L) (qFrobeniusEquiv F L)
    (qFrobeniusEquiv_apply F L)

@[simp] theorem generalLinearFixedEquiv_val (u : (Matrix I I F)ˣ) :
    (generalLinearFixedEquiv F L u).val.val = u.val.map (algebraMap F L) := rfl

end Algebraic
end Feit.FiniteFieldFixedMatricesR3
