import Feit.HigherBSingletonThirdPlaneR55
import Feit.B3FaithfulSemidirectR44

/-! The literal split-Q determinant-one group semidirect its actual field
automorphism. The block inclusion, normal membership, both manuscript field
covariance equations, complement, and exact generator period are constructed.
This removes these structural input fields on the concrete coordinate model;
it does not identify Omega, a spinor kernel, the original character, or the
full automorphism group. Those original interpretation obligations remain
INTERNAL. The coefficient action is the actual qFrobeniusEquiv F k. -/
noncomputable section
open scoped Classical MatrixGroups
set_option Elab.async false
namespace Feit.HigherBSingletonOrthogonalFieldModelR55
open Matrix MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3
open HigherBSingletonDisjointBlocksR55 HigherBSingletonSplitOrthogonalR55
open HigherBSingletonShortRootR54 OddOrthogonalThirdTorusR34

variable (k : Type) [Field k] [Finite k] (r : ℕ)

private def coefficientAction : (k ≃+* k) →* MulAut (specialOrthogonal k r) where
  toFun sigma := fieldAction k r sigma
  map_one' := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    ext i j
    rfl
  map_mul' sigma tau := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    ext i j
    rfl

private theorem coefficientAction_injective :
    Function.Injective (coefficientAction k r) := by
  intro sigma tau he
  apply RingEquiv.ext
  intro x
  by_cases hx : x = 0
  · subst x
    simp
  · let a : kˣ := Units.mk0 x hx
    have hg := congrArg (fun f : MulAut (specialOrthogonal k r) =>
      f (embedding k r (third a, 1))) he
    change fieldAction k r sigma (embedding k r (third a, 1)) =
      fieldAction k r tau (embedding k r (third a, 1)) at hg
    rw [fieldAction_embedding, fieldAction_embedding] at hg
    have hp := congrArg Prod.fst (embedding_injective k r hg)
    have hv := congrArg (fun g : GL (Fin 3) k => g 2 2) hp
    simpa [coefficients_val, third, a] using hv

variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]

private def forgetAlgebra : (k ≃ₐ[F] k) →* (k ≃+* k) where
  toFun e := e.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem forgetAlgebra_injective : Function.Injective (forgetAlgebra k F) := by
  intro a b he
  apply AlgEquiv.ext
  intro x
  exact congrArg (fun e : k ≃+* k => e x) he

private theorem qFrobenius_order : orderOf (qFrobeniusEquiv F k) = Module.finrank F k := by
  letI : Fintype F := Fintype.ofFinite F
  have he := orderOf_injective (forgetAlgebra k F) (forgetAlgebra_injective k F)
    (FiniteField.frobeniusAlgEquivOfAlgebraic F k)
  exact he.trans (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F k)

/-- The SAME coefficient automorphism acting on the actual split-Q group. -/
def fieldAutomorphism : MulAut (specialOrthogonal k r) :=
  fieldAction k r (qFrobeniusEquiv F k)

/-- The concrete ambient group, with no assumed semidirect decomposition. -/
abbrev Model := CyclicAutomorphismAmbient.Ambient (fieldAutomorphism k r F)

/-- The original GL3 and short-root factors enter through the actual inl. -/
def iota : Factors k →* Model k r F :=
  SemidirectProduct.inl.comp (embedding k r)

def phi : Model k r F :=
  CyclicAutomorphismRepresentationR14.generatorElement (fieldAutomorphism k r F)

def normal : Subgroup (Model k r F) :=
  CyclicAutomorphismAmbient.normal (fieldAutomorphism k r F)

instance normal_normal : (normal k r F).Normal :=
  inferInstanceAs (CyclicAutomorphismAmbient.normal (fieldAutomorphism k r F)).Normal

theorem iota_injective : Function.Injective (iota k r F) :=
  SemidirectProduct.inl_injective.comp (embedding_injective k r)

theorem iota_mem_normal (z : Factors k) : iota k r F z ∈ normal k r F := by
  simp [iota, normal, CyclicAutomorphismAmbient.normal]

private theorem covariance (z : Factors k) :
    phi k r F * iota k r F z =
      iota k r F (coefficients (qFrobeniusEquiv F k) z.1,
        shortRangeMap k (qFrobeniusEquiv F k) z.2) * phi k r F := by
  have he := SemidirectProduct.inl_aut
    (φ := (Subgroup.zpowers (fieldAutomorphism k r F)).subtype)
    (CyclicAutomorphismAmbient.generatorAut (fieldAutomorphism k r F)) (embedding k r z)
  simp only [map_inv] at he
  have hm := congrArg (fun w : Model k r F => w * phi k r F) he
  change SemidirectProduct.inl (fieldAction k r (qFrobeniusEquiv F k) (embedding k r z)) *
      phi k r F =
    (phi k r F * iota k r F z * (phi k r F)⁻¹) * phi k r F at hm
  rw [fieldAction_embedding] at hm
  simpa only [iota, MonoidHom.comp_apply, mul_assoc, inv_mul_cancel, mul_one] using hm.symm

/-- The literal GL3 field equation expected by OriginalMatched. -/
theorem field_covariance (g : GL (Fin 3) k) :
    phi k r F * iota k r F (g, 1) =
      iota k r F (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom g, 1) *
        phi k r F := by
  have hc : coefficients (qFrobeniusEquiv F k) g =
      GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom g := by
    apply Units.ext
    rfl
  simpa only [map_one, hc] using covariance k r F (g, 1)

/-- The literal short-root parameter equation on the same concrete embedding. -/
theorem root_covariance (t : k) :
    phi k r F * iota k r F (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd t)) =
      iota k r F (1, (shortHom (F := k)).rangeRestrict
        (Multiplicative.ofAdd (qFrobeniusEquiv F k t))) * phi k r F := by
  have hs : shortRangeMap k (qFrobeniusEquiv F k)
      ((shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd t)) =
      (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd (qFrobeniusEquiv F k t)) := by
    apply Subtype.ext
    exact short_map k (qFrobeniusEquiv F k) (Multiplicative.ofAdd t)
  simpa only [map_one, hs] using covariance k r F
    (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd t))

theorem normal_complement :
    (normal k r F).IsComplement' (Subgroup.zpowers (phi k r F)) := by
  letI : Fintype (specialOrthogonal k r) := Fintype.ofFinite _
  exact B3FaithfulSemidirectR44.complement (fieldAutomorphism k r F)

/-- Faithfulness on the actual third-coordinate torus makes the period exact. -/
theorem phi_order_finrank : orderOf (phi k r F) = Module.finrank F k := by
  letI : Fintype (specialOrthogonal k r) := Fintype.ofFinite _
  have he := orderOf_injective (coefficientAction k r) (coefficientAction_injective k r)
    (qFrobeniusEquiv F k)
  exact (B3FaithfulSemidirectR44.generator_order (fieldAutomorphism k r F)).trans
    (he.trans (qFrobenius_order k F))

/-- Cardinality gives precisely the original 2*m period, not a divisibility bound. -/
theorem phi_order (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m)) :
    orderOf (phi k r F) = 2 * m := by
  rw [phi_order_finrank]
  apply Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card F)
  exact (Module.natCard_eq_pow_finrank (K := F) (V := k)).symm.trans hcard

end Feit.HigherBSingletonOrthogonalFieldModelR55
