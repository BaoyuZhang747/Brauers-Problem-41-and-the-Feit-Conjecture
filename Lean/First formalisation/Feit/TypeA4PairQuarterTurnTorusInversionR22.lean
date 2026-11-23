import Feit.TypeA4PairWordTorusConjugationR21

/-! Squaring the SAME literal quarter-turn matrix unit inverts the whole
existing glued-lattice torus. Its restricted conjugation therefore pulls
every line on that literal matrix-torus range to its inverse. Identification
with an original Carter torus and its chosen line remains separate; the
positive lift, whose square is opposition, is not substituted here. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairQuarterTurnTorusInversionR22
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20
open TypeA4PairIntegralRootMatricesR21 TypeA4PairQuarterTurnUnitR21
open TypeA4PairTorusMatricesR21 TypeA4PairWordTorusConjugationR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem torusUnit_neg (t : glued →+ Additive kˣ) :
    torusUnit k (-t) = (torusUnit k t)⁻¹ :=
  map_inv (torusHom k) (Multiplicative.ofAdd t)

theorem square_conjugates_torus_inverse (t : glued →+ Additive kˣ) :
    (quarterTurnUnit k ^ 2)⁻¹ * torusUnit k t * quarterTurnUnit k ^ 2 =
      (torusUnit k t)⁻¹ := by
  calc
    (quarterTurnUnit k ^ 2)⁻¹ * torusUnit k t * quarterTurnUnit k ^ 2 =
        (quarterTurnUnit k)⁻¹ *
          ((quarterTurnUnit k)⁻¹ * torusUnit k t * quarterTurnUnit k) *
          quarterTurnUnit k := by
      simp only [pow_two, mul_inv_rev, mul_assoc]
    _ = torusUnit k
        ((t.comp gluedQuarterTurn.toIntLinearEquiv.toLinearMap.toAddMonoidHom).comp
          gluedQuarterTurn.toIntLinearEquiv.toLinearMap.toAddMonoidHom) := by
      rw [quarterTurnUnit_inv_torus_conjugation, quarterTurnUnit_inv_torus_conjugation]
    _ = torusUnit k (-t) := by
      apply congrArg (torusUnit k)
      apply AddMonoidHom.ext
      intro x
      change t (gluedQuarterTurn (gluedQuarterTurn x)) = -(t x)
      rw [gluedQuarterTurn_twice, map_neg]
    _ = (torusUnit k t)⁻¹ := torusUnit_neg k t

/-- The literal range of the already constructed faithful torus map. -/
def matrixTorus : Subgroup (Matrix Index Index k)ˣ :=
  MonoidHom.range (G := Multiplicative (glued →+ Additive kˣ)) (torusHom k)

theorem square_conjugates_range_inverse (x : (Matrix Index Index k)ˣ)
    (hx : x ∈ matrixTorus k) :
    (MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹)) x = x⁻¹ := by
  obtain ⟨t, rfl⟩ := hx
  change (quarterTurnUnit k ^ 2)⁻¹ * torusUnit k t.toAdd *
      ((quarterTurnUnit k ^ 2)⁻¹)⁻¹ = (torusUnit k t.toAdd)⁻¹
  rw [inv_inv]
  exact square_conjugates_torus_inverse k t.toAdd

/-- Conjugation by the actual squared quarter-turn, restricted to its torus. -/
def inversionAction : matrixTorus k ≃* matrixTorus k where
  toFun x := ⟨(MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹)) x.val, by
    rw [square_conjugates_range_inverse k x.val x.property]
    exact (matrixTorus k).inv_mem x.property⟩
  invFun x := x⁻¹
  left_inv x := by
    apply Subtype.ext
    change ((MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹)) x.val)⁻¹ = x.val
    rw [square_conjugates_range_inverse k x.val x.property, inv_inv]
  right_inv x := by
    apply Subtype.ext
    change (MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹)) x.val⁻¹ = x.val
    rw [square_conjugates_range_inverse k x.val⁻¹
      ((matrixTorus k).inv_mem x.property), inv_inv]
  map_mul' x y := Subtype.ext (map_mul (MulAut.conj ((quarterTurnUnit k ^ 2)⁻¹))
    x.val y.val)

theorem inversionAction_apply (x : matrixTorus k) :
    inversionAction k x = x⁻¹ :=
  Subtype.ext (square_conjugates_range_inverse k x.val x.property)

theorem line_pullback_inverse {A : Type*} [CommGroup A]
    (lam : matrixTorus k →* A) :
    lam.comp (inversionAction k).toMonoidHom = lam⁻¹ := by
  apply MonoidHom.ext
  intro x
  change lam (inversionAction k x) = (lam x)⁻¹
  rw [inversionAction_apply, map_inv]

end Feit.TypeA4PairQuarterTurnTorusInversionR22
