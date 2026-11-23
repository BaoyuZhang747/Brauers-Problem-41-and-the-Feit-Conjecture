import Feit.MultialphabetSymmetricCoordinatesR3

/-! Actual coefficient maps on the weighted separately symmetric polynomial
space. They preserve the literal defining equations and commute with the
proved finite monomial-orbit coordinates. No basis or preservation premise
is supplied. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetSymmetricBaseChangeR3
open MvPolynomial MultialphabetSymmetricCoordinatesR3

variable {O R S : Type*} [Fintype O] [DecidableEq O]
  [CommSemiring R] [CommSemiring S] {w : O → ℕ} {n N : ℕ}

def mapCoefficients (φ : R →+* S) (p : space R w n N) : space S w n N :=
  ⟨MvPolynomial.map φ p.val, by
    constructor
    · intro d hd
      apply p.property.1
      intro hzero
      exact hd (by rw [MvPolynomial.coeff_map, hzero, map_zero])
    · intro e
      rw [← MvPolynomial.map_rename, p.property.2 e]⟩

@[simp] theorem mapCoefficients_val (φ : R →+* S) (p : space R w n N) :
    (mapCoefficients φ p).val = MvPolynomial.map φ p.val := rfl

@[simp] theorem mapCoefficients_zero (φ : R →+* S) :
    mapCoefficients (w:=w) (n:=n) (N:=N) φ 0 = 0 := by
  apply Subtype.ext
  exact map_zero _

@[simp] theorem mapCoefficients_add (φ : R →+* S) (p q : space R w n N) :
    mapCoefficients φ (p+q) = mapCoefficients φ p + mapCoefficients φ q := by
  apply Subtype.ext
  exact map_add _ _ _

@[simp] theorem mapCoefficients_smul (φ : R →+* S) (c : R) (p : space R w n N) :
    mapCoefficients φ (c • p) = φ c • mapCoefficients φ p := by
  apply Subtype.ext
  change MvPolynomial.map φ (c • p.val) = φ c • MvPolynomial.map φ p.val
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]

/-- The literal coefficient map, as an actual semilinear map. -/
def coefficientMap (φ : R →+* S) (w : O → ℕ) (n N : ℕ) :
    space R w n N →ₛₗ[φ] space S w n N where
  toFun := mapCoefficients φ
  map_add' := mapCoefficients_add φ
  map_smul' := mapCoefficients_smul φ

@[simp] theorem mapCoefficients_sum {I : Type*} (φ : R →+* S)
    (s : Finset I) (p : I → space R w n N) :
    mapCoefficients φ (∑ i ∈ s, p i) = ∑ i ∈ s, mapCoefficients φ (p i) :=
  map_sum (coefficientMap φ w n N) p s

@[simp] theorem mapCoefficients_id (p : space R w n N) :
    mapCoefficients (RingHom.id R) p = p := by
  apply Subtype.ext
  exact MvPolynomial.map_id p.val

@[simp] theorem mapCoefficients_comp {T : Type*} [CommSemiring T]
    (φ : R →+* S) (ψ : S →+* T) (p : space R w n N) :
    mapCoefficients ψ (mapCoefficients φ p) = mapCoefficients (ψ.comp φ) p := by
  apply Subtype.ext
  exact MvPolynomial.map_map _ _ _

theorem coordinateEquiv_map (φ : R →+* S) (hw : ∀ o, 0 < w o)
    (p : space R w n N) :
    coordinateEquiv S w n N hw (mapCoefficients φ p) =
      fun k a => φ (coordinateEquiv R w n N hw p k a) := by
  funext k a
  exact MvPolynomial.coeff_map φ p.val _

end Feit.MultialphabetSymmetricBaseChangeR3
