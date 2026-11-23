import Feit.FiniteHomogeneousSymmetricR3
import Mathlib.LinearAlgebra.Pi

/-! Coefficient coordinates on actual finite homogeneous symmetric
polynomials, indexed by actual permutation orbits of degree-d monomials.
The construction works over every commutative semiring and commutes with
coefficient homomorphisms. Thus it supplies concrete free coordinates for
scalar specialization without asserting that an arbitrary linear map
preserves a basis. -/

noncomputable section
open scoped BigOperators
namespace Feit.SymmetricMonomialOrbitCoordinatesR3
open MvPolynomial FiniteHomogeneousSymmetricR3

variable {n d : ℕ}

def permute (e : Equiv.Perm (Fin n)) (a : Exponents n d) : Exponents n d :=
  ⟨a.val.mapDomain e, (Finsupp.degree_mapDomain e a.val).trans a.property⟩

@[simp] theorem permute_refl (a : Exponents n d) : permute (Equiv.refl _) a = a := by
  apply Subtype.ext
  exact Finsupp.mapDomain_id

theorem permute_trans (e f : Equiv.Perm (Fin n)) (a : Exponents n d) :
    permute (e.trans f) a = permute f (permute e a) := by
  apply Subtype.ext
  change a.val.mapDomain (f ∘ e) = (a.val.mapDomain e).mapDomain f
  exact Finsupp.mapDomain_comp

@[simp] theorem permute_symm (e : Equiv.Perm (Fin n)) (a : Exponents n d) :
    permute e.symm (permute e a) = a := by
  rw [← permute_trans, Equiv.self_trans_symm, permute_refl]

def exponentSetoid (n d : ℕ) : Setoid (Exponents n d) where
  r a b := ∃ e : Equiv.Perm (Fin n), permute e a = b
  iseqv := ⟨fun a => ⟨Equiv.refl _, permute_refl a⟩,
    by
      rintro a b ⟨e,rfl⟩
      exact ⟨e.symm, permute_symm e a⟩,
    by
      rintro a b c ⟨e,rfl⟩ ⟨f,rfl⟩
      exact ⟨e.trans f, permute_trans e f a⟩⟩

def Orbit (n d : ℕ) := Quotient (exponentSetoid n d)

instance (n d : ℕ) : Fintype (Orbit n d) := by
  letI : Finite (Orbit n d) := inferInstanceAs (Finite (Quotient (exponentSetoid n d)))
  exact Fintype.ofFinite _

def orbit (a : Exponents n d) : Orbit n d := Quotient.mk _ a

@[simp] theorem orbit_permute (e : Equiv.Perm (Fin n)) (a : Exponents n d) :
    orbit (permute e a) = orbit a := by
  apply Quotient.sound
  exact ⟨e.symm, permute_symm e a⟩

variable (R : Type*) [CommSemiring R]

theorem symmetric_coefficient (p : space R n d) (e : Equiv.Perm (Fin n))
    (a : Exponents n d) : coeff (permute e a).val p.val = coeff a.val p.val := by
  have h := coeff_rename_mapDomain e e.injective p.val a.val
  rw [p.property.2 e] at h
  exact h

def coordinates (p : space R n d) : Orbit n d → R :=
  Quotient.lift (fun a : Exponents n d => coeff a.val p.val) (by
    rintro a b ⟨e,rfl⟩
    exact (symmetric_coefficient R p e a).symm)

@[simp] theorem coordinates_orbit (p : space R n d) (a : Exponents n d) :
    coordinates R p (orbit a) = coeff a.val p.val := rfl

def coordinateMap (n d : ℕ) : space R n d →ₗ[R] (Orbit n d → R) where
  toFun := coordinates R
  map_add' p q := by
    funext a
    refine Quotient.inductionOn a ?_
    intro a
    exact coeff_add _ _ _
  map_smul' c p := by
    funext a
    refine Quotient.inductionOn a ?_
    intro a
    exact coeff_smul a.val c p.val

theorem coordinateMap_injective (n d : ℕ) : Function.Injective (coordinateMap R n d) := by
  intro p q h
  apply FiniteHomogeneousSymmetricR3.coordinates_injective R n d
  funext a
  exact congrFun h (orbit a)

def reconstruct (n d : ℕ) (c : Orbit n d → R) : MvPolynomial (Fin n) R :=
  reconstruction R n d (fun a => c (orbit a))

theorem reconstruct_homogeneous (c : Orbit n d → R) :
    (reconstruct R n d c).IsHomogeneous d := reconstruction_homogeneous R n d _

@[simp] theorem coeff_reconstruct (c : Orbit n d → R) (a : Exponents n d) :
    coeff a.val (reconstruct R n d c) = c (orbit a) := coeff_reconstruction R n d _ a

theorem reconstruct_symmetric (c : Orbit n d → R) :
    (reconstruct R n d c).IsSymmetric := by
  intro e
  apply MvPolynomial.ext
  intro a
  let b := a.mapDomain e.symm
  have hab : b.mapDomain e = a := by
    dsimp [b]
    rw [← Finsupp.mapDomain_comp]
    convert Finsupp.mapDomain_id (v := a) using 1
    congr 1
    funext x
    exact e.apply_symm_apply x
  rw [← hab, coeff_rename_mapDomain e e.injective]
  by_cases hb : b.degree = d
  · let x : Exponents n d := ⟨b,hb⟩
    exact (coeff_reconstruct R c x).trans
      ((congrArg c (orbit_permute e x).symm).trans
        (coeff_reconstruct R c (permute e x)).symm)
  · rw [(reconstruct_homogeneous R c).coeff_eq_zero hb,
      (reconstruct_homogeneous R c).coeff_eq_zero
        (by simpa only [Finsupp.degree_mapDomain] using hb)]

def reconstructionVector (n d : ℕ) (c : Orbit n d → R) : space R n d :=
  ⟨reconstruct R n d c, reconstruct_homogeneous R c, reconstruct_symmetric R c⟩

theorem coordinates_reconstruction (c : Orbit n d → R) :
    coordinateMap R n d (reconstructionVector R n d c) = c := by
  funext a
  refine Quotient.inductionOn a ?_
  intro a
  exact coeff_reconstruct R c a

def coordinateEquiv (n d : ℕ) : space R n d ≃ₗ[R] (Orbit n d → R) :=
  LinearEquiv.ofBijective (coordinateMap R n d)
    ⟨coordinateMap_injective R n d, fun c => ⟨reconstructionVector R n d c,
      coordinates_reconstruction R c⟩⟩

@[simp] theorem coordinateEquiv_orbit (p : space R n d) (a : Exponents n d) :
    coordinateEquiv R n d p (orbit a) = coeff a.val p.val := rfl

/-- The actual monomial-orbit-sum basis. -/
def monomialOrbitBasis (n d : ℕ) : Module.Basis (Orbit n d) R (space R n d) :=
  (Pi.basisFun R (Orbit n d)).map (coordinateEquiv R n d).symm

variable {S : Type*} [CommSemiring S]

def mapCoefficients (f : R →+* S) (p : space R n d) : space S n d :=
  ⟨MvPolynomial.map f p.val, p.property.1.map f, p.property.2.map f⟩

@[simp] theorem mapCoefficients_val (f : R →+* S) (p : space R n d) :
    (mapCoefficients R f p).val = MvPolynomial.map f p.val := rfl

theorem coordinateEquiv_map (f : R →+* S) (p : space R n d) :
    coordinateEquiv S n d (mapCoefficients R f p) =
      fun a => f (coordinateEquiv R n d p a) := by
  funext a
  refine Quotient.inductionOn a ?_
  intro a
  exact MvPolynomial.coeff_map f p.val a.val

end Feit.SymmetricMonomialOrbitCoordinatesR3
