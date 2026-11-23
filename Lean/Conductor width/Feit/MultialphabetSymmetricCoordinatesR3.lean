import Feit.MultialphabetExponentCoordinatesR3
import Feit.SymmetricMonomialOrbitCoordinatesR3

/-! Actual coefficient coordinates for weighted homogeneous polynomials
symmetric separately in finitely many alphabets. The coordinate blocks are
the literal weighted degree patterns and products of local monomial orbits.
Reconstruction is an explicit finite monomial sum; positivity of the weights
proves completeness of these coordinates. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetSymmetricCoordinatesR3
open MvPolynomial FiniteHomogeneousSymmetricR3 MultialphabetExponentCoordinatesR3
open SymmetricMonomialOrbitCoordinatesR3

variable {O : Type*} [Fintype O] [DecidableEq O]
    (R : Type*) [CommSemiring R] (w : O → ℕ) (n N : ℕ)

def separateInvariant : Submodule R (MvPolynomial (O × Fin n) R) where
  carrier := {p | ∀ e : ∀ _ : O, Equiv.Perm (Fin n),
    rename (FiniteGreenAlphabetR3.alphabetPermutation n e) p = p}
  zero_mem' e := map_zero _
  add_mem' hp hq e := by rw [map_add, hp e, hq e]
  smul_mem' c p hp e := by rw [map_smul, hp e]

def space : Submodule R (MvPolynomial (O × Fin n) R) :=
  weightedHomogeneousSubmodule R (FiniteGreenAlphabetR3.weight w n) N ⊓
    separateInvariant R n

omit [Fintype O] [DecidableEq O] in
@[simp] theorem mem_space (p : MvPolynomial (O × Fin n) R) :
    p ∈ space R w n N ↔ p.IsWeightedHomogeneous (FiniteGreenAlphabetR3.weight w n) N ∧
      ∀ e : ∀ _ : O, Equiv.Perm (Fin n),
        rename (FiniteGreenAlphabetR3.alphabetPermutation n e) p = p := Iff.rfl

abbrev OrbitCoordinates := (k : Patterns w N) → (∀ o, Orbit n (k.val o).val) → R

def permuteData (e : ∀ _ : O, Equiv.Perm (Fin n))
    (a : ExponentData w n N) : ExponentData w n N :=
  ⟨a.1, fun o => permute (e o) (a.2 o)⟩

def dataPermutation (e : ∀ _ : O, Equiv.Perm (Fin n)) :
    Equiv.Perm (ExponentData w n N) where
  toFun := permuteData w n N e
  invFun := permuteData w n N (fun o => (e o).symm)
  left_inv a := by
    rcases a with ⟨k,a⟩
    dsimp only [permuteData]
    exact congrArg (fun z : ∀ o, Exponents n (k.val o).val =>
      (⟨k,z⟩ : ExponentData w n N)) (funext fun o => permute_symm (e o) (a o))
  right_inv a := by
    rcases a with ⟨k,a⟩
    dsimp only [permuteData]
    apply congrArg (fun z : ∀ o, Exponents n (k.val o).val =>
      (⟨k,z⟩ : ExponentData w n N))
    funext o
    simpa only [Equiv.symm_symm] using permute_symm (e o).symm (a o)

theorem flatten_permuteData (e : ∀ _ : O, Equiv.Perm (Fin n))
    (a : ExponentData w n N) :
    (flatten w n N (permuteData w n N e a)).val =
      (flatten w n N a).val.mapDomain (FiniteGreenAlphabetR3.alphabetPermutation n e) := by
  ext ⟨o,j⟩
  simp only [flatten, assemble_apply, permuteData, permute, Finsupp.mapDomain_equiv_apply,
    FiniteGreenAlphabetR3.alphabetPermutation]
  rfl

theorem coefficient_eq_of_orbits (p : space R w n N) (k : Patterns w N)
    (a b : ∀ o, Exponents n (k.val o).val)
    (hab : ∀ o, orbit (a o) = orbit (b o)) :
    coeff (flatten w n N ⟨k,a⟩).val p.val = coeff (flatten w n N ⟨k,b⟩).val p.val := by
  have he : ∀ o, ∃ e : Equiv.Perm (Fin n), permute e (a o) = b o :=
    fun o => Quotient.exact (hab o)
  choose e he using he
  have hdata : permuteData w n N e ⟨k,a⟩ = ⟨k,b⟩ := by
    dsimp only [permuteData]
    exact congrArg (fun z : ∀ o, Exponents n (k.val o).val =>
      (⟨k,z⟩ : ExponentData w n N)) (funext he)
  have hx := flatten_permuteData w n N e ⟨k,a⟩
  rw [hdata] at hx
  have hp := coeff_rename_mapDomain (FiniteGreenAlphabetR3.alphabetPermutation n e)
    (FiniteGreenAlphabetR3.alphabetPermutation n e).injective p.val (flatten w n N ⟨k,a⟩).val
  rw [p.property.2 e, ← hx] at hp
  exact hp.symm

def representative (k : Patterns w N) (q : ∀ o, Orbit n (k.val o).val) :
    ∀ o, Exponents n (k.val o).val := fun o => Quotient.out (q o)

def coordinates (p : space R w n N) : OrbitCoordinates R w n N :=
  fun k q => coeff (flatten w n N ⟨k, representative w n N k q⟩).val p.val

theorem coordinates_data (p : space R w n N) (k : Patterns w N)
    (a : ∀ o, Exponents n (k.val o).val) :
    coordinates R w n N p k (fun o => orbit (a o)) =
      coeff (flatten w n N ⟨k,a⟩).val p.val :=
  coefficient_eq_of_orbits R w n N p k _ a (fun o => Quotient.out_eq (orbit (a o)))

def coordinateMap : space R w n N →ₗ[R] OrbitCoordinates R w n N where
  toFun := coordinates R w n N
  map_add' p q := by funext k a; exact coeff_add _ _ _
  map_smul' c p := by funext k a; exact coeff_smul _ c p.val

def reconstruct (c : OrbitCoordinates R w n N) : MvPolynomial (O × Fin n) R :=
  ∑ a : ExponentData w n N,
    monomial (flatten w n N a).val (c a.1 (fun o => orbit (a.2 o)))

theorem reconstruct_weighted (c : OrbitCoordinates R w n N) :
    (reconstruct R w n N c).IsWeightedHomogeneous (FiniteGreenAlphabetR3.weight w n) N := by
  apply IsWeightedHomogeneous.sum
  intro a _
  exact isWeightedHomogeneous_monomial _ _ _ (flatten w n N a).property

theorem coeff_reconstruct (c : OrbitCoordinates R w n N) (a : ExponentData w n N) :
    coeff (flatten w n N a).val (reconstruct R w n N c) =
      c a.1 (fun o => orbit (a.2 o)) := by
  classical
  simp only [reconstruct, coeff_sum, coeff_monomial]
  have he (b : ExponentData w n N) :
      (flatten w n N b).val = (flatten w n N a).val ↔ b = a :=
    ⟨fun h => flatten_injective w n N (Subtype.ext h), fun h => by rw [h]⟩
  simp only [he]
  simp

theorem reconstruct_separate (c : OrbitCoordinates R w n N)
    (e : ∀ _ : O, Equiv.Perm (Fin n)) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n e) (reconstruct R w n N c) =
      reconstruct R w n N c := by
  rw [reconstruct, map_sum]
  simp only [rename_monomial]
  calc
    _ = ∑ a : ExponentData w n N,
        monomial (flatten w n N (dataPermutation w n N e a)).val
          (c (dataPermutation w n N e a).1
            (fun o => orbit ((dataPermutation w n N e a).2 o))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show dataPermutation w n N e a = permuteData w n N e a from rfl,
        flatten_permuteData]
      congr 1
      simp only [permuteData, orbit_permute]
    _ = reconstruct R w n N c := by
      exact Equiv.sum_comp (dataPermutation w n N e)
        (fun a : ExponentData w n N => monomial (flatten w n N a).val
          (c a.1 (fun o => orbit (a.2 o))))

def reconstructionVector (c : OrbitCoordinates R w n N) : space R w n N :=
  ⟨reconstruct R w n N c, reconstruct_weighted R w n N c, reconstruct_separate R w n N c⟩

theorem coordinates_reconstruction (c : OrbitCoordinates R w n N) :
    coordinateMap R w n N (reconstructionVector R w n N c) = c := by
  funext k q
  change coeff (flatten w n N ⟨k, representative w n N k q⟩).val (reconstruct R w n N c) = c k q
  exact (coeff_reconstruct R w n N c ⟨k, representative w n N k q⟩).trans
    (congrArg (c k) (funext fun o => Quotient.out_eq (q o)))

theorem coordinateMap_injective (hw : ∀ o, 0 < w o) :
    Function.Injective (coordinateMap R w n N) := by
  intro p q hpq
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  by_cases ha : Finsupp.weight (FiniteGreenAlphabetR3.weight w n) a = N
  · obtain ⟨z,hz⟩ := (exponentEquiv w n N hw).surjective ⟨a,ha⟩
    rcases z with ⟨k,z⟩
    have he := congrFun (congrFun hpq k) (fun o => orbit (z o))
    change coordinates R w n N p k _ = coordinates R w n N q k _ at he
    rw [coordinates_data, coordinates_data] at he
    have hz' : (flatten w n N ⟨k,z⟩).val = a := congrArg Subtype.val hz
    exact hz' ▸ he
  · rw [p.property.1.coeff_eq_zero a ha, q.property.1.coeff_eq_zero a ha]

/-- The exact weighted separately symmetric space is a product of finite
monomial-orbit coordinate blocks; completeness is derived from positive weights. -/
def coordinateEquiv (hw : ∀ o, 0 < w o) :
    space R w n N ≃ₗ[R] OrbitCoordinates R w n N :=
  LinearEquiv.ofBijective (coordinateMap R w n N)
    ⟨coordinateMap_injective R w n N hw,
      fun c => ⟨reconstructionVector R w n N c, coordinates_reconstruction R w n N c⟩⟩

theorem coordinateEquiv_data (hw : ∀ o, 0 < w o) (p : space R w n N)
    (k : Patterns w N) (a : ∀ o, Exponents n (k.val o).val) :
    coordinateEquiv R w n N hw p k (fun o => orbit (a o)) =
      coeff (flatten w n N ⟨k,a⟩).val p.val := coordinates_data R w n N p k a

end Feit.MultialphabetSymmetricCoordinatesR3
