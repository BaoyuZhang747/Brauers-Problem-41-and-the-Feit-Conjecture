import Feit.OrdinaryFiniteCharacterExpansionR6
import Feit.OrdinaryVirtualExpansionR2

/-! Signed coordinates in a genuine finite basis and their evaluation in
actual irreducible characters. Orthogonality proves inversion, and genuine
semisimple character expansion proves inversion on every representation
when the actual irreducible family is exhaustive. No characteristic-map,
Harish-Chandra, polynomial-comparison, or isometry premise occurs. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SignedCharacterCoordinatesR6

variable {G I V : Type} [Group G] [Finite G] [Fintype I]
  [AddCommGroup V] [Module ℂ V]
  (b : Module.Basis I ℂ V) (rho : I → Irr G) (eps : I → ℂ)

def evaluation : V →ₗ[ℂ] (G → ℂ) where
  toFun P g := ∑ i, (eps i * b.repr P i) * rho i g
  map_add' P Q := by
    funext g
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z P := by
    funext g
    simp [Finset.mul_sum, mul_left_comm, mul_assoc]

def coordinates : (G → ℂ) →ₗ[ℂ] V where
  toFun f := ∑ i, (eps i * characterInnerProduct (rho i) f) • b i
  map_add' f g := by
    have hp (i : I) : characterInnerProduct (rho i) (f+g) =
        characterInnerProduct (rho i) f + characterInnerProduct (rho i) g := by
      unfold characterInnerProduct
      simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    simp only [hp, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' z f := by
    have hp (i : I) : characterInnerProduct (rho i) (z • f) =
        z * characterInnerProduct (rho i) f :=
      characterInnerProduct_const_mul_right (rho i) f z
    simp only [hp, RingHom.id_apply, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring

theorem coordinates_repr (f : G → ℂ) (i : I) :
    b.repr (coordinates b rho eps f) i = eps i * characterInnerProduct (rho i) f := by
  simp [coordinates, Finsupp.single_apply]

theorem evaluation_pairing (hinj : Function.Injective rho) (P : V) (i : I) :
    characterInnerProduct (rho i) (evaluation b rho eps P) = eps i * b.repr P i :=
  OrdinaryFiniteCharacterExpansionR6.pairing_sum rho hinj
    (fun j => eps j * b.repr P j) i

theorem coordinates_evaluation (hinj : Function.Injective rho)
    (heps : ∀ i, eps i * eps i = 1) (P : V) :
    coordinates b rho eps (evaluation b rho eps P) = P := by
  apply b.repr.injective
  ext i
  rw [coordinates_repr, evaluation_pairing b rho eps hinj, ← mul_assoc, heps, one_mul]

theorem evaluation_injective (hinj : Function.Injective rho)
    (heps : ∀ i, eps i * eps i = 1) : Function.Injective (evaluation b rho eps) :=
  Function.LeftInverse.injective (coordinates_evaluation b rho eps hinj heps)

theorem coordinates_irreducible (hinj : Function.Injective rho) (j : I) :
    coordinates b rho eps (rho j) = eps j • b j := by
  apply b.repr.injective
  ext i
  rw [coordinates_repr]
  simp only [OrdinaryFiniteCharacterExpansionR6.irreducible_pairing, hinj.eq_iff]
  by_cases hij : j=i
  · subst i
    simp
  · simp [hij, Ne.symm hij]

theorem evaluation_coordinates_irreducible (hinj : Function.Injective rho)
    (heps : ∀ i, eps i * eps i = 1) (j : I) :
    evaluation b rho eps (coordinates b rho eps (rho j)) = rho j := by
  rw [coordinates_irreducible b rho eps hinj]
  funext g
  simp [evaluation, Finsupp.single_apply, ← mul_assoc, heps]

theorem evaluation_coordinates_virtual (hinj : Function.Injective rho)
    (hsurj : Function.Surjective rho) (heps : ∀ i, eps i * eps i = 1)
    (v : VirtualCharacter G) :
    evaluation b rho eps (coordinates b rho eps (VirtualCharacter.character v)) =
      VirtualCharacter.character v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [VirtualCharacter.character_add, map_add, hv, hw]
  | single chi z =>
    obtain ⟨j,rfl⟩ := hsurj chi
    rw [VirtualCharacter.character_single]
    change evaluation b rho eps (coordinates b rho eps ((z:ℂ) • (rho j : G → ℂ))) = _
    rw [map_smul, map_smul, evaluation_coordinates_irreducible b rho eps hinj heps]
    rfl

theorem evaluation_coordinates_representation (hinj : Function.Injective rho)
    (hsurj : Function.Surjective rho) (heps : ∀ i, eps i * eps i = 1)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (R : Representation ℂ G W) :
    evaluation b rho eps (coordinates b rho eps R.character) = R.character := by
  obtain ⟨v,hv⟩ := OrdinaryVirtualExpansionR2.exists_virtual_character R
  rw [← hv]
  exact evaluation_coordinates_virtual b rho eps hinj hsurj heps v

end Feit.SignedCharacterCoordinatesR6
