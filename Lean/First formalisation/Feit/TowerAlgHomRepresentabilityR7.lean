import Feit.NoncommutativeScalarTowerR7

/-! Two actual commutative algebras with a natural equivalence of their
algebra-map functors are isomorphic. The inverse algebra maps are explicitly
obtained by evaluating the equivalence at their identity maps. -/

noncomputable section
namespace Feit.TowerAlgHomRepresentabilityR7
universe u
variable (F K R S : Type u) [CommRing F] [CommRing K] [Algebra F K]
  [CommRing R] [Algebra F R] [Algebra K R] [IsScalarTower F K R]
  [CommRing S] [Algebra F S] [Algebra K S] [IsScalarTower F K S]
  (E : ∀ (A : Type u) [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A],
    (R →ₐ[K] A) ≃ (S →ₐ[K] A))
  (hE : ∀ (A C : Type u) [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]
    [CommRing C] [Algebra F C] [Algebra K C] [IsScalarTower F K C]
    (f : R →ₐ[K] A) (g : A →ₐ[K] C), E C (g.comp f)=g.comp (E A f))

def forward : R →ₐ[K] S := (E S).symm (AlgHom.id K S)
def backward : S →ₐ[K] R := E R (AlgHom.id K R)

include hE in
theorem backward_forward : (backward F K R S E).comp (forward F K R S E)=AlgHom.id K R := by
  apply (E R).injective
  rw [hE S R,show E S (forward F K R S E)=AlgHom.id K S from (E S).apply_symm_apply _]
  rfl

include hE in
theorem forward_backward : (forward F K R S E).comp (backward F K R S E)=AlgHom.id K S := by
  have hn := hE R S (AlgHom.id K R) (forward F K R S E)
  change E S (forward F K R S E)=(forward F K R S E).comp (backward F K R S E) at hn
  rw [show E S (forward F K R S E)=AlgHom.id K S from (E S).apply_symm_apply _] at hn
  exact hn.symm

def equiv : R ≃ₐ[K] S :=
  AlgEquiv.ofAlgHom (forward F K R S E) (backward F K R S E)
    (forward_backward F K R S E hE) (backward_forward F K R S E hE)

theorem equiv_toAlgHom : (equiv F K R S E hE).toAlgHom=forward F K R S E := rfl

theorem equiv_symm_toAlgHom : (equiv F K R S E hE).symm.toAlgHom=backward F K R S E := rfl

end Feit.TowerAlgHomRepresentabilityR7
