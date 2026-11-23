import Feit.LatticeReductionGalois
import Feit.IntegralLineTwist

/-! An actual coefficient-semilinear return whose residue automorphism is the
identity preserves every actual reduction coefficient. The same integral
lattice supports a unit-valued line twist. Only comparison of the transported
lattice with that chosen lattice invokes the explicit Serre 32 input. -/

noncomputable section
namespace Feit.StableIntegralLattice

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

universe u
variable {O F k G V : Type u} [CommRing O] [IsDomain O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [FiniteDimensional F V]
  {ρ : Representation F G V}

omit [IsDomain O] [Finite G] [FiniteDimensional F V] in
def residueIdentityModuleEquiv (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T] :
    T ≃ₛₗ[RingHomClass.toRingHom (MonoidAlgebra.mapRingEquiv G (RingEquiv.refl k))] T where
  __ := AddEquiv.refl T
  map_smul' a t := by
    have ha : MonoidAlgebra.mapRingEquiv G (RingEquiv.refl k) a = a := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single g a => simp only [MonoidAlgebra.mapRingEquiv_single, RingEquiv.refl_apply]
    change a • t = MonoidAlgebra.mapRingEquiv G (RingEquiv.refl k) a • t
    rw [ha]

/-- Every actual simple reduction coefficient is invariant under an integral
line return induced by a residue-trivial coefficient automorphism. -/
theorem reductionMultiplicity_inertia_return
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (ℓ : G →* Oˣ)
    (α : O ≃+* O) (γ : F ≃+* F)
    (hOF : ∀ r : O, γ (algebraMap O F r) = algebraMap O F (α r))
    (hfix : ∀ r : O, algebraMap O k (α r) = algebraMap O k r)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (he : ∀ g x, e (ρ g x) = algebraMap O F (ℓ g : O) • ρ g (e x))
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T]
    [IsSimpleModule (MonoidAlgebra k G) T] :
    (L.unitTwist ℓ).reductionMultiplicity (k := k) T =
      L.reductionMultiplicity (k := k) T := by
  exact (reductionMultiplicity_eq_of_semilinear α γ (RingEquiv.refl k) hOF
    (fun r => (hfix r).symm) system h L (L.unitTwist ℓ) e he
    (residueIdentityModuleEquiv T)).symm

end Feit.StableIntegralLattice
