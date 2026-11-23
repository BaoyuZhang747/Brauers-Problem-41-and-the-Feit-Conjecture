import Feit.HallLittlewoodSchurTriangularityR3
import Feit.SpecializedHallLittlewoodBasisR3

/-! Actual finite Schur vectors span over every commutative coefficient ring.
The proof maps the literal integral HL-minus-Schur expansion, and uses the
already constructed specialized HL basis. Consequently actual linear
functionals agree on all polynomials when they agree on these Schur vectors.
No freely supplied Schur basis or functional identity is a published input. -/

noncomputable section
namespace Feit.FiniteSchurSpanningR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 FiniteShapeDominanceR3 TriangularBasisChangeR3
open SymmetricMonomialOrbitCoordinatesR3

variable {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (n d : ℕ)

def coefficientMap : space A n d →ₛₗ[f] space R n d where
  toFun := mapCoefficients A f
  map_add' p q := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c p := by
    apply Subtype.ext
    change MvPolynomial.map f (c • p.val) = f c • MvPolynomial.map f p.val
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]

@[simp] theorem coefficientMap_schur (μ : Shapes n d) :
    coefficientMap f n d (schurVector A n d μ) = schurVector R n d μ := by
  apply Subtype.ext
  exact FiniteJacobiTrudiR3.map_jacobiTrudi (Fin n) A f (rows μ)

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h)

include ht in
theorem integral_vector_mem_schur_span (μ : Shapes n d) :
    vector h μ ∈ Submodule.span Coeff (Set.range (schurVector Coeff n d)) := by
  let T := Submodule.span Coeff (Set.range (schurVector Coeff n d))
  have hle : lowerSpan (R:=Coeff) StrictDominance (schurVector Coeff n d) μ ≤ T := by
    apply Submodule.span_mono
    rintro _ ⟨ν, _, rfl⟩
    exact ⟨ν, rfl⟩
  have hs : schurVector Coeff n d μ ∈ T := Submodule.subset_span ⟨μ, rfl⟩
  simpa only [sub_add_cancel] using T.add_mem (hle (ht n d μ)) hs

omit f in
include hb ht in
theorem span_eq_top (φ : Coeff →+* R) :
    Submodule.span R (Set.range (schurVector R n d)) = ⊤ := by
  let T := Submodule.span R (Set.range (schurVector R n d))
  have hmap : Submodule.span Coeff (Set.range (schurVector Coeff n d)) ≤
      Submodule.comap (coefficientMap φ n d) T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨μ, rfl⟩
    change coefficientMap φ n d (schurVector Coeff n d μ) ∈ T
    rw [coefficientMap_schur]
    exact Submodule.subset_span ⟨μ, rfl⟩
  apply top_unique
  rw [← (SpecializedHallLittlewoodBasisR3.basis h hb φ n d).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨μ, rfl⟩
  rw [SpecializedHallLittlewoodBasisR3.basis_apply]
  exact hmap (integral_vector_mem_schur_span n d h ht μ)

omit f in
include hb ht in
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M]
    (φ : Coeff →+* R) (u v : space R n d →ₗ[R] M)
    (huv : ∀ μ, u (schurVector R n d μ) = v (schurVector R n d μ)) : u = v := by
  apply LinearMap.ext_on_range (span_eq_top n d h hb ht φ)
  exact huv

end Feit.FiniteSchurSpanningR6
