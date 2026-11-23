import Feit.MultialphabetSymmetricBaseChangeR3
import Feit.MultialphabetHallLittlewoodBasisR3

/-! Naturality of the actual finite multialphabet Hall--Littlewood basis.
Both source and target bases are the proved constructions from the same
integral inputs. Polynomial coefficient maps send every source basis vector
to the target basis vector, and the exact basis coordinates commute with
that map. No preservation-of-basis hypothesis is used. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetHallLittlewoodBaseChangeR3
open MvPolynomial HallLittlewoodFractionR3
open MultialphabetHallLittlewoodBasisR3 MultialphabetSymmetricCoordinatesR3
open MultialphabetSymmetricBaseChangeR3

variable {O R S : Type*} [Fintype O] [DecidableEq O] [CommRing R] [CommRing S]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (f : O → Coeff →+* R) (φ : R →+* S)
  (w : O → ℕ) (n N : ℕ) (hw : ∀ o, 0 < w o)

@[simp] theorem map_basis (i : Index w n N) :
    mapCoefficients φ (basis h hb R f w n N hw i) =
      basis h hb S (fun o => φ.comp (f o)) w n N hw i := by
  apply Subtype.ext
  simp only [mapCoefficients_val, basis_val, map_prod, MvPolynomial.map_rename,
    SpecializedHallLittlewoodBasisR3.polynomial, MvPolynomial.map_map]

theorem mapped_expansion (p : space R w n N) :
    ∑ i : Index w n N, φ ((basis h hb R f w n N hw).repr p i) •
      basis h hb S (fun o => φ.comp (f o)) w n N hw i = mapCoefficients φ p := by
  have he := congrArg (mapCoefficients φ) ((basis h hb R f w n N hw).sum_repr p)
  simpa only [mapCoefficients_sum, mapCoefficients_smul, map_basis] using he

@[simp] theorem coefficients_map (p : space R w n N) (i : Index w n N) :
    (basis h hb S (fun o => φ.comp (f o)) w n N hw).repr (mapCoefficients φ p) i =
      φ ((basis h hb R f w n N hw).repr p i) := by
  rw [← mapped_expansion h hb f φ w n N hw p]
  exact congrFun ((basis h hb S (fun o => φ.comp (f o)) w n N hw).repr_sum_self _) i

end Feit.MultialphabetHallLittlewoodBaseChangeR3
