import Feit.GeometricSourceProfileMultiplicityR8
import Feit.FinitePointLabelFiberSumR8
import Feit.ScalarLabelProjectiveCentralizerR6

/-! Exact original-label eigenvalue multiplicity for every genuine torus
profile. The SAME-psi orbit correspondence and the partition-size identity
are proved inputs to the count, not a spectral comparison assumption. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceProfileSpectrumR8
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceScalarFactorsR7
open GeometricSourceProfileCycleCoordinatesR7 GeometricSourceProfileMultiplicityR8
open SourceScalarDualOrbitsR5 BoundedPermutationOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (hpower : ∀ r : ℕ, 0 < r → Q ^ r ≠ 1 ∧ Q ^ r ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]
local instance torusFintype : Fintype (fixedTorus φ m) := Fintype.ofFinite _
local instance boundedFinite : Finite (BoundedOrbits (torusAutomorphism φ m).toEquiv n) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance boundedFintype : Fintype (BoundedOrbits (torusAutomorphism φ m).toEquiv n) := Fintype.ofFinite _

variable (alpha : ScalarLabels L φ m n)
  (gamma : Profile φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha))

theorem weighted_sum (f : fixedTorus φ m → ℕ) :
    (∑ i : Fin n, f (pointTuple F L p ψ φ Q hφ hQ hpower m hm n
      (profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma) i)) =
      ∑ x : fixedTorus φ m, (pointLabel L φ m n alpha x.val).card * f x := by
  rw [profile_sum]
  let eb := boundedOrbitEquiv F L p ψ φ Q hφ hQ m hm n
  rw [← Equiv.sum_comp eb]
  calc
    _ = ∑ o : BoundedOrbits (torusAutomorphism φ m).toEquiv n,
        (alpha.val o).card *
          ∑ y : {y : fixedTorus φ m // (Quotient.mk _ y : Orbits (torusAutomorphism φ m).toEquiv) = o.val}, f y.val := by
      apply Finset.sum_congr rfl
      intro o _
      rw [labelsEquiv_apply]
      congr 1
      have hc : (Quotient.mk _ (commonScalar F L p ψ φ Q hφ hQ hpower m hm n (eb o)) :
          Orbits (torusAutomorphism φ m).toEquiv) = o.val := by
        apply (scalarOrbitEquiv F L p ψ φ Q hφ hQ m hm).injective
        exact commonScalar_orbit F L p ψ φ Q hφ hQ hpower m hm n (eb o)
      let E := Equiv.subtypeEquivRight (fun y : fixedTorus φ m => show
        Equiv.Perm.SameCycle (torusAutomorphism φ m).toEquiv
          (commonScalar F L p ψ φ Q hφ hQ hpower m hm n (eb o)) y ↔
            (Quotient.mk _ y : Orbits (torusAutomorphism φ m).toEquiv) = o.val from by
          constructor
          · intro h; exact (Quotient.sound h.symm).trans hc
          · intro h; exact Quotient.exact (hc.trans h.symm))
      exact Fintype.sum_equiv E _ _ (fun _ => rfl)
    _ = ∑ x : fixedTorus φ m,
        (FinitePointPartitionLabelsR6.points (torusAutomorphism φ m).toEquiv alpha x).card * f x :=
      FinitePointLabelFiberSumR8.weighted_sum (torusAutomorphism φ m).toEquiv n alpha f
    _ = _ := by simp only [pointLabel_apply]

theorem multiplicity (x : Lˣ) :
    ProjectiveDiagonalCentralizerR6.multiplicity L (Fin n)
      (dualTuple φ m n
        (profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma)
        (factorScalar F L p ψ φ Q hφ hQ hpower m hm n
          (profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma))) x =
      weight L φ m n alpha x := by
  let mu := profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma
  let t := pointTuple F L p ψ φ Q hφ hQ hpower m hm n mu
  have hv (i : Fin n) : (t i).val =
      dualTuple φ m n mu (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu) i :=
    pointTuple_value F L p ψ φ Q hφ hQ hpower m hm n mu i
  by_cases hx : x ∈ fixedTorus φ m
  · let u : fixedTorus φ m := ⟨x,hx⟩
    have hh := weighted_sum F L p ψ φ Q hφ hQ hpower m hm n alpha gamma
      (fun y => if y=u then 1 else 0)
    have hs : (∑ i : Fin n, if t i=u then 1 else 0) = (pointLabel L φ m n alpha x).card := by
      simpa only [t, mu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hh
    have hc : ProjectiveDiagonalCentralizerR6.multiplicity L (Fin n)
        (dualTuple φ m n mu (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu)) x =
          Fintype.card {i : Fin n // t i = u} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun i => by
        rw [← hv]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
    exact hc.trans ((by simp only [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id] :
      Fintype.card {i : Fin n // t i = u} = ∑ i : Fin n, if t i=u then 1 else 0).trans hs)
  · have hz : IsEmpty {i : Fin n //
        dualTuple φ m n mu (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu) i=x} :=
      ⟨fun i => hx ((hv i.val).trans i.property ▸ (t i.val).property)⟩
    letI := hz
    change Fintype.card {i : Fin n //
      dualTuple φ m n mu (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu) i=x} = _
    rw [Fintype.card_eq_zero]
    unfold weight
    rw [pointLabel_outside L φ m n alpha x hx]
    rfl

end Feit.GeometricSourceProfileSpectrumR8
