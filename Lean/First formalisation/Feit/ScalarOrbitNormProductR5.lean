import Feit.ScalarOrbitDeterminantNormR5
import Feit.BoundedOrbitFixedPointSumR3
import Feit.FiniteSupportFiberSumR3

/-! A product over a finite actual SameCycle fiber is the minimal-period norm.
The enumeration is proved bijective using injectivity below the minimal period
and the previously proved full-fiber cardinality. A finitely supported product
then regroups into these norms. There is no supplied orbit-product identity.
-/

noncomputable section
open scoped BigOperators
namespace Feit.ScalarOrbitNormProductR5
open Function BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3
open FiniteTorusCharacterFourierR3 FiniteTorusNormR3 ScalarOrbitDeterminantNormR5

variable {T : Type*} [CommGroup T] (φ : MulAut T)

def orbitFinMap (o : Orbits φ.toEquiv) :
    Fin (minimalPeriod φ o.out) → {x : T // Quotient.mk _ x = o} := fun i =>
  ⟨(φ ^ i.val) o.out, by
    have hs : Equiv.Perm.SameCycle φ.toEquiv o.out ((φ ^ i.val) o.out) := by
      have hc : (φ.toEquiv : T → T) = (φ : T → T) := rfl
      simpa only [aut_pow_apply, Equiv.Perm.coe_pow, hc] using
        (Equiv.Perm.SameCycle.rfl (f := φ.toEquiv) (x := o.out)).pow_right (n := i.val)
    exact (Quotient.sound hs).symm.trans (Quotient.out_eq o)⟩

theorem orbitFinMap_injective (o : Orbits φ.toEquiv) :
    Injective (orbitFinMap φ o) := by
  intro i j hij
  apply Fin.ext
  apply iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
  have h := congrArg Subtype.val hij
  simpa only [orbitFinMap, aut_pow_apply] using h

def orbitFinEquiv (o : Orbits φ.toEquiv)
    [Fintype {x : T // Quotient.mk _ x = o}] :
    Fin (minimalPeriod φ o.out) ≃ {x : T // Quotient.mk _ x = o} :=
  Equiv.ofBijective (orbitFinMap φ o)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨orbitFinMap_injective φ o, by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orbit_fiber_card]
        change orbitDegree φ.toEquiv (Quotient.mk _ o.out) = orbitDegree φ.toEquiv o
        rw [Quotient.out_eq]⟩)

theorem prod_fiber_eq_orbitNorm (o : Orbits φ.toEquiv)
    [Fintype {x : T // Quotient.mk _ x = o}] :
    (∏ x : {x : T // Quotient.mk _ x = o}, x.val) = (orbitNorm φ o).val := by
  classical
  have hn : orbitNorm φ o = pointNorm φ o.out := by
    rw [← orbitNorm_mk, Quotient.out_eq]
  rw [hn]
  change _ = normProduct φ (minimalPeriod φ o.out) o.out
  calc
    _ = ∏ i : Fin (minimalPeriod φ o.out), (φ ^ i.val) o.out :=
      (Fintype.prod_equiv (orbitFinEquiv φ o) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simpa only [normProduct] using
        (Fin.prod_univ_eq_prod_range (fun i => (φ ^ i) o.out) (minimalPeriod φ o.out))

theorem prod_supported_eq_norms (f : Orbits φ.toEquiv → ℕ)
    [Fintype (FiniteSupportFiberSumR3.Source (Quotient.mk _) f)]
    [Fintype (FiniteSupportFiberSumR3.Target f)] :
    (∏ x : FiniteSupportFiberSumR3.Source (Quotient.mk _) f,
      x.val ^ f (Quotient.mk _ x.val)) =
      ∏ q : FiniteSupportFiberSumR3.Target f, (orbitNorm φ q.val).val ^ f q.val := by
  classical
  calc
    _ = ∏ x : (Σ q : FiniteSupportFiberSumR3.Target f,
        FiniteSupportFiberSumR3.Fiber (Quotient.mk _) q.val), x.2.val ^ f x.1.val :=
      (Fintype.prod_equiv (FiniteSupportFiberSumR3.fiberEquiv (Quotient.mk _) f)
        _ _ (fun x => by
          change x.2.val ^ f x.1.val = x.2.val ^ f (Quotient.mk _ x.2.val)
          rw [x.2.property])).symm
    _ = ∏ q : FiniteSupportFiberSumR3.Target f,
        ∏ x : FiniteSupportFiberSumR3.Fiber (Quotient.mk _) q.val, x.val ^ f q.val :=
      Fintype.prod_sigma _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro q _
      rw [Finset.prod_pow, prod_fiber_eq_orbitNorm]

end Feit.ScalarOrbitNormProductR5
