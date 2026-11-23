import Feit.TypeA4PairRationalWeylR21
import Feit.TypeA4PairTorusWeylSurjectionR23

/-! The integral and rational Weyl groups act faithfully on the SAME original
root index and have the same reflection-permutation image. The resulting
equivalence preserves those permutations and the original simple generators.
No abstract recognition or supplied comparison is used. -/
noncomputable section
namespace Feit.TypeA4PairIntegralRationalWeylEquivalenceR25
open TypeA4PairRootDatumR21 TypeA4PairRationalRootPairingR21

theorem rational_permutation_injective :
    Function.Injective pairing.weylGroupToPerm := by
  intro x y h
  apply TypeA4PairRationalWeylR21.weight_injective
  apply basis.ext'
  intro i
  have hv (w : pairing.weylGroup) :
      TypeA4PairRationalWeylR21.weight w (basis i) =
        pairing.root (pairing.weylGroupToPerm w (basisRoot i)) := by
    rw [← rootQ_basisRoot]
    exact pairing.weylGroup_apply_root w (basisRoot i)
  exact (hv x).trans ((congrArg
    (fun p : Equiv.Perm Root => pairing.root (p (basisRoot i))) h).trans (hv y).symm)

theorem permutation_ranges_eq :
    datum.weylGroupToPerm.range = pairing.weylGroupToPerm.range := by
  rw [RootPairing.range_weylGroupToPerm, RootPairing.range_weylGroupToPerm]
  rfl

def rationalPermutationEquiv : pairing.weylGroup ≃* pairing.weylGroupToPerm.range :=
  MonoidHom.ofInjective rational_permutation_injective

def weylEquiv : datum.weylGroup ≃* pairing.weylGroup :=
  (TypeA4PairTorusWeylSurjectionR23.weylPermutationEquiv.trans
    (MulEquiv.subgroupCongr permutation_ranges_eq)).trans rationalPermutationEquiv.symm

theorem weylEquiv_permutation (w : datum.weylGroup) :
    pairing.weylGroupToPerm (weylEquiv w) = datum.weylGroupToPerm w := by
  exact MonoidHom.apply_ofInjective_symm rational_permutation_injective
    (MulEquiv.subgroupCongr permutation_ranges_eq
      (TypeA4PairTorusWeylSurjectionR23.weylPermutationEquiv w))

theorem weylEquiv_simple (i : Fin 8) :
    weylEquiv (TypeA4PairActualWeylR21.simpleWeyl i) =
      TypeA4PairRationalWeylR21.simpleWeyl i := by
  apply rational_permutation_injective
  rw [weylEquiv_permutation]
  rfl

end Feit.TypeA4PairIntegralRationalWeylEquivalenceR25
