import Feit.TypeA4PairBNQuotientR25
import Feit.TypeA4PairWeylLongestR25
import Feit.TypeA4PairRationalRootBaseR21

/-! The actual rational base support indexes the SAME constructed BN quotient.
Its Coxeter system is transported from the proved integral system; word products
and two attained minimum bounds preserve length. The literal quarter-turn square
supplies a longest element. Quotient sections and root-family transport are separate. -/
noncomputable section
namespace Feit.TypeA4PairBNCoxeterCoordinatesR25
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairRationalRootBaseR21 TypeA4PairBNQuotientR25
open TypeA4PairIntegralRootMatricesR21

attribute [local instance] rootFintype

def supportEquiv : Fin 8 ≃ base.support := by
  refine Equiv.ofBijective
    (fun i => (⟨basisRoot i, basisRoot_mem_support i⟩ : base.support)) ?_
  constructor
  · intro i j h
    exact basisRoot_injective (congrArg Subtype.val h)
  · intro r
    have h : r.val ∈ (support : Set Root) := r.property
    rw [support_coe] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Subtype.ext hi⟩

theorem supportEquiv_val (i : Fin 8) : (supportEquiv i).val = basisRoot i := rfl

theorem supportEquiv_symm_val (i : base.support) :
    basisRoot (supportEquiv.symm i) = i.val := by
  exact congrArg Subtype.val (supportEquiv.apply_symm_apply i)

def coxeterMatrix : CoxeterMatrix base.support :=
  TypeA4PairWeylCoxeterSystemR25.coxeterMatrix.reindex supportEquiv

variable (k : Type*) [CommRing k] [Nontrivial k]

def coxeterSystem : CoxeterSystem coxeterMatrix (subgroups k).W :=
  (TypeA4PairWeylCoxeterSystemR25.coxeterSystem.map
    (integralWeylEquiv k).symm).reindex supportEquiv

theorem coxeterSystem_simple (i : base.support) :
    (coxeterSystem k).simple i = simpleQuotient k (supportEquiv.symm i) := by
  apply (integralWeylEquiv k).injective
  change integralWeylEquiv k ((integralWeylEquiv k).symm
    (TypeA4PairWeylCoxeterSystemR25.coxeterSystem.simple (supportEquiv.symm i))) = _
  rw [MulEquiv.apply_symm_apply, TypeA4PairWeylCoxeterSystemR25.coxeterSystem_simple,
    integralWeylEquiv_simple]

theorem rational_simple_compat (i : base.support) :
    rationalWeylEquiv k ((coxeterSystem k).simple i) =
      RootPairing.weylGroup.ofIdx TypeA4PairRationalRootPairingR21.pairing i := by
  rw [coxeterSystem_simple, rationalWeylEquiv_simple]
  change RootPairing.weylGroup.ofIdx TypeA4PairRationalRootPairingR21.pairing
    (basisRoot (supportEquiv.symm i)) = _
  rw [supportEquiv_symm_val]

theorem wordProd_integral (a : List base.support) :
    integralWeylEquiv k ((coxeterSystem k).wordProd a) =
      TypeA4PairWeylCoxeterSystemR25.coxeterSystem.wordProd
        (a.map supportEquiv.symm) := by
  induction a with
  | nil => simp only [CoxeterSystem.wordProd_nil, map_one, List.map_nil]
  | cons i a ih =>
    simp only [List.map_cons, CoxeterSystem.wordProd_cons, map_mul,
      coxeterSystem_simple, integralWeylEquiv_simple, ih,
      TypeA4PairWeylCoxeterSystemR25.coxeterSystem_simple]

theorem length_eq (q : (subgroups k).W) :
    (coxeterSystem k).length q =
      TypeA4PairWeylCoxeterSystemR25.coxeterSystem.length (integralWeylEquiv k q) := by
  apply le_antisymm
  · obtain ⟨a, hred, ha⟩ :=
      TypeA4PairWeylCoxeterSystemR25.coxeterSystem.exists_isReduced (integralWeylEquiv k q)
    have he : (coxeterSystem k).wordProd (a.map supportEquiv) = q := by
      apply (integralWeylEquiv k).injective
      rw [wordProd_integral]
      have hm : (a.map supportEquiv).map supportEquiv.symm = a := by simp
      rw [hm]
      exact ha.symm
    have h := (coxeterSystem k).length_wordProd_le (a.map supportEquiv)
    rw [he, List.length_map] at h
    have hr := hred.eq
    rw [← ha] at hr
    rw [← hr] at h
    exact h
  · obtain ⟨a, hred, ha⟩ := (coxeterSystem k).exists_isReduced q
    have h := TypeA4PairWeylCoxeterSystemR25.coxeterSystem.length_wordProd_le
      (a.map supportEquiv.symm)
    rw [← wordProd_integral k a, ← ha, List.length_map] at h
    have hr := hred.eq
    rw [← ha] at hr
    rw [← hr] at h
    exact h

def longest : (subgroups k).W :=
  (integralWeylEquiv k).symm (TypeA4PairActualWeylR21.quarterTurnWeyl ^ 2)

theorem longest_integral : integralWeylEquiv k (longest k) =
    TypeA4PairActualWeylR21.quarterTurnWeyl ^ 2 :=
  (integralWeylEquiv k).apply_symm_apply _

theorem longest_length (q : (subgroups k).W) :
    (coxeterSystem k).length q ≤ (coxeterSystem k).length (longest k) := by
  rw [length_eq, length_eq, longest_integral]
  exact TypeA4PairWeylLongestR25.quarterTurnWeyl_sq_longest (integralWeylEquiv k q)

end Feit.TypeA4PairBNCoxeterCoordinatesR25
