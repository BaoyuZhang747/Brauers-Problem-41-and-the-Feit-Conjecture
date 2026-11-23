import Feit.ClassicalConcreteToralNaturalityR8
import Feit.ClassicalConcreteToralCompatibilityR8
import Feit.ClassicalConcreteTorusEquivalenceR8
import Feit.ClassicalConcreteTorusInverseR8
import Feit.VirtualFiberProductTransport

/-! Actual two-way upper rational-series transport through the same Cp/Cd
maps. The torus/character comparisons are derived. The exact registered old
toral-column naturality and existing toral evaluation remain explicit.
Root registration: resume8-concrete-toral-naturality-input-registration.json,
SHA256 5b9a7b3e4943a4b0edb668cda0e7c5f7dde54b11f01ab7d0922e060c5b7ed3c4.
No lower-Levi induction or Green identification is inferred. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteSeriesTransportR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalToralDualityEvaluationInterfaceR7 ClassicalConcreteToralNaturalityR8
open ClassicalConcreteTorusTransportR8 ClassicalConcreteTorusPointsR8
open ClassicalConcreteTorusEquivalenceR8 ClassicalConcreteTorusInverseR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (ell : ℕ) [hPrime : Fact ell.Prime] [hChar : CharP L ell]
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (U : PublishedSource F L ell psi)
  (hEval : ToralDualityEvaluationInput F L ell psi U)
  (hNat : ToralColumnNaturalityInput F L ell psi U)
  (D : BlockDatum F L) (p : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
  (hw : ∀i j,w (p i)=w (p j) ↔ w i=w j)
  (re rp : Equiv.Perm (Fin D.n))
  (he : re*D.permutation*re⁻¹=D.permutation⁻¹) (hp : rp*p*rp⁻¹=p⁻¹)
  (C : GeneralLinearGroup (Fin D.n) L)
  (hC : permutationUnit L D.permutation*matrixAction L (qFrobeniusEquiv F L) D.graph C=
    C*permutationUnit L p)
local notation "Ds" => ClassicalBlockConcreteDatumR7.blockDatum F L D.n D.positive p D.graph w hw
local notation "TT" => transportTorus F L D p w hw re rp he hp C hC
local notation "E" => primalEquiv F L D p w hw C hC
local notation "Ed" => dualEquiv F L D p w hw re rp he hp C hC

include hPrime hChar hEval hNat in
theorem column_pairing (T : TorusPair F L Ds false)
    (s : dualTorusPoints F L Ds false T) (chi : Irr (rationalGroup F L D false)) :
    characterInnerProduct
      (fun g => (U.toralColumn D false (TT T)
        (U.dualCharacter D false (TT T)
          (dualTorusMap F L D p w hw re rp he hp C hC T s)) g : ℂ))
      (fun g => chi g)=
    characterInnerProduct
      (fun g => (U.toralColumn Ds false T (U.dualCharacter Ds false T s) g : ℂ))
      (fun g => VirtualFiberProduct.pullbackIrr E chi g) := by
  let f : rationalGroup F L D false → ℂ := fun g =>
    (U.toralColumn D false (TT T)
      (U.dualCharacter D false (TT T)
        (dualTorusMap F L D p w hw re rp he hp C hC T s)) g : ℂ)
  have hf (g : rationalGroup F L Ds false) : f (E g)=
      (U.toralColumn Ds false T (U.dualCharacter Ds false T s) g : ℂ) := by
    have h := hNat inferInstance (Fact.out : ell.Prime) inferInstance D p w hw re rp he hp C hC T
      (U.dualCharacter D false (TT T)
        (dualTorusMap F L D p w hw re rp he hp C hC T s)) g
    rw [ClassicalConcreteToralCompatibilityR8.character_square
      F L ell psi U hEval D p w hw re rp he hp C hC T s] at h
    exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) h
  calc
    characterInnerProduct f (fun g => chi g)=
        characterInnerProduct (fun g => f (E g)) (fun g => chi (E g)) :=
      (VirtualFiberProduct.pairing_comp_equiv E f (fun g => chi g)).symm
    _ = _ := by
      congr 1
      · funext g
        exact hf g
      · funext g
        exact (VirtualFiberProduct.pullbackIrr_apply E chi g).symm

theorem dual_torus_iff (T : TorusPair F L Ds false) (s : rationalDual F L Ds false) :
    Ed s∈dualTorusPoints F L D false (TT T) ↔ s∈dualTorusPoints F L Ds false T := by
  exact projective_torus_conjugation_iff L D.n
    (MatrixInverseDualConjugacyR8.dualMatrix (Fin D.n) L re rp C)
    (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator) s.val

include hPrime hChar hEval hNat in
theorem series_iff (s : rationalDual F L Ds false)
    (chi : Irr (rationalGroup F L D false)) :
    VirtualFiberProduct.pullbackIrr E chi∈series ell psi U Ds false s ↔
      chi∈series ell psi U D false (Ed s) := by
  constructor
  · rintro ⟨T,hs,hpair⟩
    have hs' := (dual_torus_iff F L D p w hw re rp he hp C hC T s).mpr hs
    refine ⟨TT T,hs',?_⟩
    exact (column_pairing F L ell psi U hEval hNat D p w hw re rp he hp C hC T ⟨s,hs⟩ chi).trans_ne hpair
  · rintro ⟨T,hs,hpair⟩
    obtain ⟨T,rfl⟩ := (pairEquiv F L D p w hw re rp he hp C hC).surjective T
    have hs' := (dual_torus_iff F L D p w hw re rp he hp C hC T s).mp hs
    refine ⟨T,hs',?_⟩
    exact (column_pairing F L ell psi U hEval hNat D p w hw re rp he hp C hC T ⟨s,hs'⟩ chi).symm.trans_ne hpair

include hPrime hChar hEval hNat in
theorem series_symm_iff (s : rationalDual F L D false)
    (chi : Irr (rationalGroup F L D false)) :
    chi∈series ell psi U D false s ↔
      VirtualFiberProduct.pullbackIrr E chi∈series ell psi U Ds false ((Ed).symm s) := by
  simpa only [MulEquiv.apply_symm_apply] using
    (series_iff F L ell psi U hEval hNat D p w hw re rp he hp C hC ((Ed).symm s) chi).symm
end Feit.ClassicalConcreteSeriesTransportR8
