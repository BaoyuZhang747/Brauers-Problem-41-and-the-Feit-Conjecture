import Feit.TypeAOldTorusFractionDataR11
import Feit.TypeANativeRootPropagationR11
import Feit.TypeANativePrimalCoordinatesR11
import Feit.TypeAOrderedTorusZeroEquivR10
import Feit.SignedTorsionInversePowerR11
import Feit.ProjectiveRootNumeratorR11

/-! Constructive fractional representatives for every actual torus of the
ordered native word. SAME-psi roots come from the old zero torus, then
local field automorphisms propagate them. Each local projective equality
gives one common integer scalar, including the distinct closing sign.
No old source map or toral evaluation input occurs in this construction. -/
noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedTorusFractionDataR11
open Matrix PairedCyclicProductToralDomainR9 ProjectiveDiagonalCentralizerR6
open SignedPrimeTorusDenominatorR8
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0<k) (sgn : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀i j,D0.weight (v i)=D0.weight (v j)↔D0.weight i=D0.weight j)
  (H : Index r→GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D0.weight L)
  (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1)
  (psi : SourceFiniteFieldConventionR5.Convention L p)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P

include hcard hzero in
theorem exists_zero_representative (lower : Bool) (T : TorusPair L p W lower)
    (s : dualTorusPoints L p W lower T) :
    ∃ (h : ℕ) (xi : Lˣ) (a : Fin D0.n→ℤ),
      0<h ∧ h.Coprime p ∧ (psi xi).val=SignedComplexRootsR4.root (h:ℤ) ∧
      s.val.val 0=ProjGenLinGroup.mk (T.dualConjugator 0*
        diagonalUnit L (Fin D0.n) (fun i=>xi^a i)*(T.dualConjugator 0)⁻¹) := by
  let T0 := TypeAOrderedTorusZeroR10.torusPair F L p D0 r k hk sgn v hv H hH lower T hcard hzero
  let s0 := TypeAOrderedTorusZeroEquivR10.dualEquiv F L p D0 r k hk sgn v hv H hH hcard hzero lower T s
  obtain ⟨h,xi,a,hh,hcop,hpsi,hs⟩ := TypeAOldTorusFractionDataR11.exists_representative
    F L D0 lower T0 p (k*(r+1)) (Nat.mul_pos hk (Nat.succ_pos r)) psi hcard s0
  refine ⟨h,xi,a,hh,hcop,hpsi,?_⟩
  rw [←TypeAOrderedTorusZeroEquivR10.dualEquiv_zero
    F L p D0 r k hk sgn v hv H hH hcard hzero lower T s]
  exact hs

include hcard hzero in
theorem exists_fraction_data (lower : Bool) (T : TorusPair L p W lower)
    (s : dualTorusPoints L p W lower T) (t : torusPoints L p W lower T) :
    ∃ (h : ℕ) (xi : Lˣ) (a b : Index r→Fin D0.n→ℤ) (c : Index r→ℤ)
      (u : Index r→Fin D0.n→Lˣ),
      0<h ∧ h.Coprime p ∧ (psi xi).val=SignedComplexRootsR4.root (h:ℤ) ∧
      (∀j i,signedPrimePower p (MatrixData.step (WordDatum.toMatrixData W) j)
        (MatrixData.graph (WordDatum.toMatrixData W) j)*a (next r j) (T.permutation j i)-a j i=
        (h:ℤ)*b j i+c j) ∧
      (∀j,s.val.val j=ProjGenLinGroup.mk (T.dualConjugator j*
        diagonalUnit L (Fin D0.n) (fun i=>xi^a j i)*(T.dualConjugator j)⁻¹)) ∧
      (∀j,t.val.val j=T.primalConjugator j*diagonalUnit L (Fin D0.n) (u j)*
        (T.primalConjugator j)⁻¹) ∧ (∀j,∏i,u j i=1) := by
  obtain ⟨h,xi,a0,hh,hcop,hpsi,h0⟩ := exists_zero_representative
    F L p D0 r k hk sgn v hv H hH hcard hzero psi lower T s
  have horder : orderOf xi=h := ProjectiveRootNumeratorR11.order_of_source_root L p h hh psi xi hpsi
  have hxi : xi^(h:ℤ)=1 := by
    rw [←horder,zpow_natCast,pow_orderOf_eq_one]
  have hInv (j : Index r) : ∃z : ℤ,∀a : ℤ,(xi^(z*a))^
      (signedPrimePower p (MatrixData.step (WordDatum.toMatrixData W) j)
        (MatrixData.graph (WordDatum.toMatrixData W) j))=xi^a :=
    SignedTorsionInversePowerR11.inverse_power p _ h _ hcop xi hxi
  obtain ⟨a,ha⟩ := TypeANativeRootPropagationR11.all_representatives
    L p W lower T xi s hInv ⟨a0,h0⟩
  have hlocal (j : Index r) : ∃c : ℤ,∃b : Fin D0.n→ℤ,∀i,
      signedPrimePower p (MatrixData.step (WordDatum.toMatrixData W) j)
        (MatrixData.graph (WordDatum.toMatrixData W) j)*a (next r j) (T.permutation j i)-a j i=
        (h:ℤ)*b i+c :=
    ProjectiveRootNumeratorR11.common_constant (Fin D0.n) L ⟨0,D0.positive⟩ h xi horder _ _
      (TypeANativeRootPropagationR11.local_projective_equality L p W lower T xi s a ha j)
  choose c b hb using hlocal
  obtain ⟨u,hu,hp⟩ := TypeANativePrimalCoordinatesR11.exists_coordinates L p W lower T t
  exact ⟨h,xi,a,b,c,u,hh,hcop,hpsi,hb,ha,hu,hp⟩

end Feit.TypeAOrderedTorusFractionDataR11
