import Feit.TypeAOrderedToralTransportR10
import Feit.TypeAOldTorusRoundtripR10

/-! Both directions of series transport for the explicit SAME-U maps.
Every native torus projects to its old zero pair; every old pair has the
constructed lift whose zero pair is literally the supplied record. The
complete normalized character pairing is transported by the actual group
equivalence. This does not identify intrinsic product DL maps or invoke a
new Taylor/BDR input. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedToralSeriesR10
open Matrix PairedCyclicProductToralDomainR9 TypeAOrderedToralTransportR10
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0<k) (b : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀i j,D0.weight (v i)=D0.weight (v j)↔D0.weight i=D0.weight j)
  (H : Fin (r+1)→GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D0.weight L)
  (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1)
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : ClassicalBlockRationalDLInterfaceR7.PublishedSource F L p psi)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk b v hv H hH
local notation "W" => PairedWordDatum.raw P
local notation "R" => TypeAOrderedReturnIdentificationR10.identification
  F L p D0 r k hk b v hv H hH hcard hzero
local notation "oldPair" => TypeAOrderedTorusZeroR10.torusPair
  F L p D0 r k hk b v hv H hH

theorem column_of_old_pair (lower : Bool) (T : TorusPair L p W lower)
    (T0 : ClassicalBlockRationalDLInterfaceR7.TorusPair F L D0 lower)
    (hz : oldPair lower T hcard hzero=T0)
    (s : rationalDual L p W lower) (hs : s∈dualTorusPoints L p W lower T)
    (hs0 : (ReturnIdentification.dualEquiv R) lower s∈ClassicalBlockRationalDLInterfaceR7.dualTorusPoints F L D0 lower T0)
    (g : rationalGroup L p W lower) :
    toralColumn F L p D0 r k hk b v hv H hH hcard hzero psi U lower T
      (dualCharacter F L p D0 r k hk b v hv H hH hcard hzero psi U lower T ⟨s,hs⟩) g =
    U.toralColumn D0 lower T0 (U.dualCharacter D0 lower T0 ⟨(ReturnIdentification.dualEquiv R) lower s,hs0⟩)
      ((ReturnIdentification.primalEquiv R) lower g) := by
  subst T0
  exact column_dualCharacter F L p D0 r k hk b v hv H hH hcard hzero psi U lower T
    (⟨s,hs⟩ : dualTorusPoints L p W lower T) g

theorem old_imp_series (lower : Bool) (s : rationalDual L p W lower)
    (beta : Irr (ClassicalBlockRationalDLInterfaceR7.rationalGroup F L D0 lower))
    (betaR : Irr (rationalGroup L p W lower))
    (hbeta : ∀g,betaR g=beta ((ReturnIdentification.primalEquiv R) lower g))
    (hmem : beta∈ClassicalBlockRationalDLInterfaceR7.series p psi U D0 lower
      ((ReturnIdentification.dualEquiv R) lower s)) :
    betaR∈series F L p D0 r k hk b v hv H hH hcard hzero psi U lower s := by
  obtain ⟨T0,hs0,hinner⟩ := hmem
  let T := TypeAOldTorusReturnLiftR10.liftedPair F L p D0 r k hk b v hv H hH hcard lower T0
  have hz : oldPair lower T hcard hzero=T0 :=
    TypeAOldTorusRoundtripR10.zeroPair_liftedPair F L p D0 r k hk b v hv H hH
      hcard hzero lower T0
  have hs : s∈dualTorusPoints L p W lower T :=
    (TypeAOldTorusReturnLiftR10.dual_mem_iff F L p D0 r k hk b v hv H hH
      hcard hzero lower T0 s).mpr hs0
  refine ⟨T,hs,?_⟩
  have hc (g : rationalGroup L p W lower) :=
    column_of_old_pair F L p D0 r k hk b v hv H hH hcard hzero psi U lower T T0 hz s hs hs0 g
  simp_rw [hc,hbeta]
  have hpair := VirtualFiberProduct.pairing_comp_equiv
    ((ReturnIdentification.primalEquiv R) lower)
    (fun g=>(U.toralColumn D0 lower T0
      (U.dualCharacter D0 lower T0 ⟨(ReturnIdentification.dualEquiv R) lower s,hs0⟩) g : ℂ))
    (fun g=>(beta g : ℂ))
  exact fun hz0 => hinner (hpair.symm.trans hz0)

theorem mem_series_iff (lower : Bool) (s : rationalDual L p W lower)
    (beta : Irr (ClassicalBlockRationalDLInterfaceR7.rationalGroup F L D0 lower))
    (betaR : Irr (rationalGroup L p W lower))
    (hbeta : ∀g,betaR g=beta ((ReturnIdentification.primalEquiv R) lower g)) :
    betaR∈series F L p D0 r k hk b v hv H hH hcard hzero psi U lower s ↔
    beta∈ClassicalBlockRationalDLInterfaceR7.series p psi U D0 lower
      ((ReturnIdentification.dualEquiv R) lower s) :=
  ⟨series_imp_old F L p D0 r k hk b v hv H hH hcard hzero psi U lower s beta betaR hbeta,
    old_imp_series F L p D0 r k hk b v hv H hH hcard hzero psi U lower s beta betaR hbeta⟩

end Feit.TypeAOrderedToralSeriesR10
