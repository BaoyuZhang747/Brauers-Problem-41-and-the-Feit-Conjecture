import Feit.TypeAOrderedTorusZeroEquivR10
import Feit.VirtualFiberProductTransport

/-! Transport the SAME old U to each actual ordered product torus through
the proved coordinate-zero maps. These are explicit transported maps, not
an assertion that they are the intrinsic published product DL maps. The
series implication below is finite group transport only. No source input,
Taylor comparison or cohomological comparison is introduced. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedToralTransportR10
open Matrix PairedCyclicProductToralDomainR9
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
local notation "eP" => TypeAOrderedTorusZeroEquivR10.primalEquiv
  F L p D0 r k hk b v hv H hH hcard hzero
local notation "eD" => TypeAOrderedTorusZeroEquivR10.dualEquiv
  F L p D0 r k hk b v hv H hH hcard hzero

def dualCharacter (lower : Bool) (T : TorusPair L p W lower)
    (s : dualTorusPoints L p W lower T) :
    torusPoints L p W lower T →* ℂˣ :=
  (U.dualCharacter D0 lower (oldPair lower T hcard hzero) (eD lower T s)).comp
    (eP lower T).toMonoidHom

def toralColumn (lower : Bool) (T : TorusPair L p W lower)
    (theta : torusPoints L p W lower T →* ℂˣ)
    (g : rationalGroup L p W lower) : cyclotomicClosure :=
  U.toralColumn D0 lower (oldPair lower T hcard hzero)
    (theta.comp (eP lower T).symm.toMonoidHom) ((ReturnIdentification.primalEquiv R) lower g)

theorem column_dualCharacter (lower : Bool) (T : TorusPair L p W lower)
    (s : dualTorusPoints L p W lower T) (g : rationalGroup L p W lower) :
    toralColumn F L p D0 r k hk b v hv H hH hcard hzero psi U lower T
      (dualCharacter F L p D0 r k hk b v hv H hH hcard hzero psi U lower T s) g =
    U.toralColumn D0 lower (oldPair lower T hcard hzero)
      (U.dualCharacter D0 lower (oldPair lower T hcard hzero) (eD lower T s))
      ((ReturnIdentification.primalEquiv R) lower g) := by
  unfold toralColumn dualCharacter
  congr 1
  ext t
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]

def series (lower : Bool) (s : rationalDual L p W lower) :
    Set (Irr (rationalGroup L p W lower)) :=
  {chi | ∃T : TorusPair L p W lower, ∃hs : s∈dualTorusPoints L p W lower T,
    characterInnerProduct
      (fun g=>(toralColumn F L p D0 r k hk b v hv H hH hcard hzero psi U lower T
        (dualCharacter F L p D0 r k hk b v hv H hH hcard hzero psi U lower T ⟨s,hs⟩) g : ℂ))
      (fun g=>chi g) ≠ 0}

theorem series_imp_old (lower : Bool) (s : rationalDual L p W lower)
    (beta : Irr (ClassicalBlockRationalDLInterfaceR7.rationalGroup F L D0 lower))
    (betaR : Irr (rationalGroup L p W lower))
    (hbeta : ∀g,betaR g=beta ((ReturnIdentification.primalEquiv R) lower g))
    (hmem : betaR∈series F L p D0 r k hk b v hv H hH hcard hzero psi U lower s) :
    beta∈ClassicalBlockRationalDLInterfaceR7.series p psi U D0 lower
      ((ReturnIdentification.dualEquiv R) lower s) := by
  obtain ⟨T,hs,hinner⟩ := hmem
  let s0 := eD lower T (⟨s,hs⟩ : dualTorusPoints L p W lower T)
  have hs0 : (ReturnIdentification.dualEquiv R) lower s∈ClassicalBlockRationalDLInterfaceR7.dualTorusPoints
      F L D0 lower (oldPair lower T hcard hzero) := by
    exact (TypeAOrderedTorusZeroEquivR10.dual_mem F L p D0 r k hk b v hv H hH
      hcard hzero lower T s).mp hs
  refine ⟨oldPair lower T hcard hzero,hs0,?_⟩
  have hcolumn (g : rationalGroup L p W lower) :=
    column_dualCharacter F L p D0 r k hk b v hv H hH hcard hzero psi U lower T
      (⟨s,hs⟩ : dualTorusPoints L p W lower T) g
  simp_rw [hcolumn,hbeta] at hinner
  have hpair := VirtualFiberProduct.pairing_comp_equiv
    ((ReturnIdentification.primalEquiv R) lower)
    (fun g=>(U.toralColumn D0 lower (oldPair lower T hcard hzero)
      (U.dualCharacter D0 lower (oldPair lower T hcard hzero) (eD lower T ⟨s,hs⟩)) g : ℂ))
    (fun g=>(beta g : ℂ))
  exact fun hz => hinner (hpair.trans hz)

end Feit.TypeAOrderedToralTransportR10
