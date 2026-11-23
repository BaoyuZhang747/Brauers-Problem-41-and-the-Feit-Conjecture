import Feit.PairedCyclicProductToralDomainR9

/-! UNAPPROVED SOURCE PROPOSAL: transparent signatures only. No axiom,
inhabitant, source-input registration or consumer is introduced. The two
fixed published maps have only a proposed intrinsic source interpretation.
Exact original reference existence, geometric duality, full stable-torus and
parameter coverage, rational conjugacy and DL transport remain open.
The old finite/algebraic U registration does not register this product V.
This module supplies no Stage C comparison or uniform sign.
-/
noncomputable section
open scoped Classical BigOperators
open Matrix
namespace Feit.PairedCyclicProductToralSourceProposalR9
open ProjectiveDiagonalCentralizerR6 PairedCyclicProductToralDomainR9

variable (L : Type) [Field L] [IsAlgClosed L]
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- Two fixed published maps only. Their source interpretation is a separate
pre-use review requirement; arbitrary maps of these types are not approved. -/
structure PublishedToralSource (psi : SourceFiniteFieldConventionR5.Convention L p) where
  dualCharacter : ∀(r n : ℕ) (D : PairedWordDatum L p r n) (lower : Bool)
    (T : TorusPair L p D.raw lower),
    dualTorusPoints L p D.raw lower T → (torusPoints L p D.raw lower T →* ℂˣ)
  toralColumn : ∀(r n : ℕ) (D : PairedWordDatum L p r n) (lower : Bool)
    (T : TorusPair L p D.raw lower),
    (torusPoints L p D.raw lower T →* ℂˣ) →
      (rationalGroup L p D.raw lower → cyclotomicClosure)

variable (psi : SourceFiniteFieldConventionR5.Convention L p)
variable (V : PublishedToralSource L p psi)

def series {r n : ℕ} (D : PairedWordDatum L p r n) (lower : Bool)
    (s : rationalDual L p D.raw lower) : Set (Irr (rationalGroup L p D.raw lower)) :=
  {chi | ∃T : TorusPair L p D.raw lower, ∃hs : s ∈ dualTorusPoints L p D.raw lower T,
    characterInnerProduct
      (fun g => (V.toralColumn r n D lower T (V.dualCharacter r n D lower T ⟨s,hs⟩) g : ℂ))
      (fun g => chi g) ≠ 0}

/-- One common constant per SL factor; never one per weight block. -/
def ToralEvaluationStatement : Prop :=
  ∀(r n : ℕ) (D : PairedWordDatum L p r n) (lower : Bool) (T : TorusPair L p D.raw lower)
    (h : ℕ) (xi : Lˣ) (a b : Index r → Fin n → ℤ) (c : Index r → ℤ)
    (u : Index r → Fin n → Lˣ)
    (s : dualTorusPoints L p D.raw lower T) (t : torusPoints L p D.raw lower T),
    0<h → h.Coprime p → (psi xi).val=SignedComplexRootsR4.root (h:ℤ) →
    (∀j i, (if D.raw.graph j then -((p:ℤ)^D.raw.step j) else (p:ℤ)^D.raw.step j) *
      a (next r j) (T.permutation j i)-a j i=(h:ℤ)*b j i+c j) →
    (∀j, s.val.val j=ProjGenLinGroup.mk
      (T.dualConjugator j*diagonalUnit L (Fin n) (fun i=>xi^a j i)*(T.dualConjugator j)⁻¹)) →
    (∀j, t.val.val j=T.primalConjugator j*diagonalUnit L (Fin n) (u j)*(T.primalConjugator j)⁻¹) →
    (∀j, ∏i,u j i=1) →
    V.dualCharacter r n D lower T s t=(psi (∏j,∏i,u j i^b j i)).val

variable (F : Type) [Field F] [Finite F] [Algebra F L]
  [Algebra.IsAlgebraic F L]
variable (U : ClassicalBlockRationalDLInterfaceR7.PublishedSource F L p psi)

/-- Exact extension of the fixed old maps, not just their supports/series.
Both equalities are required of ONE fixed V and ONE fixed old U. -/
def OldSourceExtensionStatement : Prop :=
  ∀(D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
    (D : PairedWordDatum L p 0 D0.n) (k : ℕ)
    (E : LengthOneIdentification L p F D0 D k) (lower : Bool)
    (T0 : ClassicalBlockRationalDLInterfaceR7.TorusPair F L D0 lower),
    (∀(s : dualTorusPoints L p D.raw lower (E.torus lower T0))
      (t : torusPoints L p D.raw lower (E.torus lower T0)),
      V.dualCharacter 0 D0.n D lower (E.torus lower T0) s t =
        U.dualCharacter D0 lower T0 (E.dualTorusEquiv lower T0 s)
          (E.primalTorusEquiv lower T0 t)) ∧
    (∀(theta : torusPoints L p D.raw lower (E.torus lower T0) →* ℂˣ)
      (g : rationalGroup L p D.raw lower),
      V.toralColumn 0 D0.n D lower (E.torus lower T0) theta g =
        U.toralColumn D0 lower T0
          (theta.comp (E.primalTorusEquiv lower T0).symm.toMonoidHom)
          (E.returnData.primalEquiv lower g))

/-- Proposed universal Taylor8.8 consequence on the literal product domain.
The betaR equality merely specifies the actual irreducible pullback trace.
No arbitrary preservation field or selected character is part of the data. -/
def TaylorSeriesStatement : Prop :=
  ∀(r : ℕ) (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
    (D : PairedWordDatum L p r D0.n) (E : ReturnIdentification L p F r D0 D.raw)
    (lower : Bool) (s : rationalDual L p D.raw lower),
    semisimple L s.val →
    ∀(beta : Irr (ClassicalBlockRationalDLInterfaceR7.rationalGroup F L D0 lower))
      (betaR : Irr (rationalGroup L p D.raw lower)),
      (∀g, betaR g=beta (E.primalEquiv lower g)) →
      (beta ∈ ClassicalBlockRationalDLInterfaceR7.series p psi U D0 lower
        (E.dualEquiv lower s) ↔ betaR ∈ series L p psi V D lower s)

end Feit.PairedCyclicProductToralSourceProposalR9
