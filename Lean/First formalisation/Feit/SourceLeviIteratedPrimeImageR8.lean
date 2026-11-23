import Feit.SourceLeviPrimeImageR8

/-! Every forward iterate of the original selected prime word has the SAME
source Levi as its schematic image. This follows from actual injective
coordinate pullbacks; no surjectivity on arbitrary algebra points is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviIteratedPrimeImageR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open SpecialLinearCentralizerSchemeR6 SpecialLinearConjugateAmbientSchemeR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

local instance specialAffine (I : Type) [Fintype I] [DecidableEq I] (w : I → ℤ) :
    IsAffine (specialGroup L I w).X.left := by
  change IsAffine (Spec (CommRingCat.of (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w)))
  infer_instance

namespace General
variable {R : CommRingCat} (M G : Grp (Over (Spec R)))

theorem power_appTop_injective (a : End M) (ha : Function.Injective a.hom.hom.left.appTop)
    (r : ℕ) : Function.Injective (a^r : End M).hom.hom.left.appTop := by
  induction r with
  | zero =>
    change Function.Injective (fun x => x)
    exact Function.injective_id
  | succ r ih =>
    rw [pow_succ',End.mul_def]
    change Function.Injective (((a^r : End M).hom.hom.left ≫ a.hom.hom.left).appTop)
    exact ih.comp ha

theorem power_ker [IsAffine M.X.left] (a : End M)
    (ha : Function.Injective a.hom.hom.left.appTop) (r : ℕ) :
    (a^r : End M).hom.hom.left.ker=⊥ :=
  AffineSchemeInjectiveImageR8.ker_eq_bot_of_appTop_injective _
    (power_appTop_injective M a ha r)

theorem power_square (i : M ⟶ G) (a : End M) (b : End G)
    (hs : a ≫ i=i ≫ b) (r : ℕ) : (a^r : End M) ≫ i=i ≫ (b^r : End G) := by
  induction r with
  | zero => simp only [pow_zero,End.one_def,Category.id_comp,Category.comp_id]
  | succ r ih =>
    simp only [pow_succ',End.mul_def,Category.assoc]
    rw [hs,←Category.assoc,ih,Category.assoc]

theorem power_image [IsAffine G.X.left] (i : M ⟶ G) (a : End M) (b : End G)
    (hs : a ≫ i=i ≫ b) (ha : Function.Injective a.hom.hom.left.appTop) (r : ℕ) :
    (i ≫ (b^r : End G)).hom.hom.left.ker=i.hom.hom.left.ker := by
  rw [←power_square M G i a b hs r]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (power_appTop_injective M a ha r)

/-- The literal forward composite, with End retained before taking powers. -/
def iterate (b : End G) (r : ℕ) : G ⟶ G := b^r

end General

namespace Linear
open SourceLeviPrimeSchemeR8.Linear SourceLeviPrimeImageR8.Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
variable (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (scalarFrobenius F L) d n lam x)
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "Y" => unitEmbedding (algebraMap F L) (SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang b k c hc).left
local notation "D" => SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang b k c hc
local notation "v" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "psiG" => (SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang b k c hc :
  End (specialGroup L (Fin n) (fun _=>0)))

local notation "WO" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam ∘ (idx).symm


theorem orbitPsi_power_ker (r : ℕ) :
    ((orbitPsi F L p d n lam hn hLang b k c hc)^r).hom.hom.left.ker=⊥ :=
  General.power_ker _ (orbitPsi F L p d n lam hn hLang b k c hc) (lowerWord_appTop_injective F L p d n lam hn hLang b k c hc WO (SourceLinearOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)) r

theorem orbit_iterate_image (r : ℕ) :
    (inclusion L (Fin n) WO H ≫ General.iterate _ psiG r).hom.hom.left.ker=
      (inclusion L (Fin n) WO H).hom.hom.left.ker :=
  General.power_image _ _ (inclusion L (Fin n) WO H) (orbitPsi F L p d n lam hn hLang b k c hc) psiG
    (orbitPsi_square F L p d n lam hn hLang b k c hc) (lowerWord_appTop_injective F L p d n lam hn hLang b k c hc WO (SourceLinearOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)) r

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "WM" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph ∘ (idx).symm


theorem mixedPsi_power_ker (r : ℕ) :
    ((mixedPsi F L p d n lam hn hLang b k c hc z hgraph)^r).hom.hom.left.ker=⊥ :=
  General.power_ker _ (mixedPsi F L p d n lam hn hLang b k c hc z hgraph) (lowerWord_appTop_injective F L p d n lam hn hLang b k c hc WM (SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)) r

theorem mixed_iterate_image (r : ℕ) :
    (inclusion L (Fin n) WM H ≫ General.iterate _ psiG r).hom.hom.left.ker=
      (inclusion L (Fin n) WM H).hom.hom.left.ker :=
  General.power_image _ _ (inclusion L (Fin n) WM H) (mixedPsi F L p d n lam hn hLang b k c hc z hgraph) psiG
    (mixedPsi_square F L p d n lam hn hLang b k c hc z hgraph) (lowerWord_appTop_injective F L p d n lam hn hLang b k c hc WM (SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)) r

end Linear

namespace Unitary
open SourceLeviPrimeSchemeR8.Unitary SourceLeviPrimeImageR8.Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
variable [Algebra (ZMod p) K] (f : ℕ)
variable (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (inverseFrobenius F L) d n lam x)
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Y" => unitEmbedding e.toRingHom (SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f b k c hc).left.val
local notation "D" => SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc
local notation "v" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "idx" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "psiG" => (SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f b k c hc :
  End (specialGroup L (Fin n) (fun _=>0)))

local notation "WO" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam ∘ (idx).symm


theorem orbitPsi_power_ker (r : ℕ) :
    ((orbitPsi F L p d n lam hn hLang K hquad e f b k c hc)^r).hom.hom.left.ker=⊥ :=
  General.power_ker _ (orbitPsi F L p d n lam hn hLang K hquad e f b k c hc) (lowerWord_appTop_injective F L p d n lam hn hLang K hquad e f b k c hc WO (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)) r

theorem orbit_iterate_image (r : ℕ) :
    (inclusion L (Fin n) WO H ≫ General.iterate _ psiG r).hom.hom.left.ker=
      (inclusion L (Fin n) WO H).hom.hom.left.ker :=
  General.power_image _ _ (inclusion L (Fin n) WO H) (orbitPsi F L p d n lam hn hLang K hquad e f b k c hc) psiG
    (orbitPsi_square F L p d n lam hn hLang K hquad e f b k c hc) (lowerWord_appTop_injective F L p d n lam hn hLang K hquad e f b k c hc WO (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)) r

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "WM" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph ∘ (idx).symm


theorem mixedPsi_power_ker (r : ℕ) :
    ((mixedPsi F L p d n lam hn hLang K hquad e f b k c hc z hgraph)^r).hom.hom.left.ker=⊥ :=
  General.power_ker _ (mixedPsi F L p d n lam hn hLang K hquad e f b k c hc z hgraph) (lowerWord_appTop_injective F L p d n lam hn hLang K hquad e f b k c hc WM (SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)) r

theorem mixed_iterate_image (r : ℕ) :
    (inclusion L (Fin n) WM H ≫ General.iterate _ psiG r).hom.hom.left.ker=
      (inclusion L (Fin n) WM H).hom.hom.left.ker :=
  General.power_image _ _ (inclusion L (Fin n) WM H) (mixedPsi F L p d n lam hn hLang K hquad e f b k c hc z hgraph) psiG
    (mixedPsi_square F L p d n lam hn hLang K hquad e f b k c hc z hgraph) (lowerWord_appTop_injective F L p d n lam hn hLang K hquad e f b k c hc WM (SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)) r

end Unitary

end Feit.SourceLeviIteratedPrimeImageR8
