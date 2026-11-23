import Feit.EvenDOriginalDLFullCallerR57
import Feit.EvenDOriginalLeviRadicalActionR57

/-! Substitute the derived SAME-parabolic Levi action into the existing
original full-stabilizer theorem. Its residual dependent hypotheses are
the exact type of this partial application: the same raw/varying packet,
ordinary induction, radical comparison, series and full actor. No private
package is reconstructed or identified with a separately chosen package.
Only leviRadical and hLevi are removed from the original input telescope.
The result is a proof-valued function; its entire residual type must be
inspected after actual elaboration, not inferred from a clipped display. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalLeviDLFullCallerR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8
open EvenDOriginalAmbientFibreR44 EvenDOriginalFibreRestrictionR43
open EvenDOriginalLeviKernelR45 EvenDOriginalLeviKernelIdentitiesR45
open EvenDOriginalLeviKernelFieldR45 EvenDOriginalFieldQuotientR46
open E6O8OriginalKernelCoordinatesR44
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientDescentR8
open GroupSchemeProductNormalizerR8 HomogeneousLangFiberR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientSkewOrbitR8
open HomogeneousQuotientSkewOrbitCoordinatesR8 HomogeneousQuotientIntersectionProductR8
open EvenDTrialityVaryingImagesR55
open EvenDTrialityVaryingSkewSourceR55 (wrap_square)

local instance overFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance


open GroupSchemeFixedPointActionR8 GeneralReductiveDLSourceR57
open EvenDOriginalDLVarietyR57 EvenDOriginalDLOrdinaryR57

variable (k : Type) [Field k] [IsAlgClosed k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {S B X : Type} [Group S] [Finite S] [Group B] [Finite B] [Group X]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)
  (Gamma : Subgroup B) [Gamma.Normal] (chosen : B) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' Gamma chosen) = r + 1)
  (hspan : Gamma ⊔ Subgroup.zpowers chosen = ⊤)
  (l : M) (y : S) (e : S →* X) (he : Function.Injective e)
  (phi : MulAut S) (f : MulAut X)
  (hphi : ∀ v : S, e (phi v) = f (e v))
  (hnorm : CorrectedAutomorphismNormR6.orderedNorm f (e (l : S) * e y) (r + 1) = 1)
  (sigma F : End G) (eta : X →* (base k ⟶ G.X))
  (heta : ∀ x : X, eta (f x) = GroupSchemeFixedPointActionR8.pointEnd k sigma (eta x))
  (hetaInjective : Function.Injective eta)
  (hbase : sigma ^ (r + 1) = F)
  (hfixed : ∀ v : S, GroupSchemeFixedPointActionR8.pointEnd k F (eta (e v)) = eta (e v))
  (hactor : a chosen = MulAut.conj ((l : S) * y) * phi)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
  (graph : Gamma →* Aut G)
  (hpoint : ∀ (g : Gamma) (s : S),
    eta (e s) ≫ (graph g).hom.hom.hom = eta (e (a g.val s)))

local instance ambientFinite : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

local notation "N0" => EvenDOriginalAmbientFibreR44.normal a
local notation "L0" => lower a M b hab
local notation "K0" => kernel a Gamma L0
local notation "points" => eta.comp e
local notation "psi0" => GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma
local notation "Kact" => EvenDOriginalLeviKernelR45.action a M b hab Gamma k G points graph hpoint
local notation "lift0" => fieldLift a M b hab chosen


attribute [local irreducible] GroupSchemeInnerEndR12.innerEnd

variable (hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) = (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) ≫ (graph (conjugationAction Gamma chosen g)).hom)
  (U J : Grp (Over (Spec (CommRingCat.of k)))) (i : U ⟶ G) [Mono i]
  (graphRadical : Gamma → Aut U)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)
  (j : J ⟶ product G (r + 1))
  (hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left)
  [hj : IsClosedImmersion j.hom.hom.left]
  (hft : LocallyOfFiniteType (product G (r + 1)).X.hom)
  (hqc : QuasiCompact (product G (r + 1)).X.hom)
  (haff : IsAffine (product G (r + 1)).X.left)
  (hred : IsReduced (product G (r + 1)).X.left)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1)))
  (T : QuotientData k (product G (r + 1)) J j)
  (step : product U (r + 1) ⟶ J)
  (hstep : productMap i (r + 1) ≫ skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G (eta.comp e) graph hpoint) (powerElement (E6O8OriginalKernelCoordinatesR44.kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab chosen))) (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G (eta.comp e) graph hpoint) (powerElement (E6O8OriginalKernelCoordinatesR44.kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab chosen))) (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
  (p : ℕ) [CharP k p] (hp : p.Prime) (C : PublishedCompactSupport k p)
  (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)


variable (hi0 : IsClosedImmersion i.hom.hom.left)
  (hft0 : LocallyOfFiniteType G.X.hom) (hqc0 : QuasiCompact G.X.hom)
  (haff0 : IsAffine G.X.left)
  (hImages : EvenDTrialityA1CubedImageSourceR55.AffineImageStatement k)

local notation "VD" => EvenDOriginalVaryingOperatorR55.varyingBase (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages)
local notation "HP" => EvenDOriginalVaryingOperatorR55.original_power (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase)


variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)

variable {F0 : Type} [Field F0] [Fintype F0] [Algebra F0 k]
  [Algebra.IsAlgebraic F0 k]
  (E : ParabolicData (F := F0) (EvenDOriginalVaryingOperatorR55.varyingBase (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages)) F hQuotient)
  (eUpper : S ≃* fixedPoints k F) (eLower : M ≃* fixedPoints k E.sigmaM)
  (hUpperPoint : ∀ s, (GroupSchemeFixedPointActionR8.inclusion k F) (eUpper s) = eta (e s))
  (hLowerPoint : ∀ m, lowerPoint (F := F0) (K := k) (EvenDOriginalVaryingOperatorR55.varyingBase (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages)) F hQuotient E (eLower m) = eta (e (m : S)))

private def derivedLevi (m : M) : Aut U :=
  EvenDOriginalLeviRadicalActionR57.leviRadical
    (F := F0) (K := k) VD F hQuotient E (eLower m)

include hLowerPoint in
private theorem derivedLevi_normalizes (m : M) :
    HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) ((eta.comp e) m.val) (derivedLevi (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (F := F) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (F0 := F0) (E := E) (eLower := eLower) m).hom := by
  have h := EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
    (F := F0) (K := k) VD F hQuotient E (eLower m)
  change HomogeneousQuotientTranslationsR8.Normalizes k
    (i := i) (lowerPoint (F := F0) (K := k) VD F hQuotient E (eLower m))
      (derivedLevi (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (F := F) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (F0 := F0) (E := E) (eLower := eLower) m).hom at h
  rw [hLowerPoint m] at h
  exact h

variable
  (hBackground : AlgebraicFppfBackgroundR56.Statement)
  (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
  (P : PublishedSource (F := F0) (K := k)) (hSource : ConstructionInput P)
  (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
  (hOrdinary : OrdinaryInput P C)

variable (series : Set (Irr M))

/-- The exact original theorem with the two Levi-action inputs constructed.
The residual proposition is inferred from the single existing public call,
including its SAME private-package radical and signed-series hypotheses. -/
noncomputable def original_dl_full_stabilizer :=
  EvenDOriginalDLFullCallerR57.original_dl_full_stabilizer (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (Gamma := Gamma) (chosen := chosen) (r := r) (horder := horder) (hspan := hspan) (l := l) (y := y) (e := e) (he := he) (phi := phi) (f := f) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hetaInjective := hetaInjective) (hbase := hbase) (hfixed := hfixed) (hactor := hactor) (houter := houter) (graph := graph) (hpoint := hpoint) (hgraphField := hgraphField) (U := U) (J := J) (i := i) (leviRadical := derivedLevi (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (F := F) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (F0 := F0) (E := E) (eLower := eLower)) (graphRadical := graphRadical) (hLevi := derivedLevi_normalizes (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (F := F) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (F0 := F0) (E := E) (eLower := eLower) (hLowerPoint := hLowerPoint)) (hGraph := hGraph) (j := j) (hi := hi) (hft := hft) (hqc := hqc) (haff := haff) (hred := hred) (hQuotient := hQuotient) (hOrbit := hOrbit) (Q := Q) (T := T) (step := step) (hstep := hstep) (hImage := hImage) (p := p) (hp := hp) (C := C) (hInt := hInt) (ell := ell) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hProduct := hProduct) (E := E) (eUpper := eUpper) (eLower := eLower) (hUpperPoint := hUpperPoint) (hLowerPoint := hLowerPoint) (hBackground := hBackground) (hDescent := hDescent) (P := P) (hSource := hSource) (hSupport := hSupport) (hIso := hIso) (hOrdinary := hOrdinary) (series := series)

end Feit.EvenDOriginalLeviDLFullCallerR57
