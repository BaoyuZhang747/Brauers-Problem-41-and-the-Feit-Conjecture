import Feit.HomogeneousSkewLangTranslationR8
import Feit.CompactSupportEquivariantContextR9
import Feit.HomogeneousLangFiniteTypeR8

/-! The actual quotient-Lang reduction supplies its compact-support context.
The source and target schemes, their normal actions and the reduction are
all the retained constructions for the SAME quotient and positive-power
maps. Equivariance is proved by HomogeneousSkewLangTranslationR8 rather
than stored as a premise. Finite type is derived from the actual quotient
properties. Locally closed orbit factorizations are explicit geometric
inputs for separatedness, not cohomological or character conclusions.

This is the quotient-Lang projection in skew_levi Step 3, usable for the
one-graph character. It is not an identification of a raw Lang inverse image
with a quotient variety, nor a BDR comparison between constant and varying
radicals. Those remain separate, precisely scoped obligations. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDNormalReductionContextR44
local instance overFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientDescentR8
open GroupSchemeProductNormalizerR8 HomogeneousLangFiberR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientSkewOrbitR8
open HomogeneousQuotientSkewOrbitCoordinatesR8 HomogeneousQuotientIntersectionProductR8
open ClassicalCompactSupportInterfaceR8
variable (k : Type) [Field k] (r : ℕ)
variable (G : Grp (Over (Spec (CommRingCat.of k))))
variable (H : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k))))
variable (J0 : Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G) (j0 : J0 ⟶ G)
variable (hi : ∀d,IsClosedImmersion (i d).hom.hom.left)
variable (hj0 : IsClosedImmersion j0.hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left)
variable (hHft : ∀d,LocallyOfFiniteType (H d).X.hom)
variable (hHqc : ∀d,QuasiCompact (H d).X.hom)
variable (hJ0ft : LocallyOfFiniteType J0.X.hom) (hJ0qc : QuasiCompact J0.X.hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (Q : ∀d,QuotientData k G (H d) (i d))
variable (R0 : QuotientData k G J0 j0)
variable (sigma : Aut G) (psi : End G)
variable (s0 : H (Fin.last r) ⟶ J0) (ss : ∀d : Fin r,H d.castSucc ⟶ H d.succ)
variable (h0 : i (Fin.last r) ≫ (psi ≫ sigma.inv)=s0 ≫ j0)
variable (hs : ∀d : Fin r,i d.castSucc ≫ psi=ss d ≫ i d.succ)
variable (F : End G) (sF : H 0 ⟶ J0) (hF : i 0 ≫ F=sF ≫ j0)
variable (hpower : (psi^(r+1) : End G)=F ≫ sigma.hom)
local notation "Gs" => (fun _ : Fin (r+1)=>G)
local notation "Js" => targetGroup k r H J0
local notation "js" => targetInclusion k r G H J0 i j0
local notation "Tq" => factorQuotient k r G H J0 i j0 hi hj0 hft hqc haff hQuotient
local notation "Rq" => targetQuotient k r G H J0 i j0 Q R0
local notation "Orbit0" => initialOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0
local notation "inclH" => inclusion k (Fin (r+1)) Gs H i
local notation "inclJ" => inclusion k (Fin (r+1)) Gs Js js
local notation "Skew" => groupMap k (Fin (r+1)) Gs Gs (predecessor r) (ambientStep k r G sigma psi)
local notation "SkewH" => groupMap k (Fin (r+1)) H Js (predecessor r) (subgroupStep k r H J0 s0 ss)
local notation "Square" => inclusion_square k (Fin (r+1)) Gs H Gs Js i js (predecessor r) (ambientStep k r G sigma psi) (subgroupStep k r H J0 s0 ss) (step_square k r G H J0 i j0 sigma psi s0 ss h0 hs)
variable (QG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ H) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i))
variable (RG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ (targetGroup k r H J0)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)))
variable (P : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (pullback (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0))) (pullback.fst (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)) ≫ (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i)))
variable (S : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ fun d=>pullback (i d) ((targetInclusion k r G H J0 i j0) d))
  (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (fun d=>pullback (i d) ((targetInclusion k r G H J0 i j0) d))
    (fun d=>pullback.fst (i d) ((targetInclusion k r G H J0 i j0) d) ≫ i d)))
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
variable {N M : Type} [Group N] [Group M]
variable (a : N →* (base k ⟶ G.X)) (b : M →* (base k ⟶ G.X))
variable (ha : ∀n,a n ≫ F.hom.hom=a n) (hb : ∀m,b m ≫ F.hom.hom=b m)
variable (cH : ∀d,M → Aut (H d)) (c0 : M → Aut J0)
variable (hcH : ∀d m,Normalizes k (i:=i d) (b m ≫ (psi^d.val : End G).hom.hom) (cH d m).hom)
variable (hc0 : ∀m,Normalizes k (i:=j0) (b m) (c0 m).hom)

local notation "Orbit" => HomogeneousQuotientIntersectionMapR8.orbit k inclH inclJ QG RG P
local notation "sourceObj" => locus k QG RG Skew SkewH Square Orbit
local notation "targetObj" => locus k (Q 0) R0 F sF hF Orbit0
local notation "pa" => HomogeneousSkewLangTranslationR8.productAction k r G H J0 i j0 sigma psi s0 ss h0 hs F hpower QG RG P a b ha hb cH c0 hcH hc0
local notation "oa" => HomogeneousSkewLangTranslationR8.originalAction k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 psi F sF hF a b ha hb cH c0 hcH hc0
local notation "red" => HomogeneousSkewLangProductR8.reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0 sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct

/-- A concrete same-data context; no action, reduction or equivariance oracle. -/
def context
    (pSource : LocallyClosedSchemeFactorR8.Factorization (Orbit).left)
    (pTarget : LocallyClosedSchemeFactorR8.Factorization (Orbit0).left) :
    CompactSupportEquivariantContextR9.Input k (N × M) where
  source := {
    obj := sourceObj
    locallyOfFiniteType := HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType
      k QG RG Skew SkewH Square Orbit P.quotient_locallyOfFiniteType
    quasiCompact := HomogeneousLangFiniteTypeR8.locus_quasiCompact
      k QG RG Skew SkewH Square Orbit P.quotient_quasiCompact
    closedDiagonal := HomogeneousLangFiniteTypeR8.locus_closedDiagonal
      k QG RG Skew SkewH Square Orbit pSource }
  target := {
    obj := targetObj
    locallyOfFiniteType := HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType
      k (Q 0) R0 F sF hF Orbit0 (Tq 0).quotient_locallyOfFiniteType
    quasiCompact := HomogeneousLangFiniteTypeR8.locus_quasiCompact
      k (Q 0) R0 F sF hF Orbit0 (Tq 0).quotient_quasiCompact
    closedDiagonal := HomogeneousLangFiniteTypeR8.locus_closedDiagonal
      k (Q 0) R0 F sF hF Orbit0 pTarget }
  reduction := red
  sourceAction := pa
  targetAction := oa
  square := HomogeneousSkewLangTranslationR8.reduction_equivariant
    k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0
    sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct a b ha hb cH c0 hcH hc0

local notation "D" => context k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0 sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct a b ha hb cH c0 hcH hc0

/-- The fixed published cohomology now compares the two ACTUAL normal actions. -/
theorem comparison
    (pSource : LocallyClosedSchemeFactorR8.Factorization (Orbit).left)
    (pTarget : LocallyClosedSchemeFactorR8.Factorization (Orbit0).left)
    [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (ell : CoefficientPrime p) :
    CompactSupportEquivariantContextR9.Result C ell (D pSource pTarget) :=
  CompactSupportEquivariantContextR9.comparison hp C hSupport hIso ell (D pSource pTarget)

end Feit.EvenDNormalReductionContextR44