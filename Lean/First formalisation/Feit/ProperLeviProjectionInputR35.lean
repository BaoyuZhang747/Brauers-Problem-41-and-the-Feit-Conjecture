import Feit.HomogeneousSkewLangTranslationR8
import Feit.HomogeneousLangFiniteTypeR8
import Feit.CompactSupportEquivariantContextR9

/-! The native varying-radical projection input at abstract group types.
The exact original/varying loci, actions and reduction square are retained.
Original selected normal/Levi groups are instantiated only after this bundle;
the existing same-C comparison theorem supplies trace transport downstream. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ProperLeviProjectionInputR35
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousLangFiberR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientSkewOrbitR8
open HomogeneousQuotientSkewOrbitCoordinatesR8 HomogeneousQuotientIntersectionProductR8
open ClassicalCompactSupportInterfaceR8

variable {N M : Type} [Group N] [Group M]
local instance overFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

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
variable (a : N →* (base k ⟶ G.X)) (b : M →* (base k ⟶ G.X))
variable (ha : ∀n,a n ≫ F.hom.hom=a n) (hb : ∀m,b m ≫ F.hom.hom=b m)
variable (cH : ∀d,M → Aut (H d)) (c0 : M → Aut J0)
variable (hcH : ∀d m,Normalizes k (i:=i d) (b m ≫ (psi^d.val : End G).hom.hom) (cH d m).hom)
variable (hc0 : ∀m,Normalizes k (i:=j0) (b m) (c0 m).hom)

local notation "Orbit" => HomogeneousQuotientIntersectionMapR8.orbit k inclH inclJ QG RG P
variable (hOrbitP : LocallyClosedSchemeFactorR8.Factorization ((HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) H i) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)) QG RG P)).left)
variable (hOrbit0 : LocallyClosedSchemeFactorR8.Factorization ((initialOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0)).left)

/-- Geometry on the exact varying-radical product Lang locus. -/
def varyingGeometry
    (hOrbitP : LocallyClosedSchemeFactorR8.Factorization (Orbit).left) : Geometry k where
  obj := locus k QG RG Skew SkewH Square Orbit
  locallyOfFiniteType := HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType
    k QG RG Skew SkewH Square Orbit P.quotient_locallyOfFiniteType
  quasiCompact := HomogeneousLangFiniteTypeR8.locus_quasiCompact
    k QG RG Skew SkewH Square Orbit P.quotient_quasiCompact
  closedDiagonal := HomogeneousLangFiniteTypeR8.locus_closedDiagonal
    k QG RG Skew SkewH Square Orbit hOrbitP

/-- Geometry on the exact original one-factor Lang locus. -/
def originalGeometry
    (hOrbit0 : LocallyClosedSchemeFactorR8.Factorization (Orbit0).left) : Geometry k where
  obj := locus k (Q 0) R0 F sF hF Orbit0
  locallyOfFiniteType := HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType
    k (Q 0) R0 F sF hF Orbit0 (Tq 0).quotient_locallyOfFiniteType
  quasiCompact := HomogeneousLangFiniteTypeR8.locus_quasiCompact
    k (Q 0) R0 F sF hF Orbit0 (Tq 0).quotient_quasiCompact
  closedDiagonal := HomogeneousLangFiniteTypeR8.locus_closedDiagonal
    k (Q 0) R0 F sF hF Orbit0 hOrbit0

local notation "Xv" => varyingGeometry k r G H J0 i j0 sigma psi s0 ss h0 hs QG RG P hOrbitP
local notation "X0" => originalGeometry k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 F sF hF hOrbit0
local notation "red" => HomogeneousSkewLangProductR8.reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0 sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct
local notation "av" => @HomogeneousSkewLangTranslationR8.productAction k (inferInstance : Field k) r G H J0 i j0 sigma psi s0 ss h0 hs F hpower QG RG P N M (inferInstance : Group N) (inferInstance : Group M) a b ha hb cH c0 hcH hc0
local notation "a0" => @HomogeneousSkewLangTranslationR8.originalAction k (inferInstance : Field k) r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 psi F sF hF N M (inferInstance : Group N) (inferInstance : Group M) a b ha hb cH c0 hcH hc0

/-- The same native product action at its explicit varying-geometry type. -/
def sourceAction : (N × M) →* Aut (Xv).obj := by
  change (N × M) →* Aut (locus k QG RG Skew SkewH Square Orbit)
  exact av

/-- The same native original action at its explicit one-factor geometry type. -/
def targetAction : (N × M) →* Aut (X0).obj := by
  change (N × M) →* Aut (locus k (Q 0) R0 F sF hF Orbit0)
  exact a0

local notation "gav" => sourceAction (N := N) (M := M) k r G H J0 i j0 sigma psi s0 ss h0 hs F hpower QG RG P a b ha hb cH c0 hcH hc0 hOrbitP
local notation "ga0" => targetAction (N := N) (M := M) k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 psi F sF hF a b ha hb cH c0 hcH hc0 hOrbit0

/-- Actual original projection data, including the proved inverse-right square. -/
def traceInput : CompactSupportEquivariantContextR9.Input k (N × M) where
  source := Xv
  target := X0
  reduction := red
  sourceAction := gav
  targetAction := ga0
  square := by
    intro x
    change (av x).hom ≫ (red).hom = (red).hom ≫ (a0 x).hom
    exact @HomogeneousSkewLangTranslationR8.reduction_equivariant k (inferInstance : Field k) r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0 sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct N M (inferInstance : Group N) (inferInstance : Group M) a b ha hb cH c0 hcH hc0 x

end Feit.ProperLeviProjectionInputR35
