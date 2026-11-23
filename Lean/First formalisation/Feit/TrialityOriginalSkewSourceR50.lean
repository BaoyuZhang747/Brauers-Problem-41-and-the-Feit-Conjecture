import Feit.TrialityOriginalProductTraceR50

/-! Primitive varying-radical skew maps for the original T3 normal-product
comparison. Every field is copied from the already checked ProductTrace
producer: group schemes, maps, quotients, commuting squares and geometric
finiteness. The comparison isomorphism and its action compatibility are
constructed by that producer; neither is a field. Stable G3 is separate.
This packages the exact source telescope and does not inhabit the original
geometric dictionary or identify the two radical varieties. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalSkewSourceR50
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


structure SkewData (k : Type) [Field k] (N M : Type) [Group N] [Group M] where
  r : ℕ
  G : Grp (Over (Spec (CommRingCat.of k)))
  H : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k)))
  J0 : Grp (Over (Spec (CommRingCat.of k)))
  i : ∀d,H d ⟶ G
  j0 : J0 ⟶ G
  hi : ∀d,IsClosedImmersion (i d).hom.hom.left
  hj0 : IsClosedImmersion j0.hom.hom.left
  hft : LocallyOfFiniteType G.X.hom
  hqc : QuasiCompact G.X.hom
  haff : IsAffine G.X.left
  hHft : ∀d,LocallyOfFiniteType (H d).X.hom
  hHqc : ∀d,QuasiCompact (H d).X.hom
  hJ0ft : LocallyOfFiniteType J0.X.hom
  hJ0qc : QuasiCompact J0.X.hom
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k
  Q : ∀d,QuotientData k G (H d) (i d)
  R0 : QuotientData k G J0 j0
  sigma : Aut G
  psi : End G
  s0 : H (Fin.last r) ⟶ J0
  ss : ∀d : Fin r,H d.castSucc ⟶ H d.succ
  h0 : i (Fin.last r) ≫ (psi ≫ sigma.inv)=s0 ≫ j0
  hs : ∀d : Fin r,i d.castSucc ≫ psi=ss d ≫ i d.succ
  F : End G
  sF : H 0 ⟶ J0
  hF : i 0 ≫ F=sF ≫ j0
  hpower : (psi^(r+1) : End G)=F ≫ sigma.hom
  QG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ H) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i)
  RG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ (targetGroup k r H J0)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0))
  P : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (pullback (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0))) (pullback.fst (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)) ≫ (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i))
  S : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ fun d=>pullback (i d) ((targetInclusion k r G H J0 i j0) d))
    (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (fun d=>pullback (i d) ((targetInclusion k r G H J0 i j0) d))
      (fun d=>pullback.fst (i d) ((targetInclusion k r G H J0 i j0) d) ≫ i d))
  hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k
  a : N →* (base k ⟶ G.X)
  b : M →* (base k ⟶ G.X)
  ha : ∀n,a n ≫ F.hom.hom=a n
  hb : ∀m,b m ≫ F.hom.hom=b m
  cH : ∀d,M → Aut (H d)
  c0 : M → Aut J0
  hcH : ∀d m,Normalizes k (i:=i d) (b m ≫ (psi^d.val : End G).hom.hom) (cH d m).hom
  hc0 : ∀m,Normalizes k (i:=j0) (b m) (c0 m).hom
  hXft : LocallyOfFiniteType (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) ((fun _ : Fin (r+1)=>G)) (predecessor r) (ambientStep k r G sigma psi)) (groupMap k (Fin (r+1)) H (targetGroup k r H J0) (predecessor r) (subgroupStep k r H J0 s0 ss)) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) H ((fun _ : Fin (r+1)=>G)) (targetGroup k r H J0) i (targetInclusion k r G H J0 i j0) (predecessor r) (ambientStep k r G sigma psi) (subgroupStep k r H J0 s0 ss) (step_square k r G H J0 i j0 sigma psi s0 ss h0 hs))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) H i) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)) QG RG P)).hom
  hXqc : QuasiCompact (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) ((fun _ : Fin (r+1)=>G)) (predecessor r) (ambientStep k r G sigma psi)) (groupMap k (Fin (r+1)) H (targetGroup k r H J0) (predecessor r) (subgroupStep k r H J0 s0 ss)) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) H ((fun _ : Fin (r+1)=>G)) (targetGroup k r H J0) i (targetInclusion k r G H J0 i j0) (predecessor r) (ambientStep k r G sigma psi) (subgroupStep k r H J0 s0 ss) (step_square k r G H J0 i j0 sigma psi s0 ss h0 hs))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) H i) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)) QG RG P)).hom
  hXd : IsClosedImmersion (pullback.diagonal (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) ((fun _ : Fin (r+1)=>G)) (predecessor r) (ambientStep k r G sigma psi)) (groupMap k (Fin (r+1)) H (targetGroup k r H J0) (predecessor r) (subgroupStep k r H J0 s0 ss)) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) H ((fun _ : Fin (r+1)=>G)) (targetGroup k r H J0) i (targetInclusion k r G H J0 i j0) (predecessor r) (ambientStep k r G sigma psi) (subgroupStep k r H J0 s0 ss) (step_square k r G H J0 i j0 sigma psi s0 ss h0 hs))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) H i) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>G)) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)) QG RG P)).hom)
  hYft : LocallyOfFiniteType (locus k (Q 0) R0 F sF hF (initialOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0)).hom
  hYqc : QuasiCompact (locus k (Q 0) R0 F sF hF (initialOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0)).hom
  hYd : IsClosedImmersion (pullback.diagonal (locus k (Q 0) R0 F sF hF (initialOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0)).hom)

/-- The actual retained skew-word construction, on the same normal product. -/
def comparisonData {k : Type} [Field k] {N M : Type} [Group N] [Group M]
    (D : SkewData k N M) : CompactSupportEquivariantContextR9.Input k (N × M) :=
  TrialityOriginalProductTraceR50.comparisonData k
    D.r D.G D.H D.J0 D.i D.j0
    D.hi D.hj0 D.hft D.hqc D.haff D.hHft
    D.hHqc D.hJ0ft D.hJ0qc D.hQuotient D.Q D.R0
    D.sigma D.psi D.s0 D.ss D.h0 D.hs
    D.F D.sF D.hF D.hpower D.QG D.RG
    D.P D.S D.hProduct D.a D.b D.ha
    D.hb D.cH D.c0 D.hcH D.hc0 D.hXft
    D.hXqc D.hXd D.hYft D.hYqc D.hYd

set_option pp.maxSteps 20000 in
#check SkewData
set_option pp.maxSteps 20000 in
#check SkewData.mk
set_option pp.maxSteps 20000 in
#check comparisonData
end Feit.TrialityOriginalSkewSourceR50
