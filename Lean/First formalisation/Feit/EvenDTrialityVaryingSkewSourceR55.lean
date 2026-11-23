import Feit.EvenDTrialityVaryingImagesR55
import Feit.TrialityOriginalSkewSourceR50

/-! The original varying-radical comparison uses the schematic images of one
actual inclusion followed by positive powers of one corrected endomorphism.
The image groups, inclusions, transitions, squares and induced normalizers are
constructed. Only the original U-normalizer and actual period equality are
supplied. The terminal image remains F(U). Quotients and locus conditions
refer to these SAME constructed choices. Their original geometric/DL/BDR
identification remains INTERNAL; no comparison result is a field. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityVaryingSkewSourceR55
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
open EvenDTrialityVaryingImagesR55

variable {k : Type} [Field k]

theorem image_finiteType (D : Data k) (n : ℕ) :
    LocallyOfFiniteType (image D n).J.X.hom := by
  letI := (image D n).closed
  letI := D.hft
  rw [← (image D n).j.hom.hom.w]
  infer_instance

theorem image_quasiCompact (D : Data k) (n : ℕ) :
    QuasiCompact (image D n).J.X.hom := by
  letI := (image D n).closed
  letI := D.hqc
  rw [← (image D n).j.hom.hom.w]
  infer_instance

/-- The identity wrap uses the actual corrected positive-power model. -/
theorem wrap_square (D : Data k) (r : ℕ) :
    (image D r).j ≫ (D.psi ≫ (Iso.refl D.G).inv) =
      transition D r ≫ (image D (r+1)).j := by
  simpa only [Iso.refl_inv, Category.comp_id] using transition_square D r

/-- Residual original quotient/locus data, on the constructed image system.
No H/J0/transition/induced-normalizer or comparison witness is supplied. -/
structure Input (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F) (N M : Type) [Group N] [Group M] where
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k
  Q : ∀d,QuotientData k D.G ((fun d : Fin (r+1) => (image D d.val).J) d) ((fun d : Fin (r+1) => (image D d.val).j) d)
  R0 : QuotientData k D.G (image D (r+1)).J (image D (r+1)).j
  QG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ (fun d : Fin (r+1) => (image D d.val).J)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j))
  RG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j))
  P : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (pullback (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j))) (pullback.fst (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) ≫ (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)))
  S : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ fun d=>pullback ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d))
    (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d=>pullback ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d))
      (fun d=>pullback.fst ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d) ≫ (fun d : Fin (r+1) => (image D d.val).j) d))
  hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k
  a : N →* (base k ⟶ D.G.X)
  b : M →* (base k ⟶ D.G.X)
  ha : ∀n,a n ≫ F.hom.hom=a n
  hb : ∀m,b m ≫ F.hom.hom=b m
  cU : M → Aut D.U
  hcU : ∀ m, Normalizes k (i := D.i) (b m) (cU m).hom
  hXft : LocallyOfFiniteType (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) QG RG P)).hom
  hXqc : QuasiCompact (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) QG RG P)).hom
  hXd : IsClosedImmersion (pullback.diagonal (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) QG RG P)).hom)
  hYft : LocallyOfFiniteType (locus k (Q 0) R0 F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient Q R0)).hom
  hYqc : QuasiCompact (locus k (Q 0) R0 F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient Q R0)).hom
  hYd : IsClosedImmersion (pullback.diagonal (locus k (Q 0) R0 F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient Q R0)).hom)


/-- Construct the retained original skew source with all image bridges derived. -/
def toSkewData {D : Data k} {r : ℕ} {F : End D.G}
    {hpower : D.psi ^ (r+1) = F} {N M : Type} [Group N] [Group M]
    (E : Input D r F hpower N M) : TrialityOriginalSkewSourceR50.SkewData k N M where
  r := r
  G := D.G
  H := fun d => (image D d.val).J
  J0 := (image D (r+1)).J
  i := fun d => (image D d.val).j
  j0 := (image D (r+1)).j
  hi := fun d => (image D d.val).closed
  hj0 := (image D (r+1)).closed
  hft := D.hft
  hqc := D.hqc
  haff := D.haff
  hHft := fun d => image_finiteType D d.val
  hHqc := fun d => image_quasiCompact D d.val
  hJ0ft := image_finiteType D (r+1)
  hJ0qc := image_quasiCompact D (r+1)
  hQuotient := E.hQuotient
  Q := E.Q
  R0 := E.R0
  sigma := Iso.refl D.G
  psi := D.psi
  s0 := transition D r
  ss := fun d => transition D d.val
  h0 := wrap_square D r
  hs := fun d => transition_square D d.val
  F := F
  sF := (image D (r+1)).step
  hF := target_square D (r+1) F hpower
  hpower := by simpa only [Iso.refl_hom, Category.comp_id] using hpower
  QG := E.QG
  RG := E.RG
  P := E.P
  S := E.S
  hProduct := E.hProduct
  a := E.a
  b := E.b
  ha := E.ha
  hb := E.hb
  cH := fun d m => normalizer D E.b E.cU E.hcU d.val m
  c0 := fun m => normalizer D E.b E.cU E.hcU (r+1) m
  hcH := fun d m => normalizes D E.b E.cU E.hcU d.val m
  hc0 := fun m => target_normalizes_fixed D E.b E.cU E.hcU (r+1) F hpower E.hb m
  hXft := E.hXft
  hXqc := E.hXqc
  hXd := E.hXd
  hYft := E.hYft
  hYqc := E.hYqc
  hYd := E.hYd

/-- The actual normal-product comparison from the SAME derived image system. -/
def comparisonData {D : Data k} {r : ℕ} {F : End D.G}
    {hpower : D.psi ^ (r+1) = F} {N M : Type} [Group N] [Group M]
    (E : Input D r F hpower N M) : CompactSupportEquivariantContextR9.Input k (N × M) :=
  TrialityOriginalSkewSourceR50.comparisonData (toSkewData E)

end Feit.EvenDTrialityVaryingSkewSourceR55
