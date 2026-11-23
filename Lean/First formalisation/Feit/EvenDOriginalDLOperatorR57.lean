import Feit.EvenDOriginalDLOrdinaryR57
import Feit.EvenDOriginalOrdinaryCoordinatesR56

/-! Construct the original normal-coordinate operator input on the SAME raw
field, group, radical inclusion and corrected map. The finite point dictionary
identifies the original normal/lower groups with the actual fixed groups.
All varying images, quotients, regularity and image normalizers are constructed.
The ordinary field is proved from the registered general DL source on this
model and the fixed compact-support construction. The induction operator is
its literal coordinate transport. The existing radical comparison remains
visible; no original model, character, BDR or family population is inferred. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalDLOperatorR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open HomogeneousQuotientTranslationsR8 ClassicalCompactSupportInterfaceR8
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open EvenDOriginalDLOrdinaryR57 GeneralReductiveDLSourceR57
open EvenDOriginalAmbientFibreR44 EvenDOriginalVirtualMatchedR44

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance

section Varying
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  (D : Data K) (r : ℕ) (sigma : End D.G)
  (hpower : D.psi ^ (r+1) = sigma)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement K)
  (E : ParabolicData (F := F) D sigma hQuotient)
  (cU : fixedPoints K E.sigmaM → Aut D.U)
  (hcU : ∀ m, Normalizes K (i := D.i)
    (lowerPoint D sigma hQuotient E m) (cU m).hom)
  {N L : Type} [Group N] [Group L]
  (eN : N ≃* fixedPoints K sigma) (eL : L ≃* fixedPoints K E.sigmaM)

/-- All six quotient choices and locus conditions come from the actual
original image system; only its finite point coordinates are reindexed. -/
def varyingInput : EvenDTrialityVaryingSkewSourceR55.Input D r sigma hpower N L := by
  let g := EvenDTrialityVaryingRegularityR55.originalGeometry
    D r sigma hpower hQuotient hProduct
  exact {
    hQuotient := g.hQuotient
    Q := g.Q
    R0 := g.R0
    QG := g.QG
    RG := g.RG
    P := g.P
    S := g.S
    hProduct := g.hProduct
    a := (inclusion K sigma).comp eN.toMonoidHom
    b := (lowerPoint D sigma hQuotient E).comp eL.toMonoidHom
    ha := fun n => inclusion_fixed K sigma (eN n)
    hb := fun m => lowerPoint_fixed D sigma hQuotient E (eL m)
    cU := fun m => cU (eL m)
    hcU := fun m => hcU (eL m)
    hXft := g.hXft
    hXqc := g.hXqc
    hXd := g.hXd
    hYft := g.hYft
    hYqc := g.hYqc
    hYd := g.hYd }

/-- The existing skew comparison receives this constructed image system. -/
def varying : TrialityOriginalSkewSourceR50.SkewData K N L :=
  EvenDTrialityVaryingSkewSourceR55.toSkewData
    (varyingInput D r sigma hpower hQuotient hProduct E cU hcU eN eL)

private theorem zero_normalizes (m : fixedPoints K E.sigmaM) :
    Normalizes K (i := D.i) (lowerPoint D sigma hQuotient E m)
      (normalizer D (lowerPoint D sigma hQuotient E) cU hcU 0 m).hom := by
  have h := normalizes D (lowerPoint D sigma hQuotient E) cU hcU 0 m
  change Normalizes K (i := D.i)
    (lowerPoint D sigma hQuotient E m ≫ 𝟙 D.G.X)
    (normalizer D (lowerPoint D sigma hQuotient E) cU hcU 0 m).hom at h
  simpa only [Category.comp_id] using h

variable [IsAlgClosed K] [Algebra.IsAlgebraic F K] [Finite N] [Finite L]
local instance lowerFinite : Finite (fixedPoints K E.sigmaM) := E.finiteLower

/-- The required ordinary contraction on the literal constructed varying
target. Both finite coordinates and the irreducible character are transported
by the same equivalences; no trace or ordinary equality is a premise. -/
theorem varying_ordinary
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (P : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput P)
    {p : ℕ} [CharP K p] (hp : p.Prime) (C : PublishedCompactSupport K p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : OrdinaryInput P C) (ell : CoefficientPrime p)
    (beta : Irr L) (n : N) :
    let V := varying D r sigma hpower hQuotient hProduct E cU hcU eN eL
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target ell
        (TrialityOriginalSkewSourceR50.comparisonData V).targetAction)
      (beta : L → ℂ) n =
      (P.induction (originalModel D r sigma hpower hQuotient E)
        (VirtualFiberProduct.pullbackIrr eL.symm beta).closureValue (eN n) : ℂ) := by
  letI : Finite (fixedPoints K sigma) := E.finiteUpper
  let beta' := VirtualFiberProduct.pullbackIrr eL.symm beta
  let zU := normalizer D (lowerPoint D sigma hQuotient E) cU hcU 0
  let zJ := normalizer D (lowerPoint D sigma hQuotient E) cU hcU (r+1)
  have hzU := zero_normalizes D sigma hQuotient E cU hcU
  have hzJ := target_normalizes_fixed D (lowerPoint D sigma hQuotient E)
    cU hcU (r+1) sigma hpower (lowerPoint_fixed D sigma hQuotient E)
  let act := initialAction D r sigma hpower hQuotient E zU zJ hzU hzJ
  have ht : ∀ n m,
      eulerTrace C
        (TrialityOriginalSkewSourceR50.comparisonData
          (varying D r sigma hpower hQuotient hProduct E cU hcU eN eL)).target
        ell (TrialityOriginalSkewSourceR50.comparisonData
          (varying D r sigma hpower hQuotient hProduct E cU hcU eN eL)).targetAction (n,m) =
      eulerTrace C (initialGeometry D r sigma hpower hQuotient hProduct)
        ell act (eN n,eL m) := by
    intro n m
    rfl
  have hb : (beta : L → ℂ) = fun m => beta' (eL m) := by
    funext m
    simp only [beta', VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
  change FiniteBimoduleContractionR8.contract _ (beta : L → ℂ) n = _
  rw [hb]
  exact (FiniteBimoduleContractionEquivalenceR8.of_trace_equiv eN eL _ _ ht
    (beta' : fixedPoints K E.sigmaM → ℂ) n).trans
    (initial_ordinary D r sigma hpower hQuotient E zU zJ hzU hzJ
      hBackground hDescent hOrbit hProduct P hSource hp C hSupport hIso
      hOrdinary ell beta' (eN n))
end Varying

section Original
variable {S B : Type} [Group S] [Finite S] [Group B] [Finite B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)
local instance ambientFinite : Finite (A a) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
variable (raw : EvenDOriginalOrdinaryPreimageR48.RawSource
  (normal a) (lower a M b hab) ⊤)

/-- This base is literally the existing raw group's inclusion and map. -/
def originalBase
    (hi : IsClosedImmersion raw.i.hom.hom.left)
    (hft : LocallyOfFiniteType raw.G.X.hom) (hqc : QuasiCompact raw.G.X.hom)
    (haff : IsAffine raw.G.X.left)
    (hImage : EvenDTrialityA1CubedImageSourceR55.AffineImageStatement raw.k) :
    Data raw.k where
  U := raw.U
  G := raw.G
  i := raw.i
  psi := raw.psi
  hi := hi
  hft := hft
  hqc := hqc
  haff := haff
  hImage := hImage

variable
  (hi : IsClosedImmersion raw.i.hom.hom.left)
  (hft : LocallyOfFiniteType raw.G.X.hom) (hqc : QuasiCompact raw.G.X.hom)
  (haff : IsAffine raw.G.X.left)
  (hImage : EvenDTrialityA1CubedImageSourceR55.AffineImageStatement raw.k)
  {F : Type} [Field F] [Fintype F] [Algebra F raw.k]
  (E : ParabolicData (F := F)
    (originalBase a M b hab raw hi hft hqc haff hImage) raw.F raw.hQuotient)

/-- The original finite groups are identified with the actual fixed points,
including their literal maps into the SAME original raw ambient scheme. -/
structure PointDictionary where
  upper : S ≃* fixedPoints raw.k raw.F
  lower : M ≃* fixedPoints raw.k E.sigmaM
  upper_point : ∀ s, (inclusion raw.k raw.F) (upper s) =
    raw.eta (normalEquiv a s)
  lower_point : ∀ m, lowerPoint
    (originalBase a M b hab raw hi hft hqc haff hImage)
    raw.F raw.hQuotient E (lower m) = raw.eta (normalEquiv a (m : S))

variable
  (points : PointDictionary a M b hab raw hi hft hqc haff hImage E)
  (hperiod : raw.psi ^ (raw.r+1) = raw.F)
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement raw.k)
  (cU : fixedPoints raw.k E.sigmaM → Aut raw.U)
  (hcU : ∀ m, Normalizes raw.k (i := raw.i)
    (lowerPoint (originalBase a M b hab raw hi hft hqc haff hImage)
      raw.F raw.hQuotient E m) (cU m).hom)

/-- The same raw radical and corrected map supply every varying image and
quotient. The exact period identity is retained from the original corrected
root construction; it is not inferred from RawSource's wrapped hpower. -/
def originalVarying : TrialityOriginalSkewSourceR50.SkewData raw.k
    (normal a) ((normal a).subgroupOf (lower a M b hab)) :=
  varying (originalBase a M b hab raw hi hft hqc haff hImage)
    raw.r raw.F hperiod raw.hQuotient hProduct E cU hcU
    ((normalEquiv a).symm.trans points.upper)
    ((lowerNormalEquiv a M b hab).symm.trans points.lower)

/-- Its upper map is precisely the original normal-point map. -/
theorem originalVarying_upper (n : normal a) :
    (originalVarying a M b hab raw hi hft hqc haff hImage E points
      hperiod hProduct cU hcU).a n = raw.eta n := by
  change (inclusion raw.k raw.F) (points.upper ((normalEquiv a).symm n)) = raw.eta n
  rw [points.upper_point, MulEquiv.apply_symm_apply]

/-- Its lower map is the original lower inclusion followed by the SAME eta. -/
theorem originalVarying_lower (m : (normal a).subgroupOf (lower a M b hab)) :
    (originalVarying a M b hab raw hi hft hqc haff hImage E points
      hperiod hProduct cU hcU).b m =
      raw.eta (normalEquiv a (((lowerNormalEquiv a M b hab).symm m : M) : S)) := by
  change lowerPoint (originalBase a M b hab raw hi hft hqc haff hImage)
    raw.F raw.hQuotient E (points.lower ((lowerNormalEquiv a M b hab).symm m)) = _
  exact points.lower_point _

private def transportOperator {X Y X' Y' : Type}
    (eX : X ≃ X') (eY : Y ≃ Y')
    (R : (Y' → cyclotomicClosure) →ₗ[cyclotomicClosure] (X' → cyclotomicClosure)) :
    (Y → cyclotomicClosure) →ₗ[cyclotomicClosure] (X → cyclotomicClosure) where
  toFun f x := R (fun y => f (eY.symm y)) (eX x)
  map_add' f g := by
    funext x
    exact congrFun (R.map_add (fun y => f (eY.symm y)) (fun y => g (eY.symm y))) (eX x)
  map_smul' c f := by
    funext x
    exact congrFun (R.map_smul c (fun y => f (eY.symm y))) (eX x)

/-- The prescribed ordinary operator is transported from the published
induction on the same fixed groups by the exact original point dictionary. -/
def originalInduction (P : PublishedSource (F := F) (K := raw.k)) :
    (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure) :=
  transportOperator points.upper.toEquiv points.lower.toEquiv
    (P.induction (originalModel
      (originalBase a M b hab raw hi hft hqc haff hImage)
      raw.r raw.F hperiod raw.hQuotient E))

variable [Algebra.IsAlgebraic F raw.k]

/-- Remove the original operator input's ordinary-comparison premise using
the SAME constructed locus, action, compact-support theory and actual R.
The normal-radical comparison remains exactly the existing visible input. -/
def operatorInput
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (P : PublishedSource (F := F) (K := raw.k)) (hSource : ConstructionInput P)
    (hSupport : SupportInput raw.C) (hIso : IsomorphismTransportInput raw.C)
    (hOrdinary : OrdinaryInput P raw.C) (series : Set (Irr M))
    (hRadical : ∀ beta ∈ series, ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract raw.normalTrace
        (lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace raw.C
            (TrialityOriginalSkewSourceR50.comparisonData
              (originalVarying a M b hab raw hi hft hqc haff hImage E points
                hperiod hProduct cU hcU)).source
            raw.ell (TrialityOriginalSkewSourceR50.comparisonData
              (originalVarying a M b hab raw hi hft hqc haff hImage E points
                hperiod hProduct cU hcU)).sourceAction)
          (lowerCharacter a M b hab beta : _ → ℂ) n) :
    EvenDOriginalOperatorGeometryR50.Input a M b hab series
      (originalInduction a M b hab raw hi hft hqc haff hImage E points hperiod P) := by
  letI : Finite (fixedPoints raw.k E.sigmaM) := E.finiteLower
  refine {
    raw := raw
    varying := originalVarying a M b hab raw hi hft hqc haff hImage E points
      hperiod hProduct cU hcU
    support := hSupport
    iso := hIso
    ordinary := ?_
    radical := hRadical }
  intro beta _
  funext n
  let eN := (normalEquiv a).symm.trans points.upper
  let eL := (lowerNormalEquiv a M b hab).symm.trans points.lower
  have hv := varying_ordinary
    (originalBase a M b hab raw hi hft hqc haff hImage)
    raw.r raw.F hperiod raw.hQuotient hProduct E cU hcU eN eL
    hBackground hDescent raw.hOrbit P hSource raw.hp raw.C hSupport hIso hOrdinary
    raw.ell (lowerCharacter a M b hab beta) n
  have hb : (VirtualFiberProduct.pullbackIrr eL.symm
      (lowerCharacter a M b hab beta)).closureValue =
      fun m => beta.closureValue (points.lower.symm m) := by
    funext m
    apply Subtype.ext
    simp only [Irr.closureValue_coe, VirtualFiberProduct.pullbackIrr_apply,
      lowerCharacter, eL, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
      MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [hb] at hv
  exact hv

end Original
end Feit.EvenDOriginalDLOperatorR57
