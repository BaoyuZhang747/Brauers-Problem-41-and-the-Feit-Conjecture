import Feit.EvenDOriginalImageProductR58
import Feit.EvenDOriginalDLVarietyR57
import Feit.HomogeneousSkewFixedPointsR8
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Product models on the actual positive-image family.
The component parabolic/root interpretation and standard product structural
facts remain explicit at the original fixed group. No reductive, Lang or
cohomology theory is reconstructed, and no comparison equality is an input.
The same finite product carries the ambient and Levi endomorphisms.
The constant model retains the supplied original image; the varying model
retains the literal targetGroup and subgroupStep. The original radical
quotient and normal-action attachment, dual/series interpretation and six
regularity domains remain separate applications of these concrete models. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalProductModelsR58
open GeneralReductiveDLSourceR57 EvenDTrialityVaryingImagesR55
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open GroupSchemeFixedPointActionR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open GroupSchemeFiniteProductGeometryR8
open HomogeneousQuotientSkewWordR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {k : Type} [Field k]

private def productLeviIso (J : Type) [Fintype J]
    (U M P : J → Grp (Over (Spec (CommRingCat.of k))))
    (component : ∀ j, (U j).X ⨯ (M j).X ≅ (P j).X) :
    (∏ᶜ U).X ⨯ (∏ᶜ M).X ≅ (∏ᶜ P).X :=
  prod.mapIso (overIso k J U) (overIso k J M) ≪≫
    (FiniteProductCoordinatesR8.pairingIso J (fun j => (U j).X)
      (fun j => (M j).X)).symm ≪≫
    Pi.mapIso component ≪≫ (overIso k J P).symm

private theorem productLeviIso_projection (J : Type) [Fintype J]
    (U M P : J → Grp (Over (Spec (CommRingCat.of k))))
    (component : ∀ j, (U j).X ⨯ (M j).X ≅ (P j).X) (j : J) :
    (productLeviIso J U M P component).hom ≫ (Pi.π P j).hom.hom =
      prod.map (Pi.π U j).hom.hom (Pi.π M j).hom.hom ≫ (component j).hom := by
  have hp : (overIso k J P).inv ≫ (Pi.π P j).hom.hom =
      Pi.π (fun j => (P j).X) j := by
    rw [← overIso_projection, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simp only [productLeviIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, hp,
    Pi.mapIso_hom_π, FiniteProductCoordinatesR8.pairingIso,
    FiniteProductCoordinatesR8.pairingInv, Pi.lift_π, Pi.lift_π_assoc]
  rw [← Category.assoc, prod.comp_lift]
  simp only [prod.mapIso_hom, prod.map_fst_assoc, prod.map_snd_assoc,
    overIso_projection]
  rw [prod.lift_fst_comp_snd_comp]

private theorem productLeviIso_apply (J : Type) [Fintype J]
    (U M P : J → Grp (Over (Spec (CommRingCat.of k))))
    (iU : ∀ j, U j ⟶ P j) (iM : ∀ j, M j ⟶ P j)
    (component : ∀ j, (U j).X ⨯ (M j).X ≅ (P j).X)
    (hcomponent : ∀ j (T : Over (Spec (CommRingCat.of k)))
      (u : T ⟶ (U j).X) (m : T ⟶ (M j).X),
      prod.lift u m ≫ (component j).hom =
        (u ≫ (iU j).hom.hom) * (m ≫ (iM j).hom.hom))
    (T : Over (Spec (CommRingCat.of k)))
    (u : T ⟶ (∏ᶜ U).X) (m : T ⟶ (∏ᶜ M).X) :
    prod.lift u m ≫ (productLeviIso J U M P component).hom =
      (u ≫ (inclusion k J P U iU).hom.hom) *
        (m ≫ (inclusion k J P M iM).hom.hom) := by
  apply GroupSchemeProductNormalizerR8.underlying_hom_ext k J P
  intro j
  rw [Category.assoc, productLeviIso_projection, ← Category.assoc,
    prod.lift_map, hcomponent]
  rw [MonObj.mul_comp]
  have hu := congrArg (fun f => f.hom.hom) (inclusion_projection k J P U iU j)
  have hm := congrArg (fun f => f.hom.hom) (inclusion_projection k J P M iM j)
  change (inclusion k J P U iU).hom.hom ≫ (Pi.π P j).hom.hom =
    (Pi.π U j).hom.hom ≫ (iU j).hom.hom at hu
  change (inclusion k J P M iM).hom.hom ≫ (Pi.π P j).hom.hom =
    (Pi.π M j).hom.hom ≫ (iM j).hom.hom at hm
  simp only [Category.assoc, hu, hm]

/-- The actual component image parabolics, each with the SAME specified Levi.
The root/parabolic interpretation of these data is the precise retained
structural input, not supplied by the scheme-image theorem alone. -/
structure ImageParabolics (D : Data k) (J : Type) [Fintype J] (n : J → ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G) where
  P : J → Grp (Over (Spec (CommRingCat.of k)))
  iP : ∀ j, P j ⟶ D.G
  iU : ∀ j, (image D (n j)).J ⟶ P j
  iM : ∀ j, M ⟶ P j
  factorU : ∀ j, iU j ≫ iP j = (image D (n j)).j
  factorM : ∀ j, iM j ≫ iP j = ell
  closedP : ∀ j, IsClosedImmersion (iP j).hom.hom.left
  closedM : ∀ j, IsClosedImmersion (iM j).hom.hom.left
  componentLevi : ∀ j, (image D (n j)).J.X ⨯ M.X ≅ (P j).X
  componentLevi_apply : ∀ j (T : Over (Spec (CommRingCat.of k)))
    (u : T ⟶ (image D (n j)).J.X) (m : T ⟶ M.X),
    prod.lift u m ≫ (componentLevi j).hom =
      (u ≫ (iU j).hom.hom) * (m ≫ (iM j).hom.hom)

private theorem product_factor {D : Data k} {J : Type} [Fintype J] {n : J → ℕ}
    {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
    (A : ImageParabolics D J n M ell) :
    inclusion k J A.P (fun j => (image D (n j)).J) A.iU ≫
      inclusion k J (fun _ => D.G) A.P A.iP =
    inclusion k J (fun _ => D.G) (fun j => (image D (n j)).J)
      (fun j => (image D (n j)).j) := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, inclusion_projection, ← Category.assoc,
    inclusion_projection, Category.assoc, A.factorU, inclusion_projection]

private theorem product_levi_factor {D : Data k} {J : Type} [Fintype J] {n : J → ℕ}
    {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
    (A : ImageParabolics D J n M ell) :
    inclusion k J A.P (fun _ => M) A.iM ≫
      inclusion k J (fun _ => D.G) A.P A.iP =
    inclusion k J (fun _ => D.G) (fun _ => M) (fun _ => ell) := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, inclusion_projection, ← Category.assoc,
    inclusion_projection, Category.assoc, A.factorM, inclusion_projection]

private theorem product_stable_levi {D : Data k} {J : Type} [Fintype J] {n : J → ℕ}
    {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
    (A : ImageParabolics D J n M ell) (e : Equiv.Perm J) (psiM : End M)
    (hrestrict : psiM ≫ ell = ell ≫ D.psi) :
    groupMap k J (fun _ => M) (fun _ => M) e (fun _ => psiM) ≫
      inclusion k J A.P (fun _ => M) A.iM ≫
      inclusion k J (fun _ => D.G) A.P A.iP =
    inclusion k J A.P (fun _ => M) A.iM ≫
      inclusion k J (fun _ => D.G) A.P A.iP ≫
      groupMap k J (fun _ => D.G) (fun _ => D.G) e (fun _ => D.psi) := by
  rw [product_levi_factor, ← Category.assoc, product_levi_factor]
  exact (inclusion_square k J (fun _ => D.G) (fun _ => M)
    (fun _ => D.G) (fun _ => M) (fun _ => ell) (fun _ => ell)
    e (fun _ => D.psi) (fun _ => psiM) (fun _ => hrestrict.symm)).symm

/-- Quotient by the actual product parabolic, used only for its properness
domain. The original radical quotients Q/R/intersection P are not replaced. -/
def parabolicQuotient {D : Data k} {J : Type} [Fintype J] {n : J → ℕ}
    {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
    (A : ImageParabolics D J n M ell)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    QuotientData k (∏ᶜ fun _ : J => D.G) (∏ᶜ A.P)
      (inclusion k J (fun _ => D.G) A.P A.iP) :=
  EvenDTrialityA1CubedQuotientSourceR55.closedQuotient k _
    (inclusion_isClosedImmersion k J (fun _ => D.G) A.P A.iP A.closedP)
    (locallyOfFiniteType k J (fun _ => D.G) (fun _ => D.hft))
    (quasiCompact k J (fun _ => D.G) (fun _ => D.hqc))
    (isAffine k J (fun _ => D.G) (fun _ => D.haff)) hQuotient

/- Private common assembly. The public constant/varying applications must
specialize the finite-point facts from the original powers and the image
map from the original chosen V or the actual transition product. -/
private def assembleModel {F : Type} [Field F] [Fintype F] [Algebra F k]
    (D : Data k) (J : Type) [Fintype J] (e : Equiv.Perm J) (n : J → ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G)
    (psiM : End M) (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (A : ImageParabolics D J n M ell)
    (sigmaG : End (∏ᶜ fun _ : J => D.G))
    (sigmaM : End (∏ᶜ fun _ : J => M))
    (hSigmaG : sigmaG = groupMap k J (fun _ => D.G) (fun _ => D.G)
      e (fun _ => D.psi))
    (hSigmaM : sigmaM = groupMap k J (fun _ => M) (fun _ => M)
      e (fun _ => psiM))
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hReductive : Reductive k (∏ᶜ fun _ : J => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : J => M))
    (hComplete : CompleteQuotient (parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (inclusion k J A.P (fun j => (image D (n j)).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain F k (∏ᶜ fun _ : J => D.G) sigmaG)
    (hUpper : Finite (fixedPoints k sigmaG))
    (hLower : Finite (fixedPoints k sigmaM))
    (V : Grp (Over (Spec (CommRingCat.of k))))
    (j : V ⟶ ∏ᶜ fun _ : J => D.G)
    (hj : IsClosedImmersion j.hom.hom.left)
    (q : (∏ᶜ fun a => (image D (n a)).J) ⟶ V)
    (hq : q ≫ j =
      inclusion k J (fun _ => D.G) (fun a => (image D (n a)).J)
          (fun a => (image D (n a)).j) ≫
        sigmaG)
    (hqInjective : Function.Injective q.hom.hom.left.appTop) : Model F k where
  G := ∏ᶜ fun _ : J => D.G
  P := ∏ᶜ A.P
  U := ∏ᶜ fun a => (image D (n a)).J
  M := ∏ᶜ fun _ : J => M
  J := V
  iP := inclusion k J (fun _ => D.G) A.P A.iP
  iU := inclusion k J A.P (fun a => (image D (n a)).J) A.iU
  iM := inclusion k J A.P (fun _ => M) A.iM
  sigma := sigmaG
  sigmaM := sigmaM
  j := j
  step := q
  reductive := hReductive
  parabolicVariety := hParabolic
  leviVariety := hLevi
  closedP := inclusion_isClosedImmersion k J (fun _ => D.G) A.P A.iP A.closedP
  closedM := inclusion_isClosedImmersion k J A.P (fun _ => M) A.iM A.closedM
  parabolicQuotient := parabolicQuotient A hQuotient
  complete := hComplete
  radical := hUnipotentRadical
  leviProduct := productLeviIso J (fun a => (image D (n a)).J) (fun _ => M)
    A.P A.componentLevi
  leviProduct_apply := productLeviIso_apply J (fun a => (image D (n a)).J)
    (fun _ => M) A.P A.iU A.iM A.componentLevi A.componentLevi_apply
  positiveFrobenius := hPositive
  stableLevi := by
    rw [hSigmaG, hSigmaM]
    exact product_stable_levi A e psiM hrestrict
  closedImage := hj
  imageFactorization := by
    rw [← Category.assoc, product_factor]
    exact hq
  imageIdeal := by
    letI := isAffine k J (fun _ => D.G) (fun _ => D.haff)
    rw [← Category.assoc, product_factor, ← hq]
    exact (AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective
      q.hom.hom.left j.hom.hom.left hqInjective).symm
  finiteUpper := hUpper
  finiteLower := hLower

private theorem rotation_eq_predecessor (r : ℕ) (j : Fin (r+1)) :
    (finRotate (r+1)).symm j = HomogeneousQuotientSkewWordR8.predecessor r j := by
  apply (finRotate (r+1)).injective
  rw [Equiv.apply_symm_apply]
  refine Fin.cases ?_ (fun a => ?_) j
  · exact (finRotate_last (n := r)).symm
  · exact (finRotate_of_lt a.isLt).symm

private theorem cyclicEnd_eq (r : ℕ)
    (G : Grp (Over (Spec (CommRingCat.of k)))) (psi : End G) :
    groupMap k (Fin (r+1)) (fun _ => G) (fun _ => G)
      (finRotate (r+1)).symm (fun _ => psi) =
    groupMap k (Fin (r+1)) (fun _ => G) (fun _ => G)
      (HomogeneousQuotientSkewWordR8.predecessor r)
      (HomogeneousQuotientSkewWordR8.ambientStep k r G (Iso.refl G) psi) := by
  apply Pi.hom_ext
  intro j
  rw [groupMap_projection, groupMap_projection, rotation_eq_predecessor]
  have he : HomogeneousQuotientSkewWordR8.ambientStep k r G (Iso.refl G) psi j = psi := by
    refine Fin.cases ?_ (fun _ => rfl) j
    exact Category.comp_id psi
  rw [he]

private theorem cyclicFinite (r : ℕ)
    (G : Grp (Over (Spec (CommRingCat.of k)))) (psi F : End G)
    (hpower : psi ^ (r+1) = F) [Finite (fixedPoints k F)] :
    Finite (fixedPoints k
      (groupMap k (Fin (r+1)) (fun _ => G) (fun _ => G)
        (finRotate (r+1)).symm (fun _ => psi))) := by
  rw [cyclicEnd_eq]
  have hp : psi ^ (r+1) = F ≫ (Iso.refl G).hom := by
    simpa only [Iso.refl_hom, Category.comp_id] using hpower
  exact Finite.of_equiv (fixedPoints k F)
    (HomogeneousSkewFixedPointsR8.fixedIso k r G (Iso.refl G) psi F hp).toEquiv

private theorem lastDegree (r : ℕ) :
    ((finRotate (r+1)).symm (0 : Fin (r+1))).val + 1 = r+1 := by
  rw [rotation_eq_predecessor]
  rfl

private theorem succDegree (r : ℕ) (a : Fin r) :
    ((finRotate (r+1)).symm a.succ).val + 1 = a.succ.val := by
  rw [rotation_eq_predecessor]
  rfl

private theorem family_image_transport
    (G : Grp (Over (Spec (CommRingCat.of k))))
    (H : ℕ → Grp (Over (Spec (CommRingCat.of k))))
    (i : ∀ n, H n ⟶ G) (a b : ℕ) (h : a=b) :
    eqToHom (congrArg H h) ≫ i b = i a := by
  cases h
  simp

private def familyTargetComponentIso
    (H : ℕ → Grp (Over (Spec (CommRingCat.of k)))) (r : ℕ) (j : Fin (r+1)) :
    H (((finRotate (r+1)).symm j).val+1) ≅
      targetGroup k r (fun a : Fin (r+1) => H a.val) (H (r+1)) j := by
  refine Fin.cases ?_ (fun a => ?_) j
  · exact eqToIso (congrArg H (lastDegree r))
  · exact eqToIso (congrArg H (succDegree r a))

private theorem familyTargetComponentIso_inclusion
    (G : Grp (Over (Spec (CommRingCat.of k))))
    (H : ℕ → Grp (Over (Spec (CommRingCat.of k))))
    (i : ∀ n, H n ⟶ G) (r : ℕ) (j : Fin (r+1)) :
    (familyTargetComponentIso H r j).hom ≫
      targetInclusion k r G (fun a : Fin (r+1) => H a.val)
        (H (r+1)) (fun a : Fin (r+1) => i a.val) (i (r+1)) j =
      i (((finRotate (r+1)).symm j).val+1) := by
  refine Fin.cases ?_ (fun a => ?_) j
  · dsimp only [familyTargetComponentIso, targetInclusion, targetGroup,
      Fin.cases_zero, Fin.cases_succ]
    exact family_image_transport G H i _ _ (lastDegree r)
  · dsimp only [familyTargetComponentIso, targetInclusion, targetGroup,
      Fin.cases_zero, Fin.cases_succ]
    exact family_image_transport G H i _ _ (succDegree r a)

private def targetComponentIso (D : Data k) (r : ℕ) (j : Fin (r+1)) :
    (image D (((finRotate (r+1)).symm j).val+1)).J ≅
      targetGroup k r (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J j :=
  familyTargetComponentIso (fun n => (image D n).J) r j

private theorem targetComponentIso_inclusion (D : Data k) (r : ℕ) (j : Fin (r+1)) :
    (targetComponentIso D r j).hom ≫
      targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
        (image D (r+1)).j j =
      (image D (((finRotate (r+1)).symm j).val+1)).j :=
  familyTargetComponentIso_inclusion D.G (fun n => (image D n).J)
    (fun n => (image D n).j) r j

private def targetProductIso (D : Data k) (r : ℕ) :
    (∏ᶜ fun j => (image D (((finRotate (r+1)).symm j).val+1)).J) ≅
      ∏ᶜ targetGroup k r (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J :=
  Pi.mapIso (targetComponentIso D r)

private theorem targetProductIso_inclusion (D : Data k) (r : ℕ) :
    (targetProductIso D r).hom ≫
      inclusion k (Fin (r+1)) (fun _ => D.G)
        (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
        (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
          (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
          (image D (r+1)).j) =
      inclusion k (Fin (r+1)) (fun _ => D.G)
        (fun j => (image D (((finRotate (r+1)).symm j).val+1)).J)
        (fun j => (image D (((finRotate (r+1)).symm j).val+1)).j) := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, inclusion_projection, ← Category.assoc]
  rw [show (targetProductIso D r).hom ≫ Pi.π _ j =
    Pi.π _ j ≫ (targetComponentIso D r j).hom from Pi.mapIso_hom_π _ _]
  rw [Category.assoc, targetComponentIso_inclusion, inclusion_projection]

private theorem target_closed (D : Data k) (r : ℕ) :
    IsClosedImmersion (inclusion k (Fin (r+1)) (fun _ => D.G)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
        (image D (r+1)).j)).hom.hom.left := by
  apply inclusion_isClosedImmersion
  intro j
  refine Fin.cases ?_ (fun a => ?_) j
  · exact (image D (r+1)).closed
  · exact (image D a.succ.val).closed

private theorem literal_step_square (D : Data k) (r : ℕ) :
    groupMap k (Fin (r+1)) (fun a : Fin (r+1) => (image D a.val).J)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (predecessor r)
      (subgroupStep k r (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (transition D r) (fun a : Fin r => transition D a.val)) ≫
      inclusion k (Fin (r+1)) (fun _ => D.G)
        (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
        (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
          (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
          (image D (r+1)).j) =
    inclusion k (Fin (r+1)) (fun _ => D.G)
      (fun a : Fin (r+1) => (image D a.val).J) (fun a => (image D a.val).j) ≫
      groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) := by
  symm
  apply inclusion_square
  intro j
  exact HomogeneousQuotientSkewWordR8.step_square k r D.G
    (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J
    (fun a : Fin (r+1) => (image D a.val).j) (image D (r+1)).j
    (Iso.refl D.G) D.psi (transition D r) (fun a : Fin r => transition D a.val)
    (by simpa only [Iso.refl_inv, Category.comp_id, Fin.val_last] using transition_square D r)
    (fun a => transition_square D a.val) j

private theorem literal_step_injective (D : Data k) (r : ℕ) :
    Function.Injective (groupMap k (Fin (r+1))
      (fun a : Fin (r+1) => (image D a.val).J)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (predecessor r)
      (subgroupStep k r (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (transition D r) (fun a : Fin r => transition D a.val))).hom.hom.left.appTop := by
  let q := groupMap k (Fin (r+1)) (fun a : Fin (r+1) => (image D a.val).J)
    (fun j => (image D (((finRotate (r+1)).symm j).val+1)).J)
    (finRotate (r+1)).symm (fun j => transition D (((finRotate (r+1)).symm j).val))
  let j := inclusion k (Fin (r+1)) (fun _ => D.G)
    (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
    (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
      (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
      (image D (r+1)).j)
  letI : IsClosedImmersion j.hom.hom.left := target_closed D r
  letI : Mono j := GroupSchemeImageAutomorphismR8.inclusion_mono k j
  have hq : groupMap k (Fin (r+1)) (fun a : Fin (r+1) => (image D a.val).J)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (predecessor r)
      (subgroupStep k r (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (transition D r) (fun a : Fin r => transition D a.val)) =
      q ≫ (targetProductIso D r).hom := by
    apply (cancel_mono j).mp
    rw [Category.assoc, targetProductIso_inclusion, literal_step_square]
    rw [← inclusion_square k (Fin (r+1)) (fun _ => D.G)
      (fun a : Fin (r+1) => (image D a.val).J) (fun _ => D.G)
      (fun a => (image D (((finRotate (r+1)).symm a).val+1)).J)
      (fun a => (image D a.val).j)
      (fun a => (image D (((finRotate (r+1)).symm a).val+1)).j)
      (finRotate (r+1)).symm (fun _ => D.psi)
      (fun a => transition D (((finRotate (r+1)).symm a).val))
      (fun a => transition_square D (((finRotate (r+1)).symm a).val))]
    rw [cyclicEnd_eq]
  rw [hq]
  have hqInj := EvenDOriginalImageProductR58.transition_product_coordinates
    k D (Fin (r+1)) (finRotate (r+1)).symm (fun a => a.val)
  let e := ((Grp.forget (Over (Spec (CommRingCat.of k)))).mapIso
    (targetProductIso D r))
  let es := (Over.forget (Spec (CommRingCat.of k))).mapIso e
  letI : IsIso (Scheme.Γ.map es.hom.op) := Functor.map_isIso Scheme.Γ es.hom.op
  have he : Function.Injective es.hom.appTop :=
    (ConcreteCategory.bijective_of_isIso (Scheme.Γ.map es.hom.op)).1
  exact hqInj.comp he

/-- The constant radical product uses the original supplied schematic image
V, j and qImage verbatim. It does not choose a second image or quotient. -/
def constantProductModel {F : Type} [Field F] [Fintype F] [Algebra F k]
    (D : Data k) (r : ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G)
    (psiM : End M) (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (FG : End D.G) (FM : End M)
    (hpowerG : D.psi ^ (r+1) = FG) (hpowerM : psiM ^ (r+1) = FM)
    [Finite (fixedPoints k FG)] [Finite (fixedPoints k FM)]
    (A : ImageParabolics D (Fin (r+1)) (fun _ => 0) M ell)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r+1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r+1) => M))
    (hComplete : CompleteQuotient (parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (inclusion k (Fin (r+1)) A.P (fun _ => D.U) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain F k (∏ᶜ fun _ : Fin (r+1) => D.G)
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)))
    (V : Grp (Over (Spec (CommRingCat.of k))))
    (j : V ⟶ ∏ᶜ fun _ : Fin (r+1) => D.G)
    (hj : IsClosedImmersion j.hom.hom.left)
    (qImage : (∏ᶜ fun _ : Fin (r+1) => D.U) ⟶ V)
    (hImageSquare : qImage ≫ j =
      inclusion k (Fin (r+1)) (fun _ => D.G) (fun _ => D.U) (fun _ => D.i) ≫
        SkewGroupSchemeFixedR8.skewEnd D.G (1 : Aut D.G) D.psi (r+1))
    (hImageInjective : Function.Injective qImage.hom.hom.left.appTop) : Model F k := by
  have hUp : Finite (fixedPoints k
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi))) := by
    rw [← cyclicEnd_eq]
    exact cyclicFinite r D.G D.psi FG hpowerG
  have hLo : Finite (fixedPoints k
      (groupMap k (Fin (r+1)) (fun _ => M) (fun _ => M)
        (predecessor r) (ambientStep k r M (Iso.refl M) psiM))) := by
    rw [← cyclicEnd_eq]
    exact cyclicFinite r M psiM FM hpowerM
  apply assembleModel D (Fin (r+1)) (finRotate (r+1)).symm (fun _ => 0)
    M ell psiM hrestrict A
    (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
      (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi))
    (groupMap k (Fin (r+1)) (fun _ => M) (fun _ => M)
      (predecessor r) (ambientStep k r M (Iso.refl M) psiM))
    (cyclicEnd_eq r D.G D.psi).symm (cyclicEnd_eq r M psiM).symm
    hQuotient hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive
    hUp hLo V j hj qImage ?_ hImageInjective
  change qImage ≫ j =
    inclusion k (Fin (r+1)) (fun _ => D.G) (fun _ => D.U) (fun _ => D.i) ≫
      groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)
  rw [groupMap_eq_skew k r D.G (Iso.refl D.G) D.psi]
  exact hImageSquare

/-- The varying radical product uses the existing targetGroup, its literal
targetInclusion and the original subgroupStep. Coordinate injectivity and
the schematic image ideal are derived from the same positive-image maps. -/
def varyingProductModel {F : Type} [Field F] [Fintype F] [Algebra F k]
    (D : Data k) (r : ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G)
    (psiM : End M) (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (FG : End D.G) (FM : End M)
    (hpowerG : D.psi ^ (r+1) = FG) (hpowerM : psiM ^ (r+1) = FM)
    [Finite (fixedPoints k FG)] [Finite (fixedPoints k FM)]
    (A : ImageParabolics D (Fin (r+1)) (fun a => a.val) M ell)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r+1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r+1) => M))
    (hComplete : CompleteQuotient (parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (inclusion k (Fin (r+1)) A.P (fun a : Fin (r+1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain F k (∏ᶜ fun _ : Fin (r+1) => D.G)
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi))) : Model F k := by
  have hUp : Finite (fixedPoints k
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi))) := by
    rw [← cyclicEnd_eq]
    exact cyclicFinite r D.G D.psi FG hpowerG
  have hLo : Finite (fixedPoints k
      (groupMap k (Fin (r+1)) (fun _ => M) (fun _ => M)
        (predecessor r) (ambientStep k r M (Iso.refl M) psiM))) := by
    rw [← cyclicEnd_eq]
    exact cyclicFinite r M psiM FM hpowerM
  exact assembleModel D (Fin (r+1)) (finRotate (r+1)).symm (fun a => a.val)
    M ell psiM hrestrict A
    (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
      (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi))
    (groupMap k (Fin (r+1)) (fun _ => M) (fun _ => M)
      (predecessor r) (ambientStep k r M (Iso.refl M) psiM))
    (cyclicEnd_eq r D.G D.psi).symm (cyclicEnd_eq r M psiM).symm
    hQuotient hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive
    hUp hLo
    (∏ᶜ targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
    (inclusion k (Fin (r+1)) (fun _ => D.G)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
        (image D (r+1)).j))
    (target_closed D r)
    (groupMap k (Fin (r+1)) (fun a : Fin (r+1) => (image D a.val).J)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (predecessor r)
      (subgroupStep k r (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (transition D r) (fun a : Fin r => transition D a.val)))
    (literal_step_square D r) (literal_step_injective D r)

end Feit.EvenDOriginalProductModelsR58
