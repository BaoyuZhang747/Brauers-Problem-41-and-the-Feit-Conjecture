import Feit.E7A1D6OriginalPositiveFamilyR58
import Feit.E7A1D6OriginalRelativeGeneratorsR57
import Feit.CarterActualWallWeylR17
import Feit.CarterGammaInvariantFormR17

/-! The SAME generated relative subgroup acts on six signed coordinate points.
The three actual wall-coordinate equations remain original structural inputs.
The index, permutation homomorphism, injectivity and generator images are
constructed together; the retained product-order proof is not repeated. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E7A1D6OriginalRelativeSixPointR58
open E7A1D6OriginalRelativeExclusionR57 E7A1D6OriginalRelativeQuotientR58
  E7A1D6OriginalPositiveFamilyR58 E7A1D6OriginalRelativeGeneratorsR57

/-- Positive and negative a, then positive v,u and negative v,u. -/
def sixPoint : Fin 6 → QuotientCoordinates :=
  ![(1, (0, 0)), (-1, (0, 0)), (0, (0, 1)), (0, (1, 0)),
    (0, (0, -1)), (0, (-1, 0))]

/-- The three original wall actions, before any finite permutation action. -/
def wallCoordinate : Fin 3 → QuotientCoordinates → QuotientCoordinates :=
  ![fun q => (-q.1, q.2), fun q => (q.1, (q.2.1, -q.2.2)),
    fun q => (q.1, (q.2.2, q.2.1))]

private theorem sixPoint_injective : Function.Injective sixPoint := by decide

private theorem wall_sixPoint (i : Fin 3) (j : Fin 6) :
    wallCoordinate i (sixPoint j) = sixPoint (standardGenerator i j) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem linear_ext_sixPoint
    (A B : QuotientCoordinates ≃ₗ[ℚ] QuotientCoordinates)
    (h : ∀ j, A (sixPoint j) = B (sixPoint j)) : A = B := by
  apply LinearEquiv.ext
  intro x
  have hx : x = (x.1 • sixPoint 0 + x.2.1 • sixPoint 3) + x.2.2 • sixPoint 2 := by
    ext <;> simp [sixPoint]
  rw [hx]
  simp only [map_add, map_smul, h 0, h 3, h 2]

private def wordGenerator {B W : Type*} [Group W] (s : B → W) (i : B) :
    InvolutionWordLengthR17.generated s := ⟨s i, Subgroup.subset_closure ⟨i, rfl⟩⟩

private theorem permutation_exists {B W : Type*} [Group W]
    (s : B → W) (hsq : ∀ i, s i * s i = 1)
    (A : InvolutionWordLengthR17.generated s →*
      QuotientCoordinates ≃ₗ[ℚ] QuotientCoordinates)
    (ell : B → Fin 3)
    (hgen : ∀ i j, A (wordGenerator s i) (sixPoint j) =
      sixPoint (standardGenerator (ell i) j))
    (w : InvolutionWordLengthR17.generated s) :
    ∃ pi : Equiv.Perm (Fin 6), ∀ j, A w (sixPoint j) = sixPoint (pi j) := by
  obtain ⟨word, rfl⟩ := InvolutionWordLengthR17.exists_word s hsq w
  induction word with
  | nil =>
    refine ⟨1, ?_⟩
    intro j
    change A 1 (sixPoint j) = sixPoint j
    exact congrArg (fun L : QuotientCoordinates ≃ₗ[ℚ] QuotientCoordinates => L (sixPoint j)) (map_one A)
  | cons i word ih =>
    obtain ⟨pi, hpi⟩ := ih
    refine ⟨standardGenerator (ell i) * pi, ?_⟩
    intro j
    have hc : InvolutionWordLengthR17.wordElement s (i :: word) =
        wordGenerator s i * InvolutionWordLengthR17.wordElement s word := by
      apply Subtype.ext
      rfl
    simp only [hc, map_mul, LinearEquiv.mul_apply, hpi, hgen, Equiv.Perm.mul_apply]

private theorem permutation_model {B W : Type*} [Group W]
    (s : B → W) (hsq : ∀ i, s i * s i = 1)
    (A : InvolutionWordLengthR17.generated s →*
      QuotientCoordinates ≃ₗ[ℚ] QuotientCoordinates)
    (hA : Function.Injective A) (ell : B → Fin 3)
    (hgen : ∀ i j, A (wordGenerator s i) (sixPoint j) =
      sixPoint (standardGenerator (ell i) j)) :
    ∃ model : InvolutionWordLengthR17.generated s →* Equiv.Perm (Fin 6),
      Function.Injective model ∧
      ∀ i, model (wordGenerator s i) = standardGenerator (ell i) := by
  let f := fun w => Classical.choose (permutation_exists s hsq A ell hgen w)
  have hf : ∀ w j, A w (sixPoint j) = sixPoint (f w j) :=
    fun w => Classical.choose_spec (permutation_exists s hsq A ell hgen w)
  let model : InvolutionWordLengthR17.generated s →* Equiv.Perm (Fin 6) :=
    { toFun := f
      map_one' := by
        apply Equiv.ext
        intro j
        apply sixPoint_injective
        calc
          sixPoint (f 1 j) = A 1 (sixPoint j) := (hf 1 j).symm
          _ = sixPoint j := by exact congrArg (fun L : QuotientCoordinates ≃ₗ[ℚ] QuotientCoordinates => L (sixPoint j)) (map_one A)
      map_mul' := by
        intro u v
        apply Equiv.ext
        intro j
        apply sixPoint_injective
        change sixPoint (f (u * v) j) = sixPoint (f u (f v j))
        calc
          _ = A (u * v) (sixPoint j) := (hf (u * v) j).symm
          _ = A u (A v (sixPoint j)) := congrArg (fun L : QuotientCoordinates ≃ₗ[ℚ] QuotientCoordinates => L (sixPoint j)) (map_mul A u v)
          _ = A u (sixPoint (f v j)) := congrArg (A u) (hf v j)
          _ = _ := hf u (f v j) }
  refine ⟨model, ?_, ?_⟩
  · intro u v huv
    apply hA
    apply linear_ext_sixPoint
    intro j
    exact (hf u j).trans ((congrArg (fun pi : Equiv.Perm (Fin 6) => sixPoint (pi j)) huv).trans (hf v j).symm)
  · intro i
    apply Equiv.ext
    intro j
    apply sixPoint_injective
    exact (hf (wordGenerator s i) j).symm.trans (hgen i j)

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
  CarterOriginalSimpleFamilyR55 CarterGammaSimpleReflectionPairsR17
  CarterGammaCoxeterPresentationR17 CarterGammaInvariantFormR17
  CarterRelativeActionR14 E7A1D6OriginalNormalizerBlockR58 E7OrderSixLattice

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (F : SimpleFamily C hgeo longest J rho)

local notation "s" => simpleReflection C hBN hroot hgeo longest J rho F.T F.hT
local notation "H" => InvolutionWordLengthR17.generated (s)

/-- Restrict the retained invariant action to the literal generated subgroup. -/
theorem generated_le_invariant : H ≤ invariantGroup C hgeo longest J rho := by
  apply (Subgroup.closure_le (invariantGroup C hgeo longest J rho)).mpr
  rintro w ⟨q, rfl⟩
  exact (chosenElement C hgeo longest J rho hBN hroot q (F.hT q q.property)).property

def generatedAction : H →* (X ⧸ C.rootSpan J) ≃ₗ[ℚ] (X ⧸ C.rootSpan J) :=
  (quotientAction C hgeo longest J rho).comp
    { toFun := fun w => ⟨w.val, generated_le_invariant C hBN hroot hgeo longest J rho F w.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

theorem generatedAction_injective (hJsub : J ⊆ b.support) :
    Function.Injective (generatedAction C hBN hroot hgeo longest J rho F) := by
  intro u v he
  apply Subtype.ext
  exact CarterFaithfulRelativeActionR17.eq_of_relativeEquiv_eq C J hJsub u.val v.val
    (generated_le_invariant C hBN hroot hgeo longest J rho F u.property).1
    (generated_le_invariant C hBN hroot hgeo longest J rho F v.property).1 he

private def coordinateAction (e : (X ⧸ C.rootSpan J) ≃ₗ[ℚ] QuotientCoordinates) :
    H →* QuotientCoordinates ≃ₗ[ℚ] QuotientCoordinates where
  toFun w := (e.symm.trans (generatedAction C hBN hroot hgeo longest J rho F w)).trans e
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change e (generatedAction C hBN hroot hgeo longest J rho F 1 (e.symm x)) = x
    rw [map_one]
    exact e.apply_symm_apply x
  map_mul' := by
    intro u v
    apply LinearEquiv.ext
    intro x
    change e (generatedAction C hBN hroot hgeo longest J rho F (u * v) (e.symm x)) =
      e (generatedAction C hBN hroot hgeo longest J rho F u
        (e.symm (e (generatedAction C hBN hroot hgeo longest J rho F v (e.symm x)))))
    simp only [e.symm_apply_apply, map_mul, LinearEquiv.mul_apply]

private theorem coordinateAction_injective (hJsub : J ⊆ b.support)
    (e : (X ⧸ C.rootSpan J) ≃ₗ[ℚ] QuotientCoordinates) :
    Function.Injective (coordinateAction C hBN hroot hgeo longest J rho F e) := by
  intro u v he
  apply generatedAction_injective C hBN hroot hgeo longest J rho F hJsub
  apply LinearEquiv.ext
  intro x
  have hx := LinearEquiv.congr_fun he (e x)
  change e (generatedAction C hBN hroot hgeo longest J rho F u (e.symm (e x))) =
    e (generatedAction C hBN hroot hgeo longest J rho F v (e.symm (e x))) at hx
  rw [e.symm_apply_apply] at hx
  exact e.injective hx

/-- The four final fields are obtained from the SAME original root/wall data.
The raw wall equation is quantified over the original root space, before the
finite permutation model. Source117 applicability is not inferred here. -/
theorem original_model
    (hJsub : J ⊆ b.support)
    (coordinates : X ≃ₗ[ℚ] RationalSpace) (simple : Fin 7 → I)
    (hsimple : ∀ i, coordinates (P.root (simple i)) = coordinateVector i)
    (hJ : J = d4Indices.image simple)
    (z : I → Lattice) (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a))
    (hSquare : NormalizerRootSquare C J coordinates rho)
    {K : Type*} [Field K] (sEvaluation : I → Kˣ)
    (hevaluation : ∀ a, sEvaluation a = (-1 : Kˣ) ^ (z a 0))
    (hPositive : ∀ a, b.IsPos a → sEvaluation a = 1 →
      coordinateMap (coordinates (P.root a)) = 0 ∨
      coordinateMap (coordinates (P.root a)) ∈ positiveCandidates)
    (roots : Fin 3 → I)
    (hroots : ∀ i, coordinateMap (coordinates (P.root (roots i))) = canonicalVector i)
    (hpos : ∀ i, b.IsPos (roots i)) (hout : ∀ i, roots i ∉ J)
    (bases : Fin 3 → P.Base) (hK : ∀ i, insert (roots i) J ⊆ (bases i).support)
    (hwall : ∀ i, (wall C longest (bases i) J (roots i)) ^ 2 = 1)
    (hpair : ∀ i, pairStabilizes C J rho (wall C longest (bases i) J (roots i)))
    (hdegrees : ∀ i, unequalRankOneDegrees C hgeo (bases i) J (roots i) (hK i) rho)
    (hcoordinate : ∀ (i : Fin 3) (x : X),
      coordinateMap (coordinates ((C.rootWeyl (wall C longest (bases i) J (roots i))) • x)) =
        wallCoordinate i (coordinateMap (coordinates x))) :
    ∃ (ell : F.T ≃ Fin 3) (model : H →* Equiv.Perm (Fin 6)),
      Function.Injective model ∧
      (∀ q, originalQuotient C J coordinates simple hsimple hJ q.val = canonicalVector (ell q)) ∧
      ∀ q, model (generator C hBN hroot hgeo longest J rho F.T F.hT q) =
        standardGenerator (ell q) := by
  let e := originalQuotient C J coordinates simple hsimple hJ
  obtain ⟨ell, hell⟩ := original_index C J coordinates simple hsimple hJ
    hBN hroot hgeo longest rho z hz hSquare sEvaluation hevaluation hPositive
    roots hroots hpos hout bases hK hwall hpair hdegrees F
  have hrootq (q : F.T) : q.val = relativeRoot C J (roots (ell q)) := by
    apply e.injective
    rw [hell]
    change canonicalVector (ell q) = e (Submodule.Quotient.mk (P.root (roots (ell q))))
    rw [originalQuotient_mk, hroots]
  have hchosen (q : F.T) : s q = wall C longest (bases (ell q)) J (roots (ell q)) := by
    have ha : roots (ell q) ∈ Gamma C hgeo longest J rho :=
      ⟨hout (ell q), bases (ell q), hK (ell q), hwall (ell q), hpair (ell q), hdegrees (ell q)⟩
    simpa only [simpleReflection, hrootq q] using
      CarterActualWallWeylR17.chosenWeyl_eq_wall C hBN hroot hgeo longest J hJsub rho
        (bases (ell q)) (roots (ell q)) ha (hK (ell q)) (hpair (ell q)).1 (hwall (ell q))
  have hact (q : F.T) (v : X ⧸ C.rootSpan J) :
      e (generatedAction C hBN hroot hgeo longest J rho F
        (generator C hBN hroot hgeo longest J rho F.T F.hT q) v) =
      wallCoordinate (ell q) (e v) := by
    refine Submodule.Quotient.induction_on _ v ?_
    intro x
    change e (Submodule.Quotient.mk ((C.rootWeyl (s q)) • x)) =
      wallCoordinate (ell q) (e (Submodule.Quotient.mk x))
    simp only [originalQuotient_mk, hchosen]
    exact hcoordinate (ell q) x
  have hgen (q : F.T) (j : Fin 6) :
      coordinateAction C hBN hroot hgeo longest J rho F e (wordGenerator (s) q) (sixPoint j) =
        sixPoint (standardGenerator (ell q) j) := by
    change e (generatedAction C hBN hroot hgeo longest J rho F
      (generator C hBN hroot hgeo longest J rho F.T F.hT q) (e.symm (sixPoint j))) = _
    rw [hact, e.apply_symm_apply, wall_sixPoint]
  obtain ⟨model, hinj, himage⟩ := permutation_model (s)
    (simpleReflection_sq C hBN hroot hgeo longest J rho F.T F.hT)
    (coordinateAction C hBN hroot hgeo longest J rho F e)
    (coordinateAction_injective C hBN hroot hgeo longest J rho F hJsub e) ell hgen
  exact ⟨ell, model, hinj, hell, himage⟩

end Feit.E7A1D6OriginalRelativeSixPointR58
