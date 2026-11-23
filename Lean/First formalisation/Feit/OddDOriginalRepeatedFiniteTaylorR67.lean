import Feit.OddDOriginalRepeatedRationalClassesR67

/-! Actual finite rational classes and the original repeated-parts y1 total.
The group is the literal fixed subgroup of the SAME regular Frobenius. Its
class set is the fibre of the actual class map to the geometric group.
Representative membership and c0 are constructed; all component inputs come
from the accepted original all-class theorem. Taylor, normalized local-system,
original Springer/GGGR and degree-polynomial applicability remain explicit.
No component order, all-class fixedness or unweighted total is supplied.
Original algebraic models and the later G6 orbit/character conclusions remain. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
open scoped BigOperators
open Polynomial
namespace Feit.OddDOriginalRepeatedFiniteTaylorR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedProjectiveCentralizerR67 OddDOriginalRepeatedProjectiveComponentR67
open OddDOriginalRepeatedRegularCentralizerR67 OddDOriginalRepeatedRegularComponentR67
open OddDOriginalRepeatedReductionFrobeniusR67 OddDOriginalRepeatedQuotientFrobeniusR67
open OddDOriginalRepeatedRationalClassesR67 OddDOriginalCuspDenominatorR59
open OddDOriginalDiagonalQuotientR57 OddDOriginalBoundaryCoordinatesR57
open AllCharacteristicCayleyR2
universe v
variable {K : Type} [Field K] [IsAlgClosed K]

section FiniteClassFibre
variable {H : Type} [Group H]

/-- The literal finite fixed-point subgroup; finiteness remains explicit. -/
abbrev fixedGroup (F : H →* H) := F.eqLocus (MonoidHom.id H)

/-- Exactly the finite classes in the selected geometric conjugacy class. -/
def rationalClassFibre (F : H →* H) (a : H) : Set (ConjClasses (fixedGroup F)) :=
  {c | ConjClasses.map (fixedGroup F).subtype c = ConjClasses.mk a}

theorem representative_in_geometric_class (F : H →* H) (a : H)
    (r : rationalClassFibre F a → fixedGroup F)
    (hr : ∀ c, ConjClasses.mk (r c) = c.val) (c : rationalClassFibre F a) :
    IsConj a (r c).val := by
  have h := (congrArg (ConjClasses.map (fixedGroup F).subtype) (hr c)).trans c.property
  change ConjClasses.mk (r c).val = ConjClasses.mk a at h
  exact (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm

def finiteRepresentative (F : H →* H) (a : H)
    (r : rationalClassFibre F a → fixedGroup F)
    (hr : ∀ c, ConjClasses.mk (r c) = c.val) (c : rationalClassFibre F a) :
    OddDOriginalRepeatedRationalClassesR67.RationalConjugate F a :=
  ⟨(r c).val, (r c).property, representative_in_geometric_class F a r hr c⟩

theorem finiteRepresentative_val (F : H →* H) (a : H)
    (r : rationalClassFibre F a → fixedGroup F)
    (hr : ∀ c, ConjClasses.mk (r c) = c.val) (c : rationalClassFibre F a) :
    (finiteRepresentative F a r hr c).val = (r c).val := rfl

def baseClass (F : H →* H) (a : H) (ha : F a=a) : rationalClassFibre F a :=
  ⟨ConjClasses.mk (⟨a,ha⟩ : fixedGroup F), rfl⟩

theorem baseClass_val (F : H →* H) (a : H) (ha : F a=a) :
    (baseClass F a ha).val = ConjClasses.mk (⟨a,ha⟩ : fixedGroup F) := rfl
end FiniteClassFibre


section Original
variable {s t : ℕ} (lengths : SignIndex s t → ℕ)
variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)
variable (bits : ∀ i, Factor B i →* Multiplicative (ZMod 2))
variable (D : OrthogonalDeterminantDictionary (fun i => ↥(Factor B i)) (factorMatrix B) bits)
variable (h2 : (2 : K) ≠ 0) (hodd : ∀ i, Odd (lengths i))
variable (uSO : naturalSO J 0) (hu : IsNilpotent (uSO.val.val.val - 1))
variable (hX : X = cayley (1 / 2 : K) (1 / 2 : K) uSO.val.val.val)
variable (A : AlgebraicComponentLanguage.{0,v} K) (P : CentralCoverLanguage A)
variable (Spin : Type) [Group Spin]
variable (spinGeometry : A.Geometry Spin) (ambientSOGeometry : A.Geometry ↥(naturalSO J 0))
variable (adjointGeometry : A.Geometry (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (piSO : Spin →* naturalSO J 0) (uSpin : Spin)
variable (coverLaw : PublishedCentralCoverLaw A P)
variable (S : OriginalSpinInput lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin)
variable (alpha beta : Subgroup.center Spin →* Kˣ)
variable (hfaith : Function.Injective (terminalCentreMap alpha beta))
variable (eAdj : Spin ⧸ Subgroup.center Spin ≃* (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (hAdj : ∀ a : Spin, eAdj (QuotientGroup.mk' (Subgroup.center Spin) a) =
  ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) (piSO a))

variable (R : RegularComponentLanguage A)
variable (unitGeometry : A.Geometry Kˣ)
variable (torusGeometry : A.Geometry (AlgebraicTorus K))
variable (spinTorusGeometry : A.Geometry (Spin × AlgebraicTorus K))
variable (regularAmbientGeometry : A.Geometry (RegularAmbient alpha beta))
variable (regularCentralizerGeometry : A.Geometry (RegularCentralizer alpha beta uSpin))
variable (targetGeometry : A.Geometry (ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO))
variable (connectedLaws : PublishedConnectedImageLaws A R)
variable (componentLaws : PublishedComponentLaws A)
variable (C : OriginalRegularGeometry lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj
  R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry)
variable (ambientGeometry : A.Geometry ↥(orthogonalCentralizer J X))
variable (factorGeometry : ∀ i, A.Geometry ↥(Factor B i))
variable (productGeometry : A.Geometry (∀ i, Factor B i))
variable (soGeometry : A.Geometry ↥(naturalSO J X))
variable (G : OriginalGeometricInput lengths J X B reduce A
  ambientGeometry factorGeometry productGeometry soGeometry)
variable (imageLaw : PublishedComponentImageLaw A)
variable (T : OriginalProjectiveGeometry lengths J X B reduce embed L bits D h2 hodd uSO hu hX A adjointGeometry soGeometry targetGeometry)

variable (sigma : K →+* K)
variable (FC : orthogonalCentralizer J X →* orthogonalCentralizer J X)
variable (U : RadicalLanguage A) (radicalLaws : PublishedRadicalLaws A U)
variable (M : OriginalRationalTensorInput lengths J X B reduce sigma FC A U ambientGeometry)
variable (FS : Spin →* Spin) (hFS : Function.Surjective FS)
variable (huSpin : FS uSpin = uSpin)
variable (hpi : ∀ a : Spin, (piSO (FS a)).val.val.val =
  ((piSO a).val.val.val).map sigma)
variable (FT : AlgebraicTorus K →* AlgebraicTorus K)
variable (hterminal : ∀ z, FT (terminalCentreMap alpha beta z) =
  terminalCentreMap alpha beta (centerFrobenius FS hFS z))


variable (classGeometry : ∀ c : RationalConjugate (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin),
  A.Geometry (Centralizer c.val))
variable (hClassModel : ∀ c, A.SubgroupModel regularAmbientGeometry
  (Centralizer c.val) (classGeometry c))
variable (hConjugation : ∀ c, A.Regular regularCentralizerGeometry (classGeometry c)
  (rationalCentralizerTransport (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) c).toMonoidHom)

variable [Finite (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal))]
variable (r : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) → (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal)))
variable (hr : ∀ c, ConjClasses.mk (r c) = c.val)

include hfaith hpi hterminal hClassModel in
/-- The manuscript total for the SAME rho and its actual rational wavefront
classes, with the geometric component hypotheses discharged by construction. -/
theorem original_finite_y1_projector_total :
  letI (c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin))) : (A.component (classGeometry (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c))).Normal := rational_component_normal A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c)
  let Ac := fun c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) => ((Centralizer (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c).val) ⧸ A.component (classGeometry (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c)))
  let Fc : ∀ c, Ac c →* Ac c := fun c => rationalComponentFrobenius A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) (by rw [regularFrobenius_spin, huSpin]) (OddDOriginalRepeatedFrobeniusR67.original_regular_component_frobenius_stable lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma (matrixFrobeniusSO J X sigma FC M.field_matrix) (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) (regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin) (original_multiplicity_frobenius lengths J X B reduce embed L sigma FC A U ambientGeometry radicalLaws M) (original_natural_frobenius_square lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj sigma FC U ambientGeometry M FS hFS huSpin hpi) (regularCentralizerFrobenius_projection alpha beta eAdj FS hFS FT hterminal uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj))) (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c)
  let c0 : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) := baseClass (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) (by rw [regularFrobenius_spin, huSpin])
  letI : Finite (ConjClasses (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal))) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  letI : Fintype (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) := Fintype.ofFinite (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin))
  ∀ (rho : Irr (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal))) (Drho : ℚ[X])
    (Gamma : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) → (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal)) → ℂ) (Y : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) → ℂ),
    ∀ (hTaylor : characterInnerProduct
      (fun g => ∑ c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)), (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
        star (Y c) * Gamma c g) rho =
          (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
      (hY : ∀ c, Y c=1),
    ∀ (Uc : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) → Subgroup (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal))) (theta : ∀ c, Irr (Uc c))
      (ell : ∀ c, Uc c →* ℂˣ),
      ∀ (hTheta : ∀ c u, theta c u = (ell c u : ℂ)),
      ∀ (opp : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) ≃ (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin))),
        ∀ (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (Uc c) (theta c)),
        ∀ (hs : 2 ≤ s) (hst : s < t)
          {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ},
          ∀ (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
            (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
            (hOG : OG=unitProduct g) (hOH : OH=unitProduct h) (hJordan : Drho*OH=OG*Dcusp*DA),
          ∑ c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)), Module.finrank ℂ
            (IsotypicStabilizerTraceR2.space rho.realization.representation (Uc c) (theta c)) = 2^(t-1) := by
  letI (c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin))) : (A.component (classGeometry (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c))).Normal := rational_component_normal A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c)
  let Ac := fun c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) => ((Centralizer (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c).val) ⧸ A.component (classGeometry (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c)))
  let Fc : ∀ c, Ac c →* Ac c := fun c => rationalComponentFrobenius A (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) regularCentralizerGeometry classGeometry imageLaw hConjugation (original_regular_component_normal lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T) (by rw [regularFrobenius_spin, huSpin]) (OddDOriginalRepeatedFrobeniusR67.original_regular_component_frobenius_stable lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma (matrixFrobeniusSO J X sigma FC M.field_matrix) (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) (regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin) (original_multiplicity_frobenius lengths J X B reduce embed L sigma FC A U ambientGeometry radicalLaws M) (original_natural_frobenius_square lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj sigma FC U ambientGeometry M FS hFS huSpin hpi) (regularCentralizerFrobenius_projection alpha beta eAdj FS hFS FT hterminal uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj))) (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c)
  let c0 : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) := baseClass (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) (by rw [regularFrobenius_spin, huSpin])
  letI : Finite (ConjClasses (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal))) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  letI : Fintype (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) := Fintype.ofFinite (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin))
  change ∀ (rho : Irr (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal))) (Drho : ℚ[X])
    (Gamma : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) → (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal)) → ℂ) (Y : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) → ℂ),
    ∀ (hTaylor : characterInnerProduct
      (fun g => ∑ c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)), (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
        star (Y c) * Gamma c g) rho =
          (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
      (hY : ∀ c, Y c=1),
    ∀ (Uc : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) → Subgroup (fixedGroup (regularFrobenius alpha beta FS hFS FT hterminal))) (theta : ∀ c, Irr (Uc c))
      (ell : ∀ c, Uc c →* ℂˣ),
      ∀ (hTheta : ∀ c u, theta c u = (ell c u : ℂ)),
      ∀ (opp : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) ≃ (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin))),
        ∀ (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (Uc c) (theta c)),
        ∀ (hs : 2 ≤ s) (hst : s < t)
          {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ},
          ∀ (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
            (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
            (hOG : OG=unitProduct g) (hOH : OH=unitProduct h) (hJordan : Drho*OH=OG*Dcusp*DA),
          ∑ c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)), Module.finrank ℂ
            (IsotypicStabilizerTraceR2.space rho.realization.representation (Uc c) (theta c)) = 2^(t-1)
  intro rho Drho Gamma Y hTaylor hY Uc theta ell hTheta opp hGGGR hs hst
    Dcusp DA OG OH Ocusp g h c num den a hCusp hHook hg hh hOG hOH hJordan
  let pc (c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin))) : Multiplicative (evenSigns s t) →* Ac c :=
    Classical.choose (original_all_rational_component_inputs lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta hfaith eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FC U radicalLaws M FS hFS huSpin hpi FT hterminal classGeometry hClassModel hConjugation (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c))
  have hc (c : (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin))) : OriginalComponentInput (pc c) (Fc c) :=
    Classical.choose_spec (original_all_rational_component_inputs lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin coverLaw S alpha beta hfaith eAdj hAdj R unitGeometry torusGeometry spinTorusGeometry regularAmbientGeometry regularCentralizerGeometry targetGeometry connectedLaws componentLaws C ambientGeometry factorGeometry productGeometry soGeometry G imageLaw T sigma FC U radicalLaws M FS hFS huSpin hpi FT hterminal classGeometry hClassModel hConjugation (finiteRepresentative (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin) r hr c))
  exact y1_global_projector_total rho (rationalClassFibre (regularFrobenius alpha beta FS hFS FT hterminal) (spin (terminalCentreMap alpha beta) uSpin)) r hr s t Ac pc Fc hc c0 Drho Gamma Y
    hTaylor hY Uc theta ell hTheta opp hGGGR hs hst hCusp hHook hg hh hOG hOH hJordan

end Original
end Feit.OddDOriginalRepeatedFiniteTaylorR67
