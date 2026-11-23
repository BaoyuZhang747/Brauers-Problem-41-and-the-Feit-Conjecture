import Feit.CarterGammaHeckeFiniteSplitR27
import Feit.FiniteExtensionPlaceAtOneR27
import Feit.CarterGammaHeckeIntegralMatricesR25
import Feit.MatrixProductSimpleActionR27
import Feit.HeckeResidueRepresentationR27
import Mathlib.LinearAlgebra.Dimension.Finite

/-! One finite splitting field and one place are chosen before every simple
action. A fixed-field inspectable property holds the exact model outputs.
The SAME action then has derived integral matrices and an actual
parameter-one residue representation. No lattice, finite dimension, residue
irreducibility or character label is supplied. -/
noncomputable section
open scoped TensorProduct Polynomial Matrix
universe u
namespace Feit.CarterGammaHeckeFiniteResidueR27
open CoxeterHeckePresentationR2 CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open FiniteExtensionPlaceAtOneR27

attribute [local instance 100] coefficientAlgebra

private theorem transport_generator {B F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (M : CoxeterMatrix B)
    {q0 q1 : B → F} (h : q0 = q1)
    (alpha : CoxeterHeckePresentationR2.Algebra F M q1 →ₐ[F] Module.End F V) (i : B) :
    (h.symm ▸ alpha : CoxeterHeckePresentationR2.Algebra F M q0 →ₐ[F] Module.End F V)
      (generator F M q0 i) = alpha (generator F M q1 i) := by
  cases h
  rfl

/-- Exact shared-place and all-action model output, with F fixed before
the canonical local scalar structures are elaborated. -/
def IntegralResidueProperty {B W : Type*} [Group W]
    (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (F : Type*) [Field F] [_root_.Algebra (RatFunc ℂ) F]
    [FiniteDimensional (RatFunc ℂ) F] (a : B → ℕ) : Prop :=
  let q : B → RatFunc ℂ := fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
    ((Polynomial.X : Polynomial ℂ) ^ a i)
  (letI := coefficientAlgebra F
         ∃ (Q : Ideal (integralClosure ℂ[X] F)) (hQ : Q.IsMaximal),
           Q ≠ ⊥ ∧ Q.comap (algebraMap ℂ[X] (integralClosure ℂ[X] F)) =
             RingHom.ker (Polynomial.evalRingHom (1 : ℂ)) ∧
           (letI : Q.IsMaximal := hQ
            let O := Localization.AtPrime Q
            letI := localFieldAlgebra F Q
            letI := localPolynomialAlgebra F Q
            IsDiscreteValuationRing O ∧
            IsScalarTower (integralClosure ℂ[X] F) (Localization.AtPrime Q) F ∧
            IsScalarTower ℂ[X] (Localization.AtPrime Q) F ∧ IsFractionRing (Localization.AtPrime Q) F ∧
            ∃ ε : O →+* ℂ, (∀ p : ℂ[X], ε (algebraMap ℂ[X] O p) = p.eval 1) ∧
            let qO : B → O := fun i => algebraMap ℂ[X] O ((Polynomial.X : ℂ[X]) ^ a i)
            ∃ hparam : (fun i => algebraMap O F (qO i)) = (fun i => algebraMap (RatFunc ℂ) F (q i)),
              ∀ (V : Type u) [AddCommGroup V] [Module F V] [Nontrivial V]
                (alpha : CoxeterHeckePresentationR2.Algebra F M (fun i => algebraMap (RatFunc ℂ) F (q i))
                  →ₐ[F] Module.End F V) (halpha : MatrixProductSimpleActionR27.IsSimpleAction alpha),
                let alphaLocal : CoxeterHeckePresentationR2.Algebra F M
                    (fun i => algebraMap O F (qO i)) →ₐ[F] Module.End F V := hparam.symm ▸ alpha
                letI := Module.restrictScalars O F V
                ∃ (L : Submodule O V) (n : ℕ) (bO : Module.Basis (Fin n) O L)
                  (bF : Module.Basis (Fin n) F V)
                  (A : CoxeterHeckePresentationR2.Algebra O M qO →ₐ[O] Matrix (Fin n) (Fin n) O)
                  (Rbar : Representation ℂ W (Fin n → ℂ)),
                  L.FG ∧ Submodule.span F (L : Set V) = ⊤ ∧
                  (∀ i, bF i = (bO i : V)) ∧ n = Module.finrank F V ∧ 0 < n ∧
                  (∀ x, (A x).map (algebraMap O F) = LinearMap.toMatrix bF bF
                    (alphaLocal (HeckeScalarExtensionR18.coefficientMap O F M qO x))) ∧
                  (∀ i, (A (generator O M qO i)).map (algebraMap O F) =
                    LinearMap.toMatrix bF bF (alpha (generator F M
                      (fun j => algebraMap (RatFunc ℂ) F (q j)) i))) ∧
                  (∀ i, Rbar ((cs).simple i) = Matrix.toLinAlgEquiv'
                    ((A (generator O M qO i)).map ε)) ∧
                  ∀ i, ∃ c ≤ n,
                    (A (generator O M qO i)).det = (-1 : O) ^ (n - c) * (qO i) ^ c ∧
                    (LinearMap.toMatrix bF bF (alpha (generator F M
                      (fun j => algebraMap (RatFunc ℂ) F (q j)) i))).det =
                        (-1 : F) ^ (n - c) * (algebraMap (RatFunc ℂ) F (q i)) ^ c ∧
                    (2 : ℂ) * (c : ℂ) = (n : ℂ) + Rbar.character ((cs).simple i)))

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "M" => CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin
local notation "W" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
local notation "K" => RatFunc ℂ
local notation "Ω" => AlgebraicClosure (RatFunc ℂ)

include hJ hext hgen in
theorem integral_residue_property (F : Type*) [Field F] [_root_.Algebra K F]
    [FiniteDimensional K F] (r : ℕ) (dim : Fin r → ℕ)
    (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
    (PhiF : CoxeterHeckePresentationR2.Algebra F M
      (fun i => algebraMap K F (algebraMap (Polynomial ℂ) K
        ((Polynomial.X : Polynomial ℂ) ^ a i)))
      ≃ₐ[F] Π i, Matrix (Fin (dim i)) (Fin (dim i)) F) :
    IntegralResidueProperty M (cs) F a := by
  classical
  let q : T → K := fun i => algebraMap (Polynomial ℂ) K ((Polynomial.X : Polynomial ℂ) ^ a i)
  letI := coefficientAlgebra F
  obtain ⟨Q, hQ, hne, hcomap, hplace⟩ := exists_place F
  letI : Q.IsMaximal := hQ
  let O := Localization.AtPrime Q
  letI := localFieldAlgebra F Q
  letI := localPolynomialAlgebra F Q
  obtain ⟨hDVR, hBT, hPT, hFrac, ε, hε⟩ := hplace
  letI : IsDiscreteValuationRing O := hDVR
  letI : IsScalarTower (integralClosure ℂ[X] F) O F := hBT
  letI : IsScalarTower ℂ[X] O F := hPT
  letI : IsFractionRing O F := hFrac
  refine ⟨Q, hQ, hne, hcomap, hDVR, hBT, hPT, hFrac, ε, hε, ?_⟩
  let qO : T → O := fun i => algebraMap ℂ[X] O ((Polynomial.X : ℂ[X]) ^ a i)
  let qF : T → F := fun i => algebraMap K F (q i)
  have hparam : (fun i => algebraMap O F (qO i)) = qF := by
    funext i
    calc
      algebraMap O F (qO i) = algebraMap ℂ[X] F ((Polynomial.X : ℂ[X]) ^ a i) :=
        (IsScalarTower.algebraMap_apply ℂ[X] O F _).symm
      _ = qF i := rfl
  refine ⟨hparam, ?_⟩
  intro V instAdd instModule instNontrivial alpha halpha
  let beta := alpha.comp PhiF.symm.toAlgHom
  have hbeta : MatrixProductSimpleActionR27.IsSimpleAction beta := by
    intro Q hQ
    apply halpha Q
    intro y v hv
    simpa only [beta, AlgHom.comp_apply, AlgEquiv.coe_algHom, PhiF.symm_apply_apply] using
      hQ (PhiF y) v hv
  obtain ⟨i, e, _he⟩ := MatrixProductSimpleActionR27.exists_column_equivalence
    (fun i : Fin r => Fin (dim i)) beta hbeta
  let b := (Pi.basisFun F (Fin (dim i))).map e
  letI : FiniteDimensional F V := Module.Finite.of_basis b
  let alphaLocal : CoxeterHeckePresentationR2.Algebra F M
      (fun i => algebraMap O F (qO i)) →ₐ[F] Module.End F V := hparam.symm ▸ alpha
  letI := Module.restrictScalars O F V
  have hodd : ∀ i j, ¬Even (M i j) → qO i = qO j := by
    intro i j hij
    exact congrArg (fun k : ℕ => algebraMap ℂ[X] O ((Polynomial.X : ℂ[X]) ^ k)) (ha i j hij)
  have hεq (i : T) : ε (qO i) = 1 := by
    simpa only [qO, Polynomial.eval_X_pow, one_pow] using hε ((Polynomial.X : ℂ[X]) ^ a i)
  obtain ⟨L, n, bO, bF, A, hFG, hspan, hb, hn, hA, _hq⟩ :=
    CarterGammaHeckeIntegralMatricesR25.exists_integral_matrices
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen O F qO hodd alphaLocal
  obtain ⟨Rbar, hR, hcount⟩ :=
    HeckeResidueRepresentationR27.exists_residue_representation (cs) O qO ε hεq n A
  have hAG (j : T) : (A (generator O M qO j)).map (algebraMap O F) =
      LinearMap.toMatrix bF bF (alpha (generator F M qF j)) := by
    have hm := hA (generator O M qO j)
    rw [HeckeScalarExtensionR18.coefficientMap_generator] at hm
    exact hm.trans (congrArg (LinearMap.toMatrix bF bF) (transport_generator M hparam alpha j))
  refine ⟨L, n, bO, bF, A, Rbar, hFG, hspan, hb, hn, ?_, hA, hAG, hR, ?_⟩
  · rw [hn]
    exact (Module.finrank_pos : 0 < Module.finrank F V)
  · intro j
    obtain ⟨c, hc, hd, ht⟩ := hcount j
    refine ⟨c, hc, hd, ?_, ht⟩
    calc
      _ = ((A (generator O M qO j)).map (algebraMap O F)).det :=
        congrArg Matrix.det (hAG j).symm
      _ = algebraMap O F (A (generator O M qO j)).det :=
        ((algebraMap O F).map_det _).symm
      _ = _ := by
        rw [hd, map_mul, map_pow, map_neg, map_one, map_pow]
        rw [congrFun hparam j]

include hJ hext hgen in
theorem exists_finite_place_specialization (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) :
    let q : T → K := fun i => algebraMap (Polynomial ℂ) K
      ((Polynomial.X : Polynomial ℂ) ^ a i)
    ∃ (r : ℕ) (dim : Fin r → ℕ), (∀ i, NeZero (dim i)) ∧
      ∃ PhiOmega : CoxeterHeckePresentationR2.Algebra Ω M (fun i => algebraMap K Ω (q i))
        ≃ₐ[Ω] Π i, Matrix (Fin (dim i)) (Fin (dim i)) Ω,
      ∃ F : IntermediateField K Ω, ∃ hfinite : Module.Finite K F,
      letI : FiniteDimensional K F := hfinite
      ∃ PhiF : CoxeterHeckePresentationR2.Algebra F M (fun i => algebraMap K F (q i))
        ≃ₐ[F] Π i, Matrix (Fin (dim i)) (Fin (dim i)) F,
        (∀ x, FiniteMatrixProductDescentR27.blockInclusion K Ω dim F (PhiF x) =
          PhiOmega (HeckeScalarExtensionR18.scalarExtension K Ω M q
            (FiniteMatrixProductDescentR27.tensorInclusion K Ω F
              (CoxeterHeckePresentationR2.Algebra K M q)
                ((HeckeScalarExtensionR18.scalarExtension K F M q).symm x)))) ∧
        (∀ i, FiniteMatrixProductDescentR27.blockInclusion K Ω dim F
            (PhiF (generator F M (fun j => algebraMap K F (q j)) i)) =
          PhiOmega (generator Ω M (fun j => algebraMap K Ω (q j)) i)) ∧
        IntegralResidueProperty M (cs) F a := by
  classical
  let q : T → K := fun i => algebraMap (Polynomial ℂ) K ((Polynomial.X : Polynomial ℂ) ^ a i)
  obtain ⟨r, dim, hdim, PhiOmega, F, hfinite, PhiF, hcompatible, hgenerators⟩ :=
    CarterGammaHeckeFiniteSplitR27.exists_finite_matrix_product
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen a ha
  letI : FiniteDimensional K F := hfinite
  refine ⟨r, dim, hdim, PhiOmega, F, hfinite, PhiF, hcompatible, hgenerators, ?_⟩
  exact integral_residue_property C hBN hroot hgeo longest J hJ
    rho T hT hlin hext hgen F r dim a ha PhiF

end Feit.CarterGammaHeckeFiniteResidueR27
