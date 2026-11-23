import Feit.CarterGammaHeckeAlgebraicClosureSplitR27
import Feit.CarterGammaLongestHeckeCentralR26
import Feit.MatrixProductSimpleActionR27

/-! The actual constructed splitting over the algebraic closure supplies scalar
action of the longest square on every SAME nonzero simple action. No split map,
finite-dimensionality or scalarity is supplied at the original endpoint.
Descent of the field, integral specialization and SAME-v remain separate. -/
noncomputable section
open scoped Matrix
namespace Feit.CarterGammaLongestClosureScalarR27
open StandardMatrixProductCornerR2 MatrixProductSimpleActionR27

section Product
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]

theorem scalar_of_central_product_action
    (ρ : MatrixProduct (K := K) n →ₐ[K] Module.End K V) (hρ : IsSimpleAction ρ)
    (x : MatrixProduct (K := K) n) (hx : ∀ y, x * y = y * x) :
    ∃! z : K, ρ x = z • 1 := by
  classical
  obtain ⟨i, e, he⟩ := exists_column_equivalence n ρ hρ
  have hc : x i ∈ Set.center (Matrix (n i) (n i) K) := by
    apply Semigroup.mem_center_iff.mpr
    intro B
    have h := congrArg (fun y : MatrixProduct (K := K) n => y i)
      (hx (Pi.single i B))
    simpa only [Pi.mul_apply, Pi.single_eq_same] using h.symm
  rw [Matrix.center_eq_range] at hc
  obtain ⟨z, hz⟩ := hc
  have hblock : x i = z • 1 := by
    simpa only [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal] using hz.symm
  have hs : ρ x = z • 1 := by
    ext v
    obtain ⟨u, rfl⟩ := e.surjective v
    have h := he x u
    rw [hblock, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul] at h
    simpa only [LinearMap.smul_apply, Module.End.one_apply] using h.symm
  refine ⟨z, hs, ?_⟩
  intro z' hz'
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply smul_left_injective K hv
  simpa only [LinearMap.smul_apply, Module.End.one_apply] using
    congrArg (fun f : Module.End K V => f v) (hz'.symm.trans hs)
end Product

open CoxeterHeckePresentationR2 CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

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
local notation "L" => AlgebraicClosure (RatFunc ℂ)

theorem maximal_word_square_scalar (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j)
    {V : Type*} [AddCommGroup V] [Module L V] [Nontrivial V]
    (alpha : CoxeterHeckePresentationR2.Algebra L M
      (fun i => algebraMap (RatFunc ℂ) L
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) ((Polynomial.X : Polynomial ℂ) ^ a i)))
          →ₐ[L] Module.End L V)
    (halpha : IsSimpleAction alpha) (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l)) :
    ∃! z : L, alpha (word (generator L M
      (fun i => algebraMap (RatFunc ℂ) L
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) ((Polynomial.X : Polynomial ℂ) ^ a i)))) l ^ 2) =
          z • 1 := by
  classical
  let q : T → L := fun i => algebraMap (RatFunc ℂ) L
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) ((Polynomial.X : Polynomial ℂ) ^ a i))
  let H := CoxeterHeckePresentationR2.Algebra L M q
  have hodd : ∀ i j, ¬Even (M i j) → q i = q j := by
    intro i j hij
    simp only [q, ha i j hij]
  obtain ⟨r, dim, _hd, ⟨Phi⟩⟩ :=
    CarterGammaHeckeAlgebraicClosureSplitR27.exists_matrix_product
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen a ha
  let beta : MatrixProduct (K := L) (fun i : Fin r => Fin (dim i)) →ₐ[L]
      Module.End L V := alpha.comp Phi.symm.toAlgHom
  have hbeta : IsSimpleAction beta := by
    intro Q hQ
    apply halpha Q
    intro y v hv
    simpa only [beta, AlgHom.comp_apply, AlgEquiv.coe_algHom, Phi.symm_apply_apply] using
      hQ (Phi y) v hv
  let delta : H := word (generator L M q) l ^ 2
  have hc : ∀ y : H, delta * y = y * delta :=
    CarterGammaLongestHeckeCentralR26.maximal_word_square_central
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen L q hodd l hl hmax
  have hc' : ∀ y, Phi delta * y = y * Phi delta := by
    intro y
    have h := congrArg Phi (hc (Phi.symm y))
    simpa only [map_mul, Phi.apply_symm_apply] using h
  have h := scalar_of_central_product_action (fun i : Fin r => Fin (dim i)) beta hbeta
    (Phi delta) hc'
  simpa only [beta, AlgHom.comp_apply, AlgEquiv.coe_algHom, Phi.symm_apply_apply] using h

end Feit.CarterGammaLongestClosureScalarR27
