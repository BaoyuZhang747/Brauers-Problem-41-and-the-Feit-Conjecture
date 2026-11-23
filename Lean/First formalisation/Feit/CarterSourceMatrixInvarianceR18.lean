import Feit.CarterSourceExtremeTransportR17
import Feit.CarterGammaWeylCovarianceR17
import Feit.CarterGammaCoxeterPresentationR17

/-! The same positive-ray permutation supplied by the original source
extension preserves the actual product-order Coxeter matrix. No literal
pair stabilization of the field-twisted Weyl element is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSourceMatrixInvarianceR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterGammaSimpleReflectionPairsR17 CarterGammaCoxeterPresentationR17
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (tau : Equiv.Perm ↥T)
  (htau : ∀ i : T, ∃ c : ℚ, 0 < c ∧
    relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
      c • (tau i : X ⧸ C.rootSpan J))

include hJ F Xi hext htau in
theorem simple_conjugate (i : T) :
    simpleReflection C hBN hroot hgeo longest J rho T hT (tau i) =
      u * simpleReflection C hBN hroot hgeo longest J rho T hT i * u⁻¹ := by
  have htarget := CarterSourceExtremeTransportR17.relativeGamma_mapsTo
    C hBN hroot hgeo longest F J u hu rho Xi hext (hT i i.property)
  have hspan : Submodule.span ℚ {relativeEquiv C J u hu (i : X ⧸ C.rootSpan J)} =
      Submodule.span ℚ {(tau i : X ⧸ C.rootSpan J)} := by
    obtain ⟨c, hc, he⟩ := htau i
    rw [he]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc.ne') _
  have hw := CarterGammaWeylCovarianceR17.chosenWeyl_eq_of_span_eq
    C hBN hroot hgeo longest J hJ rho
    (relativeEquiv C J u hu (i : X ⧸ C.rootSpan J)) (tau i)
    htarget (hT (tau i) (tau i).property) hspan
  exact hw.symm.trans (CarterSourceExtremeTransportR17.chosenWeyl_conjugate
    C hBN hroot hgeo longest F J u hu rho Xi hext hJ i (hT i i.property))

include hJ F Xi hext htau in
theorem matrix_invariant
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
    (i j : T) :
    matrix C hBN hroot hgeo longest J rho T hT hlin (tau i) (tau j) =
      matrix C hBN hroot hgeo longest J rho T hT hlin i j := by
  rw [matrix_apply, matrix_apply,
    simple_conjugate C hBN hroot hgeo longest F J hJ u hu rho Xi hext T hT tau htau i,
    simple_conjugate C hBN hroot hgeo longest F J hJ u hu rho Xi hext T hT tau htau j]
  simpa only [map_mul, MulAut.conj_apply] using (MulAut.conj u).orderOf_eq
    (simpleReflection C hBN hroot hgeo longest J rho T hT i *
      simpleReflection C hBN hroot hgeo longest J rho T hT j)

end Feit.CarterSourceMatrixInvarianceR18
