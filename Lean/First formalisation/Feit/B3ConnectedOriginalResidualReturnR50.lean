import Feit.B3ConnectedOriginalLeviReturnR50
import Feit.B3ConnectedOriginalResidualUpperR50
import Feit.CyclotomicComplexCharacterCompatibilityR25
import Feit.CoefficientSemilinearReturn
import Feit.CyclotomicKummerCocycle
import Mathlib.Algebra.Algebra.Hom.Rat

/-! The actual SO5 upper is chosen before the coefficient automorphism.
Its same quotient return is transferred through the literal rational Levi
twist and cyclic coinduction, then the retained multiplicity-one selection.
The final original SO7 upper retains the SAME signed root alpha. Original
residual occurrence/multiplicity, rationality, and field fixation remain
separate precise source applications; no twisted Frobenius theorem is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalResidualReturnR50
open Representation CyclicAutomorphismAmbient
open B3ConnectedOriginalLeviUpperR50 B3ConnectedOriginalLeviReturnR50
open B3ConnectedOriginalResidualUpperR50
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private theorem ordinary_semilinear {H : Type*} [Group H] [Finite H]
    (hH : BrauerRealisationInput H) (Z : Irr H)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (gamma : ℂ ≃+* ℂ)
    (hgamma : ∀ z : cyclotomicClosure, gamma (z : ℂ)=(sigma z : ℂ))
    (ell : H →* ℂˣ) (hreturn : Irr.galoisConjugate hH sigma Z=Z.twist ell) :
    ∃ A : (Fin Z.realization.dimension → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma]
        (Fin Z.realization.dimension → ℂ),
      ∀ h v, A (Z.realization.representation h v)=
        (ell h : ℂ) • Z.realization.representation h (A v) := by
  have hid : coordinateScalarExtension (RingHom.id ℂ) Z.realization.representation =
      Z.realization.representation := by
    apply MonoidHom.ext
    intro h
    change Matrix.toLin' (LinearMap.toMatrix' (Z.realization.representation h)) = _
    exact Matrix.toLin'_toMatrix' _
  letI : IsIrreducible (coordinateScalarExtension (RingHom.id ℂ)
      Z.realization.representation) := by
    rw [hid]
    exact Z.realization.irreducible
  apply exists_semilinear_return_of_trace (RingHom.id ℂ)
    Z.realization.representation gamma ell
  intro h
  change gamma (Z.realization.character h)=(ell h:ℂ)*Z.realization.character h
  rw [Irr.realization_character]
  exact (CyclotomicComplexCharacterCompatibilityR25.galois_twist_iff
      sigma gamma hgamma hH Z ell).mp hreturn h

variable {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
  (phi : MulAut G) (P L U : Subgroup G) (hLP : L≤P) (hUP : U≤P)
  (hdis : L⊓U=⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G)=l*u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom=P) (hL : L.map phi.toMonoidHom=L)
  (hU : U.map phi.toMonoidHom=U)
  (pi : L →* H) (psi : MulAut H)
  (hpi : ∀ l, pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l)=psi (pi l))
  (horder : orderOf psi=orderOf phi)
  (Z : Irr (Ambient psi)) (epsilon : L →* ℂˣ)
  (hepsilon : ∀ l, epsilon (lowerAction phi L 1 hL (Subgroup.one_mem _) l)=epsilon l)
  (hrat : ∀ l, ∃ c : ℚ, (epsilon l : ℂ)=(c : ℂ))

def originalLambda : Representation ℂ L (Fin Z.realization.dimension → ℂ) :=
  B3ConnectedOriginalLeviUpperR50.originalLambda L pi
    (Z.realization.representation.comp SemidirectProduct.inl) epsilon

def originalXi : Representation ℂ (carrier phi L 1) (Fin Z.realization.dimension → ℂ) :=
  originalLeviUpper phi L hL pi psi hpi horder
    (Z.realization.representation.comp SemidirectProduct.inl)
    Z.realization.representation (fun _ => rfl) epsilon hepsilon

theorem originalXi_normal (l : L) :
    originalXi phi L hL pi psi hpi horder Z epsilon hepsilon (lowerHom phi L 1 l)=
      originalLambda L pi psi Z epsilon l :=
  originalLeviUpper_normal phi L hL pi psi hpi horder
    (Z.realization.representation.comp SemidirectProduct.inl)
    Z.realization.representation (fun _ => rfl) epsilon hepsilon l

variable (chi : Irr G) (hinv : ∀ g, chi (phi g)=chi g)
  (hmult : characterInnerProduct (normalCharacter phi chi : normal phi → ℂ)
    ((CyclicLeviFieldInductionR28.extension phi P L U hLP hUP hdis hfactor
      hP hL hU (originalLambda L pi psi Z epsilon)
      (originalXi phi L hL pi psi hpi horder Z epsilon hepsilon)
      (originalXi_normal phi L hL pi psi hpi horder Z epsilon hepsilon)).character ∘
        (normal phi).subtype)=1)

include hrat hinv hmult in
theorem original_residual_upper_same_root
    (hA : BrauerRealisationInput (Ambient phi))
    (hH : BrauerRealisationInput (Ambient psi))
    (hchi : chi.field=⊥) (alpha : cyclotomicClosureˣ)
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 4) sigma →
      ∃ nu : Ambient psi ⧸ normal psi →* ℂˣ,
        Irr.galoisConjugate hH sigma Z=Z.twist (nu.comp (QuotientGroup.mk' (normal psi))) ∧
        nu (generator psi)=CyclotomicKummerCocycle.complexRatio alpha sigma) :
    ∃ X : Irr (Ambient phi),
      (∀ g, X (SemidirectProduct.inl g)=chi g) ∧
      ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure (cyclotomicField 4) sigma →
        ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
          Irr.galoisConjugate hA sigma X=X.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
          ell (generator phi)=CyclotomicKummerCocycle.complexRatio alpha sigma := by
  let rho := originalLambda L pi psi Z epsilon
  let Xi := originalXi phi L hL pi psi hpi horder Z epsilon hepsilon
  have hext : ∀ l : L, Xi (lowerHom phi L 1 l)=rho l :=
    originalXi_normal phi L hL pi psi hpi horder Z epsilon hepsilon
  let X := originalSelected phi P L U hLP hUP hdis hfactor hP hL hU
    rho Xi hext chi hinv hmult
  refine ⟨Irr.ofOrdinary X, ?_, ?_⟩
  · intro g
    exact originalSelected_normal phi P L U hLP hUP hdis hfactor hP hL hU
      rho Xi hext chi hinv hmult g
  · intro sigma hfix
    obtain ⟨gamma,hgamma⟩ := CyclotomicComplexAutomorphismR25.exists_extension sigma
    obtain ⟨nu,hZ,hnu⟩ := hreturns sigma hfix
    obtain ⟨A,hAZ⟩ := ordinary_semilinear hH Z sigma gamma hgamma
      (nu.comp (QuotientGroup.mk' (normal psi))) hZ
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    let nuL := leviLine phi L hL psi horder nu
    let ell := transportedLine phi L 1 hL (Subgroup.one_mem _)
      (orderOf phi) rfl (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi)) nuL
    have hXi : ∀ a v, A (Xi a v)=(nuL (QuotientGroup.mk'
        ((lower phi L).subgroupOf (carrier phi L 1)) a) : ℂ) • Xi a (A v) :=
      original_levis_same_return phi L hL psi horder pi hpi
        (Z.realization.representation.comp SemidirectProduct.inl)
        Z.realization.representation (fun _ => rfl) epsilon hepsilon hrat
        gamma.toRatAlgEquiv A nu hAZ
    have hchiK : chi.field ≤ cyclotomicField 4 := by rw [hchi]; exact bot_le
    have hcg : ∀ g, gamma (chi g)=chi g :=
      CyclotomicComplexCharacterCompatibilityR25.fixes_character sigma gamma hgamma chi
        (fun z hz => hfix z (hchiK hz))
    refine ⟨ell, ?_, ?_⟩
    · apply (CyclotomicComplexCharacterCompatibilityR25.galois_twist_iff
        sigma gamma hgamma hA (Irr.ofOrdinary X)
        (ell.comp (QuotientGroup.mk' (normal phi)))).mpr
      intro a
      exact originalSelected_same_return phi P L U hLP hUP hdis hfactor hP hL hU
        rho Xi hext chi hinv hmult gamma nuL A hXi hcg a
    · change transportedLine phi L 1 hL (Subgroup.one_mem _)
        (orderOf phi) rfl (map_one phi) _ nuL (generator phi)=_
      rw [CyclicLiftQuotientR14.transportedLine_generator,leviLine_generator,hnu]

set_option pp.maxSteps 20000 in
#check originalLambda
set_option pp.maxSteps 20000 in
#check originalXi
set_option pp.maxSteps 20000 in
#check originalXi_normal
set_option pp.maxSteps 20000 in
#check original_residual_upper_same_root
end Feit.B3ConnectedOriginalResidualReturnR50
