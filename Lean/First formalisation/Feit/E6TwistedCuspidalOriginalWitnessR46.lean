import Feit.E6TwistedOriginalBranchInputsR46
import Feit.E6TwistedTwoOriginalWitnessR46

/-! Original twisted E6 cuspidal2 compatible witnesses from the actual
unique unipotent cuspidal Levi input. Native uniqueness gives lambda's
Galois/domain invariance, GM rank-one parameter gives distinct degrees,
and original U-restriction gives the lower irreducibility. The SAME upper,
lower, rational restriction, quotient return and full Aut(N) extension are
retained as witnesses, rather than hidden behind only a matched endpoint. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedCuspidalOriginalWitnessR46
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open E6TwistedTwoOriginalMatchedR45 E6TwistedOriginalBranchInputsR46
open CentralInflationGeometryR11 CentralInflationTransportR34

theorem original_cuspidal_compatible_witnesses {A : Type} [Group A] [Finite A]
    (D H S : Subgroup A) [D.Normal] [S.Normal] [IsCyclic (A ⧸ D)]
    (hSD : S ≤ D) (hcover : S ⊔ H = ⊤) (hproper : S ⊓ H < S)
    (chi psi : Irr D) (R : CuspidalInput D H S hSD chi psi)
    [IsMulCommutative (D ⧸ S.subgroupOf D)]
    {T : Type} [Group T] (s : T) (hs : orderOf s = 2)
    (series : T → Set (Irr D))
    (hpartition : ∀ t v, ¬ IsConj t v → Disjoint (series t) (series v))
    (z : (D ⧸ S.subgroupOf D →* ℂˣ) → T)
    (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
    (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center T)
    (htwist : ∀ ell, ell ≠ 1 → ∀ c ∈ series s,
      c.twist (ell.comp (QuotientGroup.mk' (S.subgroupOf D))) ∈ series (s * z ell))
    (hmember : ∀ b, branch chi psi b ∈ series s)
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : A →* MulAut S) (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ a x, (j a x : A) = a * (x : A) * a⁻¹)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (b : Bool) (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = branch chi psi b
      ⟨(pi n : A), hSD (pi n).property⟩)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hH : BrauerRealisationInput H) (hDH : BrauerRealisationInput (D.subgroupOf H))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ (X0 : OrdinaryIrreducibleCharacter A) (Y0 : OrdinaryIrreducibleCharacter H),
      (∀ m : D.subgroupOf H, Y0.character (m : H) = (E6TwistedCuspidalLambdaR46.lambda R.projection R.hprojection R.line R.tau) m) ∧
      (∀ d : D, X0.character (d : A) = branch chi psi b d) ∧
      ∃ hYirr : Representation.IsIrreducible
        ((Irr.ofOrdinary Y0).realization.representation.comp
          (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))),
      (originalLower S H (Irr.ofOrdinary Y0) hYirr).field = ⊥ ∧
      (∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        ∃ a : A ⧸ S →* ℂˣ,
          Irr.galoisConjugate hA sigma (Irr.ofOrdinary X0) =
            (Irr.ofOrdinary X0).twist (a.comp (QuotientGroup.mk' S)) ∧
          Irr.galoisConjugate hH sigma (Irr.ofOrdinary Y0) =
            (Irr.ofOrdinary Y0).twist
              (a.comp ((QuotientGroup.mk' S).comp H.subtype))) ∧
      ∃ e : A ≃* chiN.automorphismStabilizer,
        (∀ a, (e a : MulAut N) = lift a) ∧
        chiN.automorphismStabilizer = ⊤ ∧
        ∃ XFull : OrdinaryIrreducibleCharacter (MulAut N),
          (∀ a, XFull.character (lift a) = X0.character a) ∧
          ∀ n, XFull.character (MulAut.conj n) = chiN.character n := by
  exact E6TwistedTwoOriginalWitnessR46.original_two_compatible_witnesses
    D H S hSD hcover hproper
    (E6TwistedCuspidalLambdaR46.lambda R.projection R.hprojection R.line R.tau)
    (fun a m => E6TwistedCuspidalLambdaR46.domain_fixed R.projection R.hprojection R.line R.tau
      R.unipotentCuspidal R.htau R.hunique (conjugationAction (D.subgroupOf H) a)
      (R.leviAction a) (R.hsquare a) (R.hline a) (R.hdom a) m)
    (fun sigma m => E6TwistedCuspidalLambdaR46.coefficient_fixed R.projection R.hprojection
      R.line R.tau R.unipotentCuspidal R.htau R.hunique R.hL sigma (R.hcoeff sigma) m)
    chi psi (E6TwistedTwoHeckeDegreesR46.degree_ne chi psi R.q R.r R.hq R.hr R.hGM)
    R.hdecomp R.iU
    (E6TwistedCuspidalLowerRestrictionR46.original_lower_map_restriction D H S hSD
      R.projection R.hprojection R.line R.tau R.U R.iU R.hUprojection R.hUline R.hGMrestriction)
    s hs series hpartition z hz hcentral htwist hmember
    pi hpi hker j hj hjsurj hconj lift hlift b chiN hchiN hA hD hH hDH hCC hCSub

end Feit.E6TwistedCuspidalOriginalWitnessR46
