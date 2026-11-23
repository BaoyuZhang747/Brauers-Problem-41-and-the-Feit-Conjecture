import Feit.ExceptionalProperLeviOriginalProofR35

/-! E6 O4/O8: derive the actual skew scheme power from the same finite
semidirect lift. The scheme endomorphism F0 may have a graph factor in its
power. The element a^r in the kernel is retained; it is not replaced by 1.
The actual regular extension acts on the original derived group scheme
by its conjugation homomorphism. No homomorphic section from the regular
extension into the derived group is assumed. The scheme norm identity is
applied directly to this action; no scheme equality is inferred from points.
-/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6ProperLeviNonsplitPowerR43
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {N E : Type*} [Group N] [Group E]
  (rho : E →* MulAut N) (inner : N →* End G)
  (phi : E) (F0 F : End G)
  (hnatural : ∀ n : N, F0 * inner n = inner (rho phi n) * F0)

include hnatural

/-- A graph-twisted Frobenius root gives the exact power of the actual
inner-field lift, with the literal left coordinate of a^r. -/
theorem actual_semidirect_power (y : N) (r : ℕ) (gamma : End G)
    (hroot : F0 ^ r = gamma * F) :
    (inner y * F0) ^ r =
      (inner (((⟨y, phi⟩ : N ⋊[rho] E) ^ r).left) * gamma) * F ∧
      (((⟨y, phi⟩ : N ⋊[rho] E) ^ r).right) = phi ^ r := by
  constructor
  · rw [InnerCorrectionPowerR12.corrected_power (rho phi).toMonoidHom inner F0 hnatural]
    have hleft := LangNormCarrier.semidirect_power_left (rho phi).toMonoidHom
      rho (MonoidHom.id N) phi (fun _ => rfl) y r
    change (((⟨y, phi⟩ : N ⋊[rho] E) ^ r).left) =
      LangNormCarrier.twistedProduct (rho phi).toMonoidHom y r at hleft
    rw [← hleft]
    rw [hroot, mul_assoc]
  · exact map_pow (SemidirectProduct.rightHom : N ⋊[rho] E →* E) _ _

/-- The kernel's ORIGINAL algebraic action dictionary supplies exactly
the nonsplit hpower required by the skew scheme construction.
graphPart is used only on actual kernel elements and phi^r; it is not
an algebraic action of the positive Frobenius on the entire finite quotient. -/
theorem kernel_skew_power
    (H1 : Subgroup (N ⋊[rho] E)) (K : H1 →* Aut G)
    (graphPart : E → End G)
    (hK : ∀ b : H1, (K b).hom = inner b.val.left * graphPart b.val.right)
    (y : N) (r : ℕ) (hmem : (⟨y, phi⟩ : N ⋊[rho] E) ^ r ∈ H1)
    (hroot : F0 ^ r = graphPart (phi ^ r) * F) :
    (inner y * F0) ^ r =
      F ≫ (K ⟨(⟨y, phi⟩ : N ⋊[rho] E) ^ r, hmem⟩).hom := by
  obtain ⟨hpower, hright⟩ := actual_semidirect_power
    k G rho inner phi F0 F hnatural y r (graphPart (phi ^ r)) hroot
  rw [hK, hright]
  exact hpower

/-- Exact interface of ProperLeviRegularFiberActionR41.hpower: the
kernel element is powerElement of the original chosen quotient lift. -/
theorem cyclic_kernel_skew_power
    (H1 : Subgroup (N ⋊[rho] E)) [H1.Normal] (K : H1 →* Aut G)
    (graphPart : E → End G)
    (hK : ∀ b : H1, (K b).hom = inner b.val.left * graphPart b.val.right)
    (y : N) (r : ℕ)
    (horder : orderOf (QuotientGroup.mk' H1 (⟨y, phi⟩ : N ⋊[rho] E)) = r + 1)
    (hroot : F0 ^ (r + 1) = graphPart (phi ^ (r + 1)) * F) :
    (inner y * F0) ^ (r + 1) =
      F ≫ (K (CyclicQuotientActionExtension.powerElement H1
        (⟨y, phi⟩ : N ⋊[rho] E))).hom := by
  have hmem : (⟨y, phi⟩ : N ⋊[rho] E) ^ (r + 1) ∈ H1 := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H1 ((⟨y, phi⟩ : N ⋊[rho] E) ^ (r + 1)) = 1
    rw [map_pow, ← horder, pow_orderOf_eq_one]
  have hpow := kernel_skew_power k G rho inner phi F0 F hnatural
    H1 K graphPart hK y (r + 1) hmem hroot
  have he : (⟨(⟨y, phi⟩ : N ⋊[rho] E) ^ (r + 1), hmem⟩ : H1) =
      CyclicQuotientActionExtension.powerElement H1 (⟨y, phi⟩ : N ⋊[rho] E) := by
    apply Subtype.ext
    simp only [CyclicQuotientActionExtension.powerElement_coe, horder]
  rw [he] at hpow
  exact hpow

end Feit.E6ProperLeviNonsplitPowerR43
