import Feit.E6TwistedAntiTorusFieldR54
import Feit.E6OriginalCoverActorR38
import Feit.OddClassicalSpinMatchingR34

/-! The original ANTI13 join for the SAME constructed upper character and
the SAME corrected lower torus line. The lower line, its field, supplement,
properness and common return are derived here. The actual E6 geometry,
prescribed upper trace and full actor dictionary remain internal data;
none is turned into a published background conclusion. -/
noncomputable section
namespace Feit.E6TwistedAntiMatchedR54
open CyclicNormCarrier G2OriginalOddMatchedPairR28 CentralInflationTransportR34

universe u
variable {A N Q : Type u} [Group A] [Finite A]

theorem linear_field (H : Subgroup A) (Y : H →* ℂˣ) :
    (linearIrr Y).field = characterField (fun x => (Y x : ℂ)) := by
  change characterField (fun x => linearIrr Y x) = _
  congr 1
  funext x
  exact linearIrr_value Y x

theorem linear_normal_field (S H : Subgroup A) (Y : H →* ℂˣ) :
    (originalLower S H (linearIrr Y)
      (OddClassicalSpinMatchingR34.linear_restriction_irreducible S H Y)).field =
    characterField (fun x : (S ⊓ H : Subgroup A) =>
      (Y (Subgroup.inclusion inf_le_right x) : ℂ)) := by
  change characterField _ = _
  congr 1
  funext x
  change (linearIrr Y).realization.character ⟨x, x.property.2⟩ = _
  rw [Irr.realization_character, linearIrr_value]
  rfl

theorem common_return_one (S H : Subgroup A) [S.Normal]
    (X : Irr A) (Y : H →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hXfield : X.field ≤ K) (hYfield : characterField (fun x => (Y x : ℂ)) ≤ K)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : FixesFieldInCyclotomicClosure K sigma) :
    Irr.galoisConjugate hA sigma X =
        X.twist ((1 : A ⧸ S →* ℂˣ).comp (QuotientGroup.mk' S)) ∧
    Irr.galoisConjugate hH sigma (linearIrr Y) =
        (linearIrr Y).twist ((1 : A ⧸ S →* ℂˣ).comp
          ((QuotientGroup.mk' S).comp H.subtype)) := by
  have hx : Irr.galoisConjugate hA sigma X = X :=
    (Irr.galoisConjugate_eq_self_iff hA sigma X).mpr
      (fun z hz => hfix z (hXfield hz))
  have hyfield : (linearIrr Y).field ≤ K := by
    rw [linear_field]
    exact hYfield
  have hy : Irr.galoisConjugate hH sigma (linearIrr Y) = linearIrr Y :=
    (Irr.galoisConjugate_eq_self_iff hH sigma (linearIrr Y)).mpr
      (fun z hz => hfix z (hyfield hz))
  simpa only [MonoidHom.one_comp, Irr.twist_one] using And.intro hx hy

theorem carrier_proper (D S T : Subgroup A) [IsMulCommutative T]
    (g : A) (hSD : S ≤ D) (hinter : carrier T g ⊓ D = T)
    (hnoncomm : ¬ IsMulCommutative S) : S ⊓ carrier T g < S := by
  refine lt_iff_le_not_ge.mpr ⟨inf_le_left, ?_⟩
  intro hS
  have hST : S ≤ T := by
    intro x hx
    exact hinter.le ⟨(hS hx).2, hSD hx⟩
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  apply Subtype.ext
  exact congrArg (fun z : T => (z : A))
    (mul_comm' (⟨x, hST x.property⟩ : T) (⟨y, hST y.property⟩ : T))

variable [Group N] [Finite N] [Group.IsPerfect N] [Group Q]

/-- Attachment preserves the supplied X and literal line Y. Desired common
return is not a premise: it is the trivial line derived from the two bounds. -/
theorem from_same_upper_and_line
    (S H : Subgroup A) [S.Normal]
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N) (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q) (hSi : i.range = S)
    (X : Irr A) (hX : Representation.IsIrreducible
      (X.realization.representation.comp S.subtype))
    (hXQ : ∀ q, X (i q) = chiQ.character q)
    (Y : H →* ℂˣ) (hSup : S ⊔ H = ⊤) (hProper : S ⊓ H < S)
    (K : IntermediateField ℚ ℂ) (hXfield : X.field ≤ K)
    (hYfield : characterField (fun x => (Y x : ℂ)) ≤ K)
    (hField : characterField (fun x : (S ⊓ H : Subgroup A) =>
      (Y (Subgroup.inclusion inf_le_right x) : ℂ)) = K)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  have hY := OddClassicalSpinMatchingR34.linear_restriction_irreducible S H Y
  have hf : (originalLower S H (linearIrr Y) hY).field = K :=
    (linear_normal_field S H Y).trans hField
  obtain ⟨P, hPf, hPd⟩ := E6OriginalCoverActorR38.exists_original_realization
    pi hpi hker chiN chiQ hinflate j hj hrange lift hlift i hi S H hSi
    X (linearIrr Y) hX hY hXQ hSup hProper K hf hA hH hBB hBU
    (fun sigma hfix => ⟨1, common_return_one S H X Y K hXfield hYfield hA hH sigma hfix⟩)
  exact ⟨P, hPf, hPd.trans (Irr.degree_ofOrdinary
    (OrdinaryIrreducibleCharacter.ofLinearCharacter Y))⟩

/-- Original corrected-carrier composition. The lower line and both its fields
are outputs. The same prescribed upper trace and actual full actor still have
to be supplied by the original E6 construction, not by a source conclusion. -/
theorem from_corrected_upper
    (D S T : Subgroup A) [D.Normal] [S.Normal] [IsMulCommutative T]
    (hD : D = S ⊔ T) (hnoncomm : ¬ IsMulCommutative S)
    (n phi : A) (f : ℕ) (hnD : n ∈ D)
    (hn : n ∈ Subgroup.normalizer (T : Set A))
    (hphi : phi ∈ Subgroup.normalizer (T : Set A))
    (hperiod : period D phi = 2 * f) (hphiorder : phi ^ (2 * f) = 1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D phi) = ⊤)
    (hc : Commute n phi) (hn2 : n ^ 2 ∈ T) (beta : T →* ℂˣ)
    (hbeta : beta ⟨n ^ 2, hn2⟩ = 1)
    (hninv : ∀ t : T, ∀ ht : n * (t : A) * n⁻¹ ∈ T,
      beta ⟨n * (t : A) * n⁻¹, ht⟩ = (beta t)⁻¹)
    (hphiinv : ∀ t : T, ∀ ht : phi * (t : A) * phi⁻¹ ∈ T,
      beta ⟨phi * (t : A) * phi⁻¹, ht⟩ = (beta t)⁻¹)
    (hodd : Odd (S.comap T.subtype).index)
    (horder : orderOf beta = 2 ∨ orderOf beta = 4)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ x, chiN.character x = chiQ.character (pi x))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N) (hlift : ∀ g x, pi (lift g x) = j g (pi x))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q) (hSi : i.range = S)
    (X : Irr A) (hX : Representation.IsIrreducible
      (X.realization.representation.comp S.subtype))
    (hXQ : ∀ q, X (i q) = chiQ.character q)
    (hXfield : X.field ≤ cyclotomicField (orderOf beta))
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput (carrier T (n * phi)))
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ Y : carrier T (n * phi) →* ℂˣ,
      (∀ t : T, Y (Subgroup.inclusion (le_carrier T (n * phi)) t) = beta t) ∧
      Y (generator T (n * phi)) = 1 ∧
      ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
        P.pair.alpha.field = cyclotomicField (orderOf beta) ∧ P.pair.alpha.degree = 1 := by
  have hSD : S ≤ D := by rw [hD]; exact le_sup_left
  have hTD : T ≤ D := by rw [hD]; exact le_sup_right
  obtain ⟨hinter, Y, hT, hg⟩ := E6TwistedAntiCorrectedLineR54.exists_corrected_line
    D T n phi f hTD hnD hn hphi hperiod hphiorder hc hn2 beta hbeta hninv hphiinv
  have hfields := E6TwistedAntiTorusFieldR54.same_lower_fields D S T (n * phi) hSD
    ((Subgroup.normalizer (T : Set A)).mul_mem hn hphi) hinter beta hodd horder Y hT hg
  have hSup := E6TwistedAntiCorrectedLineR54.corrected_supplement S D T n phi hnD hD hgen
  have hProper := carrier_proper D S T (n * phi) hSD hinter hnoncomm
  obtain ⟨P, hPf, hPd⟩ := from_same_upper_and_line S (carrier T (n * phi))
    pi hpi hker chiN chiQ hinflate j hj hrange lift hlift i hi hSi X hX hXQ
    Y hSup hProper (cyclotomicField (orderOf beta)) hXfield hfields.1.le hfields.2
    hA hH hBB hBU
  exact ⟨Y, hT, hg, P, hPf, hPd⟩

end Feit.E6TwistedAntiMatchedR54
