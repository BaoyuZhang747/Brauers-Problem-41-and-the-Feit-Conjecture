import Feit.OddOrthogonalOriginalLowerR34
import Feit.OddClassicalSpinMatchingR34

/-! Original odd-B matching from the already constructed original HC upper.
The native lower uses its same alpha; the canonical Spin action and the
original unipotent restriction/inflation dictionary identify the final chi. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddOrthogonalFromUpperR34
open Matrix CyclicAutomorphismAmbient OddOrthogonalSpinorTorusR34
open FiniteFieldFixedMatricesR3
open scoped MatrixGroups
universe u
variable {D N : Type u} [Group D] [Finite D] [Group N] [Finite N]
  {F k L : Type*} [Field F] [Finite F] [Field k] [Finite k] [Field L]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

/-- Internal original caller; the original HC theorem supplies X and hreturn. -/
theorem from_original_upper
    (ek : k →+* L) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (block : GL (Fin 3) k →* D) (hblock : Function.Injective block)
    (theta : D →* SquareClasses k)
    (hspin : ∀ g, theta (block g) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g))
    (hnonabelian : ∃ a b : theta.ker, a * b ≠ b * a)
    (phi : MulAut D) (hphi : orderOf phi = f)
    (he : ∀ M, phi (block M) = block
      (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom M))
    (B : Subgroup (MulAut N)) (hB : ∀ n : N, MulAut.conj n ∈ B)
    (act : Ambient phi ≃* B)
    (hS : (CyclicLiftGeometryR14.lower phi theta.ker).map act.toMonoidHom =
      CentralInflationGeometryR11.innerSubgroup B hB)
    (cover : N →* D)
    (hinner : ∀ n : N, act.symm (CentralInflationGeometryR11.innerMap B hB n) =
      SemidirectProduct.inl (cover n))
    (rhoD : Irr D) (rhoOmega : Irr theta.ker)
    (hrestriction : ∀ s : theta.ker, rhoD s = rhoOmega s)
    (chi : OrdinaryIrreducibleCharacter N)
    (hchi : ∀ n : N, rhoD (cover n) = chi.character n)
    (hA : BrauerRealisationInput (Ambient phi))
    (hAH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput B)
    (hBH : ∀ H : Subgroup B, BrauerRealisationInput H)
    (alpha : cyclotomicClosureˣ)
    (hchoice : alpha = 1 ∨ ((alpha : cyclotomicClosure) : ℂ) ^ f = -1)
    (X : Irr (Ambient phi)) (hX : ∀ d : D, X (SemidirectProduct.inl d) = rhoD d)
    (hreturn : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 4) tau →
      ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
        Irr.galoisConjugate hA tau X = X.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
        ell (generator phi) = CyclotomicKummerCocycle.complexRatio alpha tau) :
    ∃ P : CyclotomicMatchedPairRealization N chi B,
      P.pair.alpha.field = cyclotomicField 4 ∧ P.pair.alpha.degree = 1 := by
  let S := CyclicLiftGeometryR14.lower phi theta.ker
  have hSn : (S.map act.toMonoidHom).Normal := by
    rw [hS]
    infer_instance
  letI : S.Normal := hSn.of_map_injective act.injective
  obtain ⟨M, Y, hsup, hproper, _, hfield, hYreturn⟩ :=
    OddOrthogonalOriginalLowerR34.original_lower ek f hf hcard h2k block hblock
      theta hspin hnonabelian phi hphi he alpha hchoice
  let U := CyclicNormCarrier.carrier
    (TrialityUnipotentNormCarrierR32.lower phi
      (block (SpecialLinearGroup.toGL FieldPrimeCyclicTwelveMatricesR32.blockQuarter)))
    (TrialityUnipotentNormCarrierR32.word phi (block (SpecialLinearGroup.toGL M))) ⊔
      CyclicLiftGeometryR14.lower phi (torus block)
  let es := CyclicLiftGeometryR14.lowerEquiv phi theta.ker
  let rhoS := rhoOmega.realization.pullbackOfEquiv es.symm
  have hXIrr : Representation.IsIrreducible (X.realization.representation.comp S.subtype) := by
    letI : Representation.IsIrreducible rhoS.representation := rhoS.irreducible
    apply MatchedTensorNormal.isIrreducible_of_character_eq rhoS.representation
    funext s
    obtain ⟨t, rfl⟩ := es.surjective s
    change rhoOmega.realization.character (es.symm (es t)) =
      X.realization.character (SemidirectProduct.inl (t : D))
    rw [MulEquiv.symm_apply_apply, Irr.realization_character, Irr.realization_character,
      hX, hrestriction]
  refine OddClassicalSpinMatchingR34.exists_original_pair S (normal phi) U
    (CyclicLiftGeometryR14.lower_le_normal phi theta.ker) B hB act hS X hXIrr
    Y hsup hproper hfield hA (hAH U) hBB
    (hBH (CentralInflationTransportR34.transportedLower B act U)) ?_ chi ?_
  · intro tau hfix
    obtain ⟨ell, hx, hell⟩ := hreturn tau hfix
    exact ⟨ell, hx, hYreturn tau hfix ell hell⟩
  · intro n
    rw [hinner, hX, hchi]

end Feit.OddOrthogonalFromUpperR34
