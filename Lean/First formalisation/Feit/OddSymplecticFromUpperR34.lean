import Feit.OddSymplecticOriginalLowerR34
import Feit.OddClassicalSpinMatchingR34

/-! Original odd-C matching from the original HC upper. The literal two-plane
lower construction uses the same alpha. The original unipotent restriction
and central inflation identify chi for both Sp and PSp. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddSymplecticFromUpperR34
open Matrix CyclicAutomorphismAmbient OddSymplecticTwoPlaneR34 OddSymplecticTorusR34
open FiniteFieldFixedMatricesR3
open scoped MatrixGroups
universe u
variable {D N : Type u} [Group D] [Finite D] [Group N] [Finite N]
  {G C F k L E I : Type*} [Group G] [CommGroup C]
  [Field F] [Finite F] [Field k] [Finite k] [Field L]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field E] [Finite E] [Algebra k E] [Fintype I] [DecidableEq I]

/-- The original HC upper is matched with its same-alpha native lower line. -/
theorem from_original_upper
    (ek : k →+* L) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (p0 p1 : I) (hne : p1 ≠ p0)
    (rho : G →* GL (Fin 2 × I) k) (hrho : Function.Injective rho) (pi : G →* D)
    (first : SL(2, k) →* G) (simultaneous : GL (Fin 2) k →* G)
    (hfirst : ∀ M, (rho (first M) : Matrix (Fin 2 × I) (Fin 2 × I) k) = firstMatrix p0 M)
    (hsim : ∀ B, (rho (simultaneous B) : Matrix (Fin 2 × I) (Fin 2 × I) k) = sameMatrix B)
    (hker : ∀ g, pi g = 1 → ∃ c : kˣ, rho g = GeneralLinearGroup.scalar (Fin 2 × I) c)
    (q : C →* GL (Fin 2) k)
    (hqcoord : ∀ z, ∃ a b : k, (q z : Matrix (Fin 2) (Fin 2) k) = !![a, -b; b, a])
    (hcases : (∃ es : (kˣ × kˣ) ≃* C,
        ∀ a b, GeneralLinearGroup.det (q (es (a, b))) = a * b) ∨
      (∃ en : Eˣ ≃* C,
        ∀ z, GeneralLinearGroup.det (q (en z)) = Units.map (Algebra.norm k (S := E)) z))
    (theta : D →* SquareClasses k)
    (htheta : ∀ B, theta (pi (simultaneous B)) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det B))
    (hfirstS : ∀ M, theta (pi (first M)) = 1)
    (hnonabelian : ∃ a b : theta.ker, a * b ≠ b * a)
    (phi : MulAut D) (hphi : orderOf phi = f) (tauC : MulAut C)
    (heFirst : ∀ M, phi (pi (first M)) = pi (first
      (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M)))
    (heSim : ∀ B, phi (pi (simultaneous B)) = pi (simultaneous
      (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom B)))
    (heq : ∀ z, GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom (q z) = q (tauC z))
    (B : Subgroup (MulAut N)) (hB : ∀ n : N, MulAut.conj n ∈ B)
    (act : Ambient phi ≃* B)
    (hS : (CyclicLiftGeometryR14.lower phi theta.ker).map act.toMonoidHom =
      CentralInflationGeometryR11.innerSubgroup B hB)
    (cover : N →* D)
    (hinner : ∀ n : N, act.symm (CentralInflationGeometryR11.innerMap B hB n) =
      SemidirectProduct.inl (cover n))
    (rhoD : Irr D) (rhoS0 : Irr theta.ker)
    (hrestriction : ∀ s : theta.ker, rhoD s = rhoS0 s)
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
    OddSymplecticOriginalLowerR34.original_lower ek f hf hcard h2k p0 p1 hne
      rho hrho pi first simultaneous hfirst hsim hker q hqcoord hcases
      theta htheta hfirstS hnonabelian phi hphi tauC heFirst heSim heq alpha hchoice
  let U := CyclicNormCarrier.carrier
    (TrialityUnipotentNormCarrierR32.lower phi
      (pi (first FieldPrimeCyclicTwelveMatricesR32.quarter)))
    (TrialityUnipotentNormCarrierR32.word phi (pi (first M))) ⊔
      CyclicLiftGeometryR14.lower phi (torus (pi.comp simultaneous) q)
  let es := CyclicLiftGeometryR14.lowerEquiv phi theta.ker
  let rhoS := rhoS0.realization.pullbackOfEquiv es.symm
  have hXIrr : Representation.IsIrreducible (X.realization.representation.comp S.subtype) := by
    letI : Representation.IsIrreducible rhoS.representation := rhoS.irreducible
    apply MatchedTensorNormal.isIrreducible_of_character_eq rhoS.representation
    funext s
    obtain ⟨t, rfl⟩ := es.surjective s
    change rhoS0.realization.character (es.symm (es t)) =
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

end Feit.OddSymplecticFromUpperR34
