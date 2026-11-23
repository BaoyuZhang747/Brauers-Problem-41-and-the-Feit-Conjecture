import Feit.B3ConnectedOriginalResidualReturnR50
import Feit.B3ConnectedOriginalResidualMultiplicityR50
import Feit.OddSymplecticFromUpperR34

/-! The original two residual SO7 characters reach the original Spin
matched conclusion. The n=2 upper/alpha is an earlier native output, before
twist and induction. The exact HC multiplicity is transported internally;
the same alpha supplies the retained two-plane/torus lower through the
literal GSp4 exterior-quotient map into SO7. That map need not be surjective.
No SO7 upper, common return, lower character or matched conclusion is input.
Original matrix, Jordan, positive-field and cover dictionaries remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalResidualMatchedR50
open Matrix CyclicAutomorphismAmbient OddSymplecticTwoPlaneR34 OddSymplecticTorusR34
open FiniteFieldFixedMatricesR3 B3ConnectedOriginalResidualReturnR50
open scoped MatrixGroups
variable {D N H : Type} [Group D] [Fintype D] [Group N] [Finite N] [Group H] [Fintype H]
  {G4 C F k Lbar E I : Type*} [Group G4] [CommGroup C]
  [Field F] [Finite F] [Field k] [Finite k] [Field Lbar]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F Lbar] [Algebra.IsAlgebraic F Lbar] [IsAlgClosed Lbar]
  [Field E] [Finite E] [Algebra k E] [Fintype I] [DecidableEq I]

theorem original_residual_matched
    (ek : k →+* Lbar) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (p0 p1 : I) (hne : p1 ≠ p0)
    (rho : G4 →* GL (Fin 2 × I) k) (hrho : Function.Injective rho) (pi : G4 →* D)
    (first : SL(2, k) →* G4) (simultaneous : GL (Fin 2) k →* G4)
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
    (P L U : Subgroup D) (hLP : L≤P) (hUP : U≤P)
    (hdis : L⊓U=⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : D)=l*u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom=P) (hL : L.map phi.toMonoidHom=L)
    (hU : U.map phi.toMonoidHom=U)
    (piL : L →* H) (psi : MulAut H)
    (hpiL : ∀ l, piL (CyclicLiftInflatedSourceR14.lowerAction
      phi L 1 hL (Subgroup.one_mem _) l)=psi (piL l))
    (horder : orderOf psi=orderOf phi)
    (Z : Irr (Ambient psi)) (epsilon : L →* ℂˣ)
    (hepsilon : ∀ l, epsilon (CyclicLiftInflatedSourceR14.lowerAction
      phi L 1 hL (Subgroup.one_mem _) l)=epsilon l)
    (hrat : ∀ l, ∃ c : ℚ, (epsilon l : ℂ)=(c : ℂ))
    (hinv : ∀ g, rhoD (phi g)=rhoD g) (hrhoD : rhoD.field=⊥)
    (hHC : characterInnerProduct (rhoD : D → ℂ)
      (Representation.ind P.subtype (ParabolicLeviProjectionR13.inflate
        P L U hLP hUP hdis hfactor (originalLambda L piL psi Z epsilon))).character=1)
    (hH : BrauerRealisationInput (Ambient psi))
    (alpha : cyclotomicClosureˣ)
    (hchoice : alpha=1 ∨ ((alpha : cyclotomicClosure) : ℂ)^f = -1)
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 4) sigma →
      ∃ nu : Ambient psi ⧸ normal psi →* ℂˣ,
        Irr.galoisConjugate hH sigma Z=Z.twist (nu.comp (QuotientGroup.mk' (normal psi))) ∧
        nu (generator psi)=CyclotomicKummerCocycle.complexRatio alpha sigma) :
    ∃ Q : CyclotomicMatchedPairRealization N chi B,
      Q.pair.alpha.field=cyclotomicField 4 ∧ Q.pair.alpha.degree=1 := by
  have hmult := B3ConnectedOriginalResidualMultiplicityR50.original_normal_multiplicity_one
    phi P L U hLP hUP hdis hfactor hP hL hU
    (originalLambda L piL psi Z epsilon)
    (originalXi phi L hL piL psi hpiL horder Z epsilon hepsilon)
    (originalXi_normal phi L hL piL psi hpiL horder Z epsilon hepsilon) rhoD hHC
  obtain ⟨X,hX,hreturn⟩ := original_residual_upper_same_root
    phi P L U hLP hUP hdis hfactor hP hL hU piL psi hpiL horder
    Z epsilon hepsilon hrat rhoD hinv hmult hA hH hrhoD alpha hreturns
  exact OddSymplecticFromUpperR34.from_original_upper
    ek f hf hcard h2k p0 p1 hne rho hrho pi first simultaneous hfirst hsim hker
    q hqcoord hcases theta htheta hfirstS hnonabelian phi hphi tauC heFirst heSim heq
    B hB act hS cover hinner rhoD rhoS0 hrestriction chi hchi hA hAH hBB hBH
    alpha hchoice X hX hreturn

set_option pp.maxSteps 20000 in
#check original_residual_matched
end Feit.B3ConnectedOriginalResidualMatchedR50
