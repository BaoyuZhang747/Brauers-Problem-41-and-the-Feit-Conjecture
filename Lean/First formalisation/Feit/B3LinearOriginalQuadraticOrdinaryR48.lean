import Feit.B3LinearOriginalQuadraticFullR48

/-! Necessary original ordinary-upper adapter: construct the actual extension
and cyclotomic Brauer model from the same supplied ordinary character. All
original lower/cover/full-actor dictionaries are unchanged, and the returned
upper matrices are exactly this chosen model pulled back along the cover.
No new background theory or final matched outcome is an input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3LinearOriginalQuadraticOrdinaryR48
open CyclicAutomorphismAmbient
universe u
variable {D U : Type*} {A E N : Type u} [Group D] [Group U]
  [Group A] [Finite A] [Group E] [Finite E] [Group N] [Fintype N]

theorem original_ordinary_upper_full_stabilizer
    (S : Subgroup A) [S.Normal] (g : A)
    (hcomp : S.IsComplement' (Subgroup.zpowers g))
    (hcentral : Subgroup.centralizer (S : Set A) = ⊥)
    (d : D) (v : U) (p f : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hd : orderOf d = 4) (hv : orderOf v = p)
    (j : Subgroup.zpowers d × Subgroup.zpowers v →* S)
    (hj : Function.Injective j)
    (hfixed : ∀ x, Commute g (j x : A))
    (hnoncomm : ¬ IsMulCommutative S)
    (rho : OrdinaryIrreducibleCharacter S)
    (X0 : OrdinaryIrreducibleCharacter A)
    (hX0 : ∀ n : S, X0.character (n : A)=rho.character n)
    (hA : BrauerRealisationInput A)
    (hXField : X0.field ≤ IntermediateField.adjoin ℚ
      {((Real.sqrt ((p : ℝ) ^ f) : ℝ) : ℂ)})
    (heval : letI : NeZero p := ⟨hp.ne_zero⟩; let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun k => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (k ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ))
    (cover : E →* A) (L : Subgroup E) [L.Normal]
    (hLN : L ≤ S.comap cover)
    (hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L S hLN))
    (spin : N ≃* L) (rhoN : OrdinaryIrreducibleCharacter N)
    (hrho : ∀ n : N, rhoN.character n =
      rho.character (MatchedSurjectivePullback.normalMap cover L S hLN (spin n)))
    (fieldLift : E) (phiN deltaN : MulAut N)
    (hgenerate : L ⊔ Subgroup.zpowers fieldLift = ⊤)
    (hphiLift : ∀ n : N, (spin (phiN n) : E) =
      fieldLift * (spin n : E) * fieldLift⁻¹)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phiN deltaN)
    (hdiagonal : ¬ ∀ n : N, rhoN.character (deltaN n) = rhoN.character n) :
    ∃ M : Subgroup A, M = (S.subtype.comp j).range ∧ M < S ∧
    ∃ Q : CyclotomicMatchedPairRealization N rhoN (characterStabilizer (Irr.ofOrdinary rhoN)),
      HEq Q.lower ((CyclicNormCarrier.carrier M g).comap cover) ∧
      Q.pair.alpha.field = cyclotomicField (4*p) ∧
      Q.pair.upperDimension = X0.dimension ∧
      HEq Q.pair.upper ((hA.realise X0).representation.comp cover) ∧
      Q.pair.lowerDimension = 1 := by
  let X : CharacterExtensions S (Irr.ofOrdinary rho) := ⟨Irr.ofOrdinary X0,hX0⟩
  exact B3LinearOriginalQuadraticFullR48.original_quadratic_full_stabilizer
    S g hcomp hcentral d v p f hp hodd hd hv j hj hfixed hnoncomm rho X
    (hA.realise X0).representation (hA.realise X0).affords hXField heval
    cover L hLN hsurj spin rhoN hrho fieldLift phiN deltaN hgenerate hphiLift hform hdiagonal

end Feit.B3LinearOriginalQuadraticOrdinaryR48
