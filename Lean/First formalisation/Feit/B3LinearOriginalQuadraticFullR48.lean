import Feit.B3LinearOriginalQuadraticMatchedR48
import Feit.B3CoverFieldActionR44

/-! The quadratic linear-B3 lower construction on the original Spin cover
realizes the full character stabilizer. Field fixation follows from the
SAME constructed upper representation and the actual field lift. The raw
inner/field/diagonal normal form and the already derived diagonal exclusion
identify the action image. The literal lower subgroup and matrices remain.
Original selected-block/Jordan applicability is a separate source binding. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3LinearOriginalQuadraticFullR48
open CyclicAutomorphismAmbient
universe u
variable {D U : Type*} {A E N : Type u} [Group D] [Group U]
  [Group A] [Finite A] [Group E] [Finite E] [Group N] [Fintype N]

theorem original_quadratic_full_stabilizer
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
    (X : CharacterExtensions S (Irr.ofOrdinary rho))
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)
    (hXField : X.val.field ≤ IntermediateField.adjoin ℚ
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
      Q.pair.upperDimension = r ∧ HEq Q.pair.upper (R.comp cover) ∧
      Q.pair.lowerDimension = 1 := by
  obtain ⟨M,hM,hproper,beta,hbeta,P,hfield,hdim,hmodel,hlower⟩ :=
    B3LinearOriginalQuadraticMatchedR48.original_quadratic_matched S g hcomp hcentral
      d v p f hp hodd hd hv j hj hfixed hnoncomm rho X R hR hXField heval cover L hLN hsurj
  have htrace (l : L) : (P.upper.character (l : E) : ℂ) =
      rhoN.character (spin.symm l) := by
    calc
      _ = rho.character (MatchedSurjectivePullback.normalMap cover L S hLN l) := P.upper_affords l
      _ = rhoN.character (spin.symm l) := by rw [hrho,spin.apply_symm_apply]
  have hfieldN (n : N) : rhoN.character (phiN n)=rhoN.character n := by
    calc
      _ = (P.upper.character (spin (phiN n) : E) : ℂ) := by
        simpa only [spin.symm_apply_apply] using (htrace (spin (phiN n))).symm
      _ = (P.upper.character (fieldLift * (spin n : E) * fieldLift⁻¹) : ℂ) := by rw [hphiLift]
      _ = (P.upper.character (spin n : E) : ℂ) :=
        congrArg (fun z : cyclotomicClosure => (z : ℂ)) (P.upper.char_conj (spin n : E) fieldLift)
      _ = rhoN.character n := by simpa only [spin.symm_apply_apply] using htrace (spin n)
  have hactor := B3CoverFieldActionR44.full_action_image L spin fieldLift phiN deltaN
    rhoN hgenerate hphiLift hform hfieldN hdiagonal
  let Q := P.realizationOfUpperTrace rhoN (characterStabilizer (Irr.ofOrdinary rhoN))
    spin.symm htrace hactor
  exact ⟨M,hM,hproper,Q,HEq.rfl,hfield,hdim,hmodel,hlower⟩

end Feit.B3LinearOriginalQuadraticFullR48
