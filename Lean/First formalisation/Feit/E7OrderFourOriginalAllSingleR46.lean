import Feit.E7D4OriginalMovedMatchedR45
import Feit.E7OrderFourOriginalSingleRestrictionsR46

/-! Original order-four Step2 on the20 moved factor-swap orbits.
One actual adjoint Jordan family with the A3²A1 partition labels supplies
all20 distinct irreducible restrictions, rational field-fixed parents and
full-stabilizer matched realizations on the SAME original cover. The
arbitrary-label selected-inverter and moved-parent APIs are reused; their
A3²A1 Jordan/ordinary projection and component-twist source applicability
is explicit. No D4 label action or character interpretation is imported.
No rationality, restriction irreducibility, count or matched outcome is
an input. Final identification with the actual regular series is separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderFourOriginalAllSingleR46
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44 E7OrderThreeOriginalMatchedR44
  E7D4OriginalSelectedJordanR45 E7OrderFourOriginalLabelsR46
  E7OrderFourOriginalSingleRestrictionsR46

variable {F E X N : Type} [Field F] [Field E] [Algebra F E] [Group X]
  [Finite F] [Finite E] [Group N] [Finite N]
  (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
  (hF : Nat.card F = p) (hE : Nat.card E = p ^ 2)
  (sigma : X →* X) (r : ℕ) (hr : 0 < r) [Finite (fixed sigma r)]
  (C : Subgroup X) (iota : Levi F →* C) (hiota : Function.Injective iota)
  (hprime : ∀ x : Levi F, sigma (iota x : X) = iota x)
  (hstable : ∀ c : C, sigma (c : X) ∈ C)
  (T0 : Subgroup X) [IsMulCommutative T0] (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (thetaT : MulAut T0) (htheta : ∀ t : T0, (thetaT t : X) = sigma (t : X))
  (hgate : commutator (fixed sigma r) ⊔ (Subgroup.inclusion hT).range = ⊤)
  [Group.IsPerfect ↥(C ⊓ fixed sigma r : Subgroup X)]
  (hLang : ∀ n : C, ∃ b : C, (b : X)⁻¹ * sigma^[r] (b : X) = (n : X)⁻¹)
  (horder : orderOf (automorphism sigma r hr) = r)
  (a m : ℕ) (hrange : r = 2 ^ a * m) (hm : Odd m)


include hp hodd hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange hm in
theorem original_all20
    [(OriginalS sigma r hr).Normal]
    (hnonabelian : ¬ IsMulCommutative (OriginalS sigma r hr))
    (hsplit : (OriginalD sigma r hr).IsComplement' (Subgroup.zpowers (originalField sigma r hr)))
    {jdC jdD jdU jdW : Type}
  [CommGroup jdC] [Group jdD]
  [Group jdU] [Finite jdU] [Group jdW]
  (jdIota : jdC →* jdD) (jdSigma : MulAut jdC) (jdF : MulAut jdD)
  (jdHcentral : ∀ c d, Commute (jdIota c) d)
  (jdS jdR : jdD) (jdHs4 : jdS ^ 4 = 1) (jdHr : jdR * jdS ^ 3 * jdR⁻¹ = jdS) (jdHrF : jdF jdR = jdR)
  (jdJ : JordanSource (U := jdU) (W := jdW) (I := SplitLabel) jdIota jdSigma jdF jdS (OriginalS0 sigma r hr))
  (jdWeyl : ℕ → jdW)
  (jdHprojection : ∀ m i w,
    jdJ.projection (jdJ.conjugationLabel (jdS ^ (2 * m + 1)) (selectedInverter jdR m) i) w =
      jdJ.projection i (jdWeyl m * w * (jdWeyl m)⁻¹))

    (jdFieldLabel : Equiv.Perm SplitLabel)
  (jdHfieldCharacter : ∀ i h, jdJ.character jdS i ((originalAutomorphism sigma r hr) h) =
    jdJ.character (jdS ^ p) (jdFieldLabel i) h)
  (jdFieldWeyl : jdW)
  (jdHfieldProjection : ∀ i w, jdJ.projection (jdFieldLabel i) w =
    jdJ.projection i (jdFieldWeyl * w * jdFieldWeyl⁻¹))

    
  (jdHJ : Function.Injective (jdJ.character jdS))
  (jdEpsilon : (OriginalD sigma r hr) ⧸ (OriginalS0 sigma r hr) →* ℂˣ) (jdHepsilon : jdEpsilon ≠ 1)
  (jdHindex : Nat.card ((OriginalD sigma r hr) ⧸ (OriginalS0 sigma r hr)) = 2)
  (jdC0 : jdC) (jdHc : jdSigma jdC0 = jdC0) (jdHline : jdJ.quotientLine jdC0 jdHc = jdEpsilon)
  (jdNw : jdD) (jdHnw : jdF jdNw = jdNw) (jdHswap : jdNw * jdS * jdNw⁻¹ = jdIota jdC0 * jdS)
  (jdHcomponent : ∀ i w,
    jdJ.projection (jdJ.conjugationLabel jdS jdNw i) w = jdJ.projection (component i) w)

    (Kchar : IntermediateField ℚ ℂ) [NumberField Kchar]
    (hA : BrauerRealisationInput (OriginalA sigma r hr))
    (hD : BrauerRealisationInput (OriginalD sigma r hr))
    (hB : BrauerRealisationInput (overgroup (OriginalD sigma r hr)
      (originalField sigma r hr) (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput (OriginalD sigma r hr))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (OriginalD sigma r hr) (residue ell hell) Kchar (Set.range (jdJ.character jdS)))
    (hcentralizer : Subgroup.centralizer (OriginalS sigma r hr : Set (OriginalA sigma r hr)) = ⊥)
    (hfull : Function.Surjective (conjugationAction (OriginalS sigma r hr)))
    (coverN : UniversalPerfectCentralCover N (OriginalS sigma r hr))
    (hS : Subgroup.center (OriginalS sigma r hr) = ⊥)
 :
    ∃ rho0 : SingleIndex → OrdinaryIrreducibleCharacter (OriginalS0 sigma r hr),
      (∀ i, (rho0 i).character = (jdJ.character jdS (singleLabel i) : OriginalD sigma r hr → ℂ) ∘
        (OriginalS0 sigma r hr).subtype) ∧
      (∀ i, (jdJ.character jdS (singleLabel i)).field = ⊥) ∧
      (∀ i h, jdJ.character jdS (singleLabel i) (originalAutomorphism sigma r hr h) =
        jdJ.character jdS (singleLabel i) h) ∧
      Function.Injective (fun i => Irr.ofOrdinary
        ((rho0 i).pullback (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN))) ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary
        ((rho0 i).pullback (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN)))) = 20 ∧
      ∀ i, ∃ Q : CyclotomicMatchedPairRealization N
          ((rho0 i).pullback (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN))
          ((rho0 i).pullback (coverInto sigma r hr coverN)
            (coverInto_surjective sigma r hr coverN)).automorphismStabilizer,
        Q.pair.alpha.field = cyclotomicField (torusOrder p * p) := by
  classical
  have hex (i : SingleIndex) :=
    E7D4OriginalMovedMatchedR45.original_moved_matched
      p hp hodd hF hE sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta
      hgate hLang horder a m hrange hm hnonabelian hsplit
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF jdJ jdWeyl jdHprojection
      jdFieldLabel jdHfieldCharacter jdFieldWeyl jdHfieldProjection component component_involutive
      jdHJ jdEpsilon jdHepsilon jdHindex jdC0 jdHc jdHline jdNw jdHnw jdHswap jdHcomponent
      Kchar hA hD hB residue hpublished hCE hcentralizer hfull coverN hS
      (singleLabel i) (single_moved i)
  choose rho0 hrho hmatched using hex
  have htwist (i : SplitLabel) :=
    E7D4OriginalAdjointParentsR45.original_component_twist
      jdIota jdSigma jdF jdS (OriginalS0 sigma r hr) jdJ component component_involutive
      jdEpsilon jdC0 jdHc jdHline jdNw jdHnw jdHswap jdHcomponent i
  have hinj : Function.Injective (fun i => Irr.ofOrdinary (rho0 i)) := by
    intro i j he
    have hc : (jdJ.character jdS (singleLabel i) : OriginalD sigma r hr → ℂ) ∘
        (OriginalS0 sigma r hr).subtype =
        (jdJ.character jdS (singleLabel j) : OriginalD sigma r hr → ℂ) ∘
        (OriginalS0 sigma r hr).subtype := by
      rw [←hrho i,←hrho j]
      funext n
      exact congrArg (fun chi : Irr (OriginalS0 sigma r hr) => chi n) he
    have heq := E7OddConnectedInvolutionSeriesR39.restriction_injective
      (OriginalS0 sigma r hr) (selectedParents (jdJ.character jdS))
      (oppositeParents (jdJ.character jdS)) jdEpsilon jdHindex jdHepsilon
      (original_parent_disjoint (jdJ.character jdS) jdHJ)
      (original_parent_twist (OriginalS0 sigma r hr) jdEpsilon (jdJ.character jdS) htwist)
      (show jdJ.character jdS (singleLabel i) ∈ selectedParents (jdJ.character jdS) from ⟨i,rfl⟩)
      (show jdJ.character jdS (singleLabel j) ∈ selectedParents (jdJ.character jdS) from ⟨j,rfl⟩) hc
    exact single_label_injective (jdHJ heq)
  let theta (i : SingleIndex) := (rho0 i).pullback
    (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN)
  have hi : Function.Injective (fun i => Irr.ofOrdinary (theta i)) := by
    intro i j he
    apply hinj
    apply Irr.ext
    intro n
    obtain ⟨v,rfl⟩ := coverInto_surjective sigma r hr coverN n
    exact congrArg (fun chi : Irr N => chi v) he
  let E : SingleIndex ≃ Set.range (fun i => Irr.ofOrdinary (theta i)) :=
    Equiv.ofBijective (fun i => ⟨Irr.ofOrdinary (theta i),i,rfl⟩) ⟨by
      intro i j h
      exact hi (congrArg Subtype.val h),by
      rintro ⟨chi,i,rfl⟩
      exact ⟨i,rfl⟩⟩
  refine ⟨rho0,hrho,?_,?_,hi,(Nat.card_congr E).symm.trans (by simpa only [Nat.card_eq_fintype_card] using single_index_card),hmatched⟩
  · intro i
    exact E7D4OriginalAdjointParentsR45.original_rational_parent
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF
      (OriginalS0 sigma r hr) jdJ jdWeyl jdHprojection (singleLabel i)
  · intro i h
    exact E7D4OriginalAdjointParentsR45.original_field_parent
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF
      (OriginalS0 sigma r hr) jdJ jdWeyl jdHprojection
      (originalAutomorphism sigma r hr) jdFieldLabel p hodd jdHfieldCharacter
      jdFieldWeyl jdHfieldProjection (singleLabel i) h

end Feit.E7OrderFourOriginalAllSingleR46
