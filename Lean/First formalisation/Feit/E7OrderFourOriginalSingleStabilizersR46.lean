import Feit.E7OrderFourOriginalAllSingleR46
import Feit.E7OrderFourOriginalSingleSeriesJoinR46
import Feit.E7D4OriginalFamilyInputsR46
import Feit.E7OriginalParentFullStabilizerR46

/-! Original order-four (ii): the complementary twenty are fixed by the
entire original automorphism group, hence by every diagonal and field
automorphism. The actual Jordan source constructs the same irreducible
restrictions and proves parent field fixation. The exact regular/adjoint
source trace identifies their actual series, and the original universal
cover transports full invariance without changing the characters.
The final raw quotient caller supplies the explicit trace compatibility. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderFourOriginalSingleStabilizersR46
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44 E7OrderThreeOriginalMatchedR44
  E7D4OriginalSelectedJordanR45 E7OrderFourOriginalLabelsR46
  E7D4OriginalFamilyInputsR46 E7OrderFourOriginalCensusR46 E7A7OriginalFamilyR44

variable {F E X N : Type} [Field F] [Field E] [Algebra F E] [Group X]
  [Finite F] [Finite E] [Group N] [Fintype N]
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
theorem original_single_stabilizers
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


    (split : FamilySource N SplitLabel component)
    (hSourceTrace : ∀ i x,
      split.jdJ.character (split.jdIota split.jdT * split.jdY)
        (singleLabel i) (split.jdM.subtype x) =
      jdJ.character jdS (singleLabel i)
        (coverInto sigma r hr coverN (split.jdEmbedding.symm x))) :
    ∀ chi ∈ originalSeries split.jdEmbedding (singleSeries split.componentSource),
      CyclicAutomorphismAmbient.characterStabilizer chi = ⊤ := by
  classical
  obtain ⟨rho0,hrho,hrational,hfield,hinj,h20,hmatched⟩ :=
    E7OrderFourOriginalAllSingleR46.original_all20
      p hp hodd hF hE sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta
      hgate hLang horder a m hrange hm hnonabelian hsplit
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF jdJ jdWeyl jdHprojection
      jdFieldLabel jdHfieldCharacter jdFieldWeyl jdHfieldProjection
      jdHJ jdEpsilon jdHepsilon jdHindex jdC0 jdHc jdHline jdNw jdHnw jdHswap jdHcomponent
      Kchar hA hD hB residue hpublished hCE hcentralizer hfull coverN hS

  have heq : originalSeries split.jdEmbedding (singleSeries split.componentSource) =
      Set.range (fun i => Irr.ofOrdinary
        ((rho0 i).pullback (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN))) :=
    E7OrderFourOriginalSingleSeriesJoinR46.original_adjoint_single_series
      split.componentSource split.jdEmbedding (OriginalS0 sigma r hr)
      (jdJ.character jdS) (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN)
      rho0 hrho hSourceTrace
  rw [heq]
  rintro chi ⟨i,rfl⟩
  let e := derivedEquiv sigma r hr
  let rho := (rho0 i).pullback e.symm.toMonoidHom e.symm.surjective
  let theta := (rho0 i).pullback (coverInto sigma r hr coverN)
    (coverInto_surjective sigma r hr coverN)
  have hRestriction : ∀ s : OriginalS sigma r hr,
      jdJ.character jdS (singleLabel i)
        (Subgroup.inclusion (derived_le_normal sigma r hr) s) = rho.character s := by
    intro s
    exact (congrFun (hrho i) (e.symm s)).symm
  have hInflate : ∀ n, theta.character n = rho.character (coverN.projection n) := fun _ => rfl
  change theta.automorphismStabilizer = ⊤
  exact E7OriginalParentFullStabilizerR46.original_parent_full_stabilizer
    (OriginalD sigma r hr) (OriginalS sigma r hr) (derived_le_normal sigma r hr)
    (originalField sigma r hr) hsplit (jdJ.character jdS (singleLabel i)) (hfield i)
    rho hRestriction hfull coverN hS theta hInflate

end Feit.E7OrderFourOriginalSingleStabilizersR46
