import Feit.E7D4OriginalAdjointParentsR45
import Feit.E7OrderThreeOriginalMatchedR44

/-! Original D4-toral Step 4, connected to the actual full-cover conclusion.
For each moved component label, the same adjoint Jordan character gives its
rational, field-fixed parent and actual irreducible restriction. The existing
prime-Levi/Lang construction uses that same parent and constructs the pair
for its literal inflation to the perfect central cover. Precise structural,
Jordan and CE source applicability remains explicit; no parent field,
restriction, extension or matched-pair conclusion is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalMovedMatchedR45
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44 E7OrderThreeOriginalMatchedR44
  E7D4OriginalSelectedJordanR45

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
theorem original_moved_matched
    [(OriginalS sigma r hr).Normal]
    (hnonabelian : ¬ IsMulCommutative (OriginalS sigma r hr))
    (hsplit : (OriginalD sigma r hr).IsComplement' (Subgroup.zpowers (originalField sigma r hr)))
    {jdC jdD jdU jdW jdI : Type}
  [CommGroup jdC] [Group jdD]
  [Group jdU] [Finite jdU] [Group jdW]
  (jdIota : jdC →* jdD) (jdSigma : MulAut jdC) (jdF : MulAut jdD)
  (jdHcentral : ∀ c d, Commute (jdIota c) d)
  (jdS jdR : jdD) (jdHs4 : jdS ^ 4 = 1) (jdHr : jdR * jdS ^ 3 * jdR⁻¹ = jdS) (jdHrF : jdF jdR = jdR)
  (jdJ : JordanSource (U := jdU) (W := jdW) (I := jdI) jdIota jdSigma jdF jdS (OriginalS0 sigma r hr))
  (jdWeyl : ℕ → jdW)
  (jdHprojection : ∀ m i w,
    jdJ.projection (jdJ.conjugationLabel (jdS ^ (2 * m + 1)) (selectedInverter jdR m) i) w =
      jdJ.projection i (jdWeyl m * w * (jdWeyl m)⁻¹))

    (jdFieldLabel : Equiv.Perm jdI)
  (jdHfieldCharacter : ∀ i h, jdJ.character jdS i ((originalAutomorphism sigma r hr) h) =
    jdJ.character (jdS ^ p) (jdFieldLabel i) h)
  (jdFieldWeyl : jdW)
  (jdHfieldProjection : ∀ i w, jdJ.projection (jdFieldLabel i) w =
    jdJ.projection i (jdFieldWeyl * w * jdFieldWeyl⁻¹))

    (jdTau : jdI → jdI) (jdHtau : Function.Involutive jdTau)
  (jdHJ : Function.Injective (jdJ.character jdS))
  (jdEpsilon : (OriginalD sigma r hr) ⧸ (OriginalS0 sigma r hr) →* ℂˣ) (jdHepsilon : jdEpsilon ≠ 1)
  (jdHindex : Nat.card ((OriginalD sigma r hr) ⧸ (OriginalS0 sigma r hr)) = 2)
  (jdC0 : jdC) (jdHc : jdSigma jdC0 = jdC0) (jdHline : jdJ.quotientLine jdC0 jdHc = jdEpsilon)
  (jdNw : jdD) (jdHnw : jdF jdNw = jdNw) (jdHswap : jdNw * jdS * jdNw⁻¹ = jdIota jdC0 * jdS)
  (jdHcomponent : ∀ i w,
    jdJ.projection (jdJ.conjugationLabel jdS jdNw i) w = jdJ.projection (jdTau i) w)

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
    (label : jdI) (hmoved : jdTau label ≠ label) :
    ∃ rho0 : OrdinaryIrreducibleCharacter (OriginalS0 sigma r hr),
      rho0.character = (jdJ.character jdS label : OriginalD sigma r hr → ℂ) ∘
        (OriginalS0 sigma r hr).subtype ∧
      ∃ Q : CyclotomicMatchedPairRealization N
          (rho0.pullback (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN))
          (rho0.pullback (coverInto sigma r hr coverN)
            (coverInto_surjective sigma r hr coverN)).automorphismStabilizer,
        Q.pair.alpha.field = cyclotomicField (torusOrder p * p) := by
  classical
  obtain ⟨hrational, hfield, rho0, hrho⟩ :=
    E7D4OriginalAdjointParentsR45.original_moved_parent
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF
      (OriginalS0 sigma r hr) jdJ jdWeyl jdHprojection
      (originalAutomorphism sigma r hr) jdFieldLabel p hodd jdHfieldCharacter
      jdFieldWeyl jdHfieldProjection jdTau jdHtau jdHJ jdEpsilon jdHepsilon jdHindex
      jdC0 jdHc jdHline jdNw jdHnw jdHswap jdHcomponent label hmoved
  let e := derivedEquiv sigma r hr
  let rho : Irr (OriginalS sigma r hr) :=
    Irr.ofOrdinary (rho0.pullback e.symm.toMonoidHom e.symm.surjective)
  have hrestrict (x : OriginalS sigma r hr) (hx : x.val ∈ OriginalD sigma r hr) :
      jdJ.character jdS label ⟨x.val,hx⟩ = rho x := by
    change jdJ.character jdS label ⟨x.val,hx⟩ = rho0.character (e.symm x)
    have he : (OriginalS0 sigma r hr).subtype (e.symm x) =
        (⟨x.val,hx⟩ : OriginalD sigma r hr) := rfl
    calc
      jdJ.character jdS label ⟨x.val,hx⟩ =
          jdJ.character jdS label ((OriginalS0 sigma r hr).subtype (e.symm x)) :=
        congrArg (fun y : OriginalD sigma r hr => jdJ.character jdS label y) he.symm
      _ = rho0.character (e.symm x) := (congrFun hrho (e.symm x)).symm
  let theta := rho0.pullback (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN)
  have hchar : ∀ u, theta.character u = rho (coverN.projection u) := fun _ => rfl
  have hseriesStable : ∀ g : OriginalA sigma r hr, ∀ chi : Irr (OriginalD sigma r hr),
      chi ∈ Set.range (jdJ.character jdS) →
        Irr.automorphism (MulAut.conjNormal g) chi ∈ Set.range (jdJ.character jdS) := by
    rintro g chi ⟨i,rfl⟩
    have hi := E7D4OriginalAdjointParentsR45.original_field_parent
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF
      (OriginalS0 sigma r hr) jdJ jdWeyl jdHprojection
      (originalAutomorphism sigma r hr) jdFieldLabel p hodd jdHfieldCharacter
      jdFieldWeyl jdHfieldProjection i
    have hinv := E7RationalParentInvarianceR43.ambient_fixed (OriginalD sigma r hr)
      (originalField sigma r hr) hsplit (jdJ.character jdS i) hi
    rw [(Irr.automorphism_eq_self_iff _ _).mpr (hinv g)]
    exact ⟨i,rfl⟩
  have hsingle : ∀ i j : Unit, ∀ chi : Irr (OriginalD sigma r hr),
      chi ∈ Set.range (jdJ.character jdS) → chi ∈ Set.range (jdJ.character jdS) → i = j := by
    intro i j _ _ _
    exact Subsingleton.elim i j
  obtain ⟨Q,hQ⟩ := E7RationalOriginalCoverR44.exists_original_cover_pair_from_series
    p hp hodd hF hE sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta
    hgate hLang horder a m hrange hm hnonabelian hsplit
    (jdJ.character jdS label) rho hrestrict hrational hfield
    (fun _ : Unit => Set.range (jdJ.character jdS)) hsingle (fun _ t => t)
    (fun g _ chi hchi => hseriesStable g chi hchi) () ⟨label,rfl⟩
    Kchar hA hD hB residue hpublished hCE hcentralizer hfull coverN hS theta hchar
  exact ⟨rho0,hrho,Q,hQ⟩

end Feit.E7D4OriginalMovedMatchedR45
