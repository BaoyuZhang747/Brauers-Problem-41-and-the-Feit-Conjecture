import Feit.E7ToralRawCarrierR54
import Feit.B3FixedTorusLangLiftsR43

/-! Construct the raw E7 carrier family from the actual commutative
torus-times-additive point group and its Lang map. The retained generic
Lang endpoint derives every lift power; no carrier or norm-surjectivity
conclusion is supplied. The actual subgroup, line and field coordinates
remain the explicit original product-line construction. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7ToralRawCarrierFromLangR54
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3 E7ToralRawCarrierR54

variable {A T : Type} [Group A] [Finite A] [CommGroup T]
    (N : Subgroup A) [N.Normal] (phi : A) (L m : ℕ)
    (K : IntermediateField ℚ ℂ) (z : cyclotomicClosureˣ)
    (M : Subgroup A) (hproper : M < N)
    (beta : M →* ℂˣ) (hfield : characterField (fun x => (beta x : ℂ)) = K)
    (central : M) (hbeta : (beta central : ℂ) = (z : ℂ) ^ L)
    (hcentral : Subgroup.centralizer (N : Set A) ≤ M)
    (psi : MulAut T)
    (hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ (L * m)) b = t)
    (iota : fixedTorus psi (L * m) →* A)
    (hF : ∀ t, phi * iota t = iota (torusAutomorphism psi (L * m) t) * phi)
    (hTN : ∀ t, iota t ∈ N)
    (hTM : ∀ t, iota t ∈ Subgroup.centralizer (M : Set A))
    (hphiM : phi ∈ Subgroup.centralizer (M : Set A))
    (hphi : phi ^ (L * m) = 1)
    (d : fixedTorus psi (L * m))
    (hd : torusAutomorphism psi (L * m) d = d)
    (hdcentral : iota d = (central : A))

/-- Every phase uses the same subgroup, line and field. Only its actual
Lang witness changes. -/
def rawFamily (j : Fin L) : RawCarrier N phi L m K z j := by
  let ex := B3FixedTorusLangLiftsR43.exists_original_lift psi (L * m) hLang
    iota phi hF N M hTN hTM hphiM m hphi d hd j.val
  let g := Classical.choose ex
  have hg := Classical.choose_spec ex
  exact {
    subgroup := M
    proper := hproper
    beta := beta
    field := hfield
    central := central
    lift := iota g * phi
    lift_quotient := hg.1
    lift_centralizes := hg.2.1
    power := hg.2.2.trans (congrArg (fun x : A => x ^ (m * j.val)) hdcentral)
    beta_central := hbeta
    centralizer_le := hcentral
  }

end Feit.E7ToralRawCarrierFromLangR54
