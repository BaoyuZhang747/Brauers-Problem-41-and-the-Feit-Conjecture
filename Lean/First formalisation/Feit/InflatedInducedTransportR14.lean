import Feit.InducedConstituentTransportR14
import Feit.ParabolicLeviProjectionR13

/-! Transport of the original inflated inducing representation and its actual
induced constituents. The Levi action is pulled through the inverse genuine
subgroup equivalence; all inflation and character identities are derived. -/

noncomputable section
namespace Feit.InflatedInducedTransportR14
open ParabolicLeviProjectionR13 InducedConstituentTransportR14

variable {G H V : Type*} [Group G] [Group H]
  (e : G ≃* H)
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]
  (Q L' U' : Subgroup H) (hLQ : L' ≤ Q) (hUQ : U' ≤ Q)
  (hdis' : L' ⊓ U' = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L', ∃ u : U', (q : H) = l * u)
  [(U'.subgroupOf Q).Normal]
  (hP : ∀ x : G, e x ∈ Q ↔ x ∈ P)
  (hL : ∀ x : G, e x ∈ L' ↔ x ∈ L)
  (hU : ∀ x ∈ U, e x ∈ U')

include hU in
theorem projection_equiv (p : P) :
    projection Q L' U' hLQ hUQ hdis' hfactor'
      (InductionTransport.subgroupEquiv e P Q hP p) =
    InductionTransport.subgroupEquiv e L L' hL
      (projection P L U hLP hUP hdis hfactor p) := by
  exact projection_natural P L U hLP hUP hdis hfactor
    Q L' U' hLQ hUQ hdis' hfactor' e.toMonoidHom
    (fun x hx => (hP x).mpr hx) (fun x hx => (hL x).mpr hx) hU p

variable [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ L V)

include hU in
theorem inflated_action (p : P) :
    inflate Q L' U' hLQ hUQ hdis' hfactor'
      (ρ.comp (InductionTransport.subgroupEquiv e L L' hL).symm.toMonoidHom)
      (InductionTransport.subgroupEquiv e P Q hP p) =
    inflate P L U hLP hUP hdis hfactor ρ p := by
  change ρ ((InductionTransport.subgroupEquiv e L L' hL).symm
    (projection Q L' U' hLQ hUQ hdis' hfactor'
      (InductionTransport.subgroupEquiv e P Q hP p))) =
    ρ (projection P L U hLP hUP hdis hfactor p)
  rw [projection_equiv e P L U hLP hUP hdis hfactor
    Q L' U' hLQ hUQ hdis' hfactor' hP hL hU p, MulEquiv.symm_apply_apply]

variable [FiniteDimensional ℂ V]

include hU in
theorem inflated_character (p : P) :
    (inflate Q L' U' hLQ hUQ hdis' hfactor'
      (ρ.comp (InductionTransport.subgroupEquiv e L L' hL).symm.toMonoidHom)).character
      (InductionTransport.subgroupEquiv e P Q hP p) =
    (inflate P L U hLP hUP hdis hfactor ρ).character p := by
  exact congrArg (LinearMap.trace ℂ V)
    (inflated_action e P L U hLP hUP hdis hfactor
      Q L' U' hLQ hUQ hdis' hfactor' hP hL hU ρ p)

include hU in
theorem transported_character :
    (inflate Q L' U' hLQ hUQ hdis' hfactor'
      (ρ.comp (InductionTransport.subgroupEquiv e L L' hL).symm.toMonoidHom)).character =
    fun q => (inflate P L U hLP hUP hdis hfactor ρ).character
      ((InductionTransport.subgroupEquiv e P Q hP).symm q) := by
  funext q
  simpa only [MulEquiv.apply_symm_apply] using
    inflated_character e P L U hLP hUP hdis hfactor
      Q L' U' hLQ hUQ hdis' hfactor' hP hL hU ρ
      ((InductionTransport.subgroupEquiv e P Q hP).symm q)

variable [Finite G] [Finite H]

include hP hU in
theorem induced_pairing (χ : Irr H) :
    characterInnerProduct (VirtualFiberProduct.pullbackIrr e χ : G → ℂ)
      (inducedCharacterFunction P (inflate P L U hLP hUP hdis hfactor ρ).character) =
    characterInnerProduct (χ : H → ℂ) (inducedCharacterFunction Q
      (inflate Q L' U' hLQ hUQ hdis' hfactor'
        (ρ.comp (InductionTransport.subgroupEquiv e L L' hL).symm.toMonoidHom)).character) := by
  have hp := InducedConstituentTransportR14.induced_pairing e P Q hP
    (inflate P L U hLP hUP hdis hfactor ρ).character χ
  rw [← transported_character e P L U hLP hUP hdis hfactor
    Q L' U' hLQ hUQ hdis' hfactor' hP hL hU ρ] at hp
  exact hp

include hP hU in
theorem induced_constituent_pushforward (χ : Irr G) :
    (VirtualFiberProduct.pullbackIrr e.symm χ).degree = χ.degree ∧
    characterInnerProduct (VirtualFiberProduct.pullbackIrr e.symm χ : H → ℂ)
      (inducedCharacterFunction Q (inflate Q L' U' hLQ hUQ hdis' hfactor'
        (ρ.comp (InductionTransport.subgroupEquiv e L L' hL).symm.toMonoidHom)).character) =
    characterInnerProduct (χ : G → ℂ)
      (inducedCharacterFunction P (inflate P L U hLP hUP hdis hfactor ρ).character) := by
  have hp := InducedConstituentTransportR14.induced_constituent_pushforward e P Q hP
    (inflate P L U hLP hUP hdis hfactor ρ).character χ
  rw [← transported_character e P L U hLP hUP hdis hfactor
    Q L' U' hLQ hUQ hdis' hfactor' hP hL hU ρ] at hp
  exact hp

include hP hU in
theorem induced_unequal_iff :
    UnequalDegreeConstituents
      (inducedCharacterFunction P (inflate P L U hLP hUP hdis hfactor ρ).character) ↔
    UnequalDegreeConstituents (inducedCharacterFunction Q
      (inflate Q L' U' hLQ hUQ hdis' hfactor'
        (ρ.comp (InductionTransport.subgroupEquiv e L L' hL).symm.toMonoidHom)).character) := by
  have hp := InducedConstituentTransportR14.induced_unequal_iff e P Q hP
    (inflate P L U hLP hUP hdis hfactor ρ).character
  rw [← transported_character e P L U hLP hUP hdis hfactor
    Q L' U' hLQ hUQ hdis' hfactor' hP hL hU ρ] at hp
  exact hp

end Feit.InflatedInducedTransportR14
