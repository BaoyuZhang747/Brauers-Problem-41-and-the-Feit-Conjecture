import Feit.OriginalCoefficientQuotientReturnR15
import Feit.CyclicLiftRestrictionR15
import Feit.CyclicLiftCarrierCoefficientReturnR14

/-! Fixed original Levi traces construct the coefficient return of the SAME
chosen extension, then restrict it to the original coinduced carrier. The
quotient character and its literal eta-inverse transport are retained. -/
noncomputable section
namespace Feit.CyclicLiftCharacterReturnR15
open CyclicLiftGeometryR14 (lower lift)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom action)
open OriginalCoefficientQuotientReturnR15 (coordinate)
open ParabolicLeviProjectionR13 (inflate)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K S I V : Type*} [Field K] [CharZero K] [Group S] [Fintype S]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (phi : MulAut S) (L : Subgroup S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (Ξ : Representation K (carrier phi L n) V) (ρ : Representation K L V)
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
  (e : V ≃ₗ[K] (I → K)) (φ : K →+* ℂ)
  [Representation.IsIrreducible (coordinateScalarExtension φ (coordinate e ρ))]
  (γ : K ≃+* K) (hfix : ∀ l : L, γ (ρ.character l) = ρ.character l)

include hext e φ hfix in
theorem exists_source_return :
    letI := lowerNormal phi L n hL hn
    ∃ ν : carrier phi L n ⧸ (lower phi L).subgroupOf (carrier phi L n) →* Kˣ,
      ∃ A : V ≃ₛₗ[RingHomClass.toRingHom γ] V,
        (∀ l x, A (ρ l x) = ρ l (A x)) ∧
        ∀ h x, A (Ξ h x) = (ν (QuotientGroup.mk'
          ((lower phi L).subgroupOf (carrier phi L n)) h) : K) • Ξ h (A x) := by
  letI := lowerNormal phi L n hL hn
  have he (l : L) : coordinate e Ξ (lowerHom phi L n l) = coordinate e ρ l := by
    change e.conjAlgEquiv K (Ξ (lowerHom phi L n l)) = e.conjAlgEquiv K (ρ l)
    rw [hext]
  letI := CyclicLiftRestrictionR15.restriction_absolutely_irreducible
    phi L n φ (coordinate e Ξ) (coordinate e ρ) he
  obtain ⟨ν, A, hlower, hret⟩ := OriginalCoefficientQuotientReturnR15.exists_return
    e ((lower phi L).subgroupOf (carrier phi L n)) φ Ξ γ
      (CyclicLiftRestrictionR15.restriction_trace_fixed phi L n Ξ ρ hext γ hfix)
  refine ⟨ν, A, ?_, hret⟩
  intro l x
  simpa only [CyclicLiftRestrictionR15.lowerEquiv_val, hext] using
    hlower (CyclicLiftRestrictionR15.lowerEquiv phi L n l) x

variable (P U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (Q W : Subgroup S) (hLQ : L ≤ Q) (hWQ : W ≤ Q)
  (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal]
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "CP" => Representation.coindV P.subtype ρP
local notation "RP" => Representation.coind P.subtype ρP
local notation "D" => CyclicLiftCorrectedCarrierR14.corrected L P U Q W
  hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' ρ phi n hL hn Ξ hext hPQ hUW

include e φ hfix in
theorem exists_corrected_return
    (r : ℕ) (horder : orderOf phi = r) (hnfix : phi n = n) (hpow : n ^ r ∈ L) :
    letI := lowerNormal phi L n hL hn
    ∃ ν : carrier phi L n ⧸ (lower phi L).subgroupOf (carrier phi L n) →* Kˣ,
      ∃ A : V ≃ₛₗ[RingHomClass.toRingHom γ] V,
      ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
        (∀ h x, A (Ξ h x) = (ν (QuotientGroup.mk'
          ((lower phi L).subgroupOf (carrier phi L n)) h) : K) • Ξ h (A x)) ∧
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise γ A f.val) ∧
        (∀ g f, AC (RP g f) = RP g (AC f)) ∧
        ∀ s : ℚ, ∀ f : CP, AC (D s f) =
          (transportedLine phi L n hL hn r horder hnfix hpow ν
            (CyclicAutomorphismAmbient.generator phi) : K) • D s (AC f) := by
  letI := lowerNormal phi L n hL hn
  obtain ⟨ν, A, _, hret⟩ := exists_source_return phi L n hL hn Ξ ρ hext e φ γ hfix
  let AC := CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv
    phi L n hL hn Ξ ρ hext ν γ A hret P U hLP hUP hdis hfactor
  refine ⟨ν, A, AC, hret, ?_, ?_, ?_⟩
  · intro f
    exact CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv_value
      phi L n hL hn Ξ ρ hext ν γ A hret P U hLP hUP hdis hfactor f
  · intro g f
    exact CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv_right
      phi L n hL hn Ξ ρ hext ν γ A hret P U hLP hUP hdis hfactor g f
  · intro s f
    exact CyclicLiftCarrierCoefficientReturnR14.corrected_return
      phi L n hL hn Ξ ρ hext ν γ A hret P U hLP hUP hdis hfactor
      Q W hLQ hWQ hdis' hfactor' hPQ hUW s r horder hnfix hpow f

end Feit.CyclicLiftCharacterReturnR15
