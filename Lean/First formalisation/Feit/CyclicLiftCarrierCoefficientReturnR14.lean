import Feit.CyclicLiftCorrectedCarrierR14

/-! The original source extension's coefficient return restricts to the same
coinduced carrier. Its quotient line is trivial on L, and the corrected
operator inherits exactly nu composed with the original eta inverse. -/
noncomputable section
namespace Feit.CyclicLiftCarrierCoefficientReturnR14
open CyclicLiftQuotientR14 (carrier generator lowerNormal transportedLine)
open CyclicLiftGeometryR14 (lower lift)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit action)
open ParabolicLeviProjectionR13 (inflate projection)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K S V : Type*} [Field K] [CharZero K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]
  (phi : MulAut S) (L : Subgroup S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (Ξ : Representation K (carrier phi L n) V) (ρ : Representation K L V)
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
  (nu : letI := lowerNormal phi L n hL hn
    carrier phi L n ⧸ (lower phi L).subgroupOf (carrier phi L n) →* Kˣ)
  (γ : K ≃+* K) (A : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
  (hΞ : letI := lowerNormal phi L n hL hn
    ∀ h : carrier phi L n, ∀ v,
      A (Ξ h v) = (nu (QuotientGroup.mk'
        ((lower phi L).subgroupOf (carrier phi L n)) h) : K) • Ξ h (A v))

include hext hΞ in
theorem lower_commutes (l : L) (v : V) : A (ρ l v) = ρ l (A v) := by
  letI := lowerNormal phi L n hL hn
  have hq : QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L n))
      (lowerHom phi L n l) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨(l : S), l.property, rfl⟩
  simpa only [hext, hq, map_one, Units.val_one, one_smul] using hΞ (lowerHom phi L n l) v

include hΞ in
theorem sourceUnit_return (v : V) :
    letI := lowerNormal phi L n hL hn
    A ((sourceUnit phi L n Ξ).val v) =
      (nu (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L n))
        (generator phi L n)) : K) • (sourceUnit phi L n Ξ).val (A v) := by
  letI := lowerNormal phi L n hL hn
  exact hΞ (generator phi L n) v

variable (P U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "RP" => Representation.coind P.subtype ρP
local notation "CP" => Representation.coindV P.subtype ρP

include hext hΞ in
theorem inflate_commutes (p : P) (v : V) : A (ρP p v) = ρP p (A v) :=
  lower_commutes phi L n hL hn Ξ ρ hext nu γ A hΞ
    (projection P L U hLP hUP hdis hfactor p) v

def coefficientEquiv : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP :=
  CoinducedSemilinearReturnR13.coindEquiv γ A P.subtype ρP
    (inflate_commutes phi L n hL hn Ξ ρ hext nu γ A hΞ P U hLP hUP hdis hfactor)

local notation "AC" => coefficientEquiv phi L n hL hn Ξ ρ hext nu γ A hΞ
  P U hLP hUP hdis hfactor

theorem coefficientEquiv_value (f : CP) :
    (AC f).val = CoinducedSemilinearReturnR13.pointwise γ A f.val := rfl

theorem coefficientEquiv_right (g : S) (f : CP) : AC (RP g f) = RP g (AC f) :=
  CoinducedSemilinearReturnR13.coindEquiv_right γ A P.subtype ρP
    (inflate_commutes phi L n hL hn Ξ ρ hext nu γ A hΞ P U hLP hUP hdis hfactor) g f

variable (Q W : Subgroup S) (hLQ : L ≤ Q) (hWQ : W ≤ Q)
  (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal]
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

local notation "D" => CyclicLiftCorrectedCarrierR14.corrected L P U Q W
  hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' ρ phi n hL hn Ξ hext hPQ hUW

theorem corrected_return (s : ℚ)
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
    (f : CP) :
    AC (D s f) =
      (transportedLine phi L n hL hn r horder hfix hpow nu
        (CyclicAutomorphismAmbient.generator phi) : K) • D s (AC f) := by
  apply Subtype.ext
  exact CyclicLiftCarterFormulaR14.source_return phi L U n Ξ s hL hn
    r horder hfix hpow nu γ A (sourceUnit_return phi L n hL hn Ξ nu γ A hΞ) f.val

end Feit.CyclicLiftCarrierCoefficientReturnR14
