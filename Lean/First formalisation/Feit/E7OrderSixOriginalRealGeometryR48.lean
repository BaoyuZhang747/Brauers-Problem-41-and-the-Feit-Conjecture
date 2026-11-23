import Feit.E7DiagonalOriginalLowerR44
import Feit.E7OrderSixRealParentOriginalPairR48

/-! The original fixed order-six real-parent conclusion with its lower
carrier constructed from the retained prime Levi and same E6 Lang geometry.
The intermediate real/degree/twelfth-field deductions come from the actual
rational-lift Jordan parent; no chosen upper extension, raw lower carrier,
lower line or matched output is assumed. This uses p!=3, as required by the
order-six prime-to12 source. Exact original group/cover/basic-set dictionaries
remain explicit and the exchanged-parent branch is separate. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalRealGeometryR48
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2

local instance (p : ℕ) : NeZero (torusOrder p) := ⟨ne_of_gt (torusOrder_pos p)⟩

variable {F E X U : Type} [Field F] [Field E] [Algebra F E] [Group X]
  [Finite F] [Finite E] [Group U] [Finite U]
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

local notation "A" => LangCarrierGeometryR11.Ambient sigma r hr
local notation "D" => LangCarrierGeometryR11.normal sigma r hr
local notation "S" => E7DiagonalE6DerivedR44.derived sigma r hr
local notation "phi" => SemidirectProduct.inr
  (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))

include hp hodd hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange hm in
theorem exists_original_real_cover_pair (hp3 : p≠3)
    [hSNormal : (S).Normal]
    (hnonabelian : ¬ IsMulCommutative S)
    (hsplit : (D).IsComplement' (Subgroup.zpowers phi))
    (chi : Irr D) (rho : Irr S)
    (hrestrict : ∀ s : S, ∀ hs : s.val ∈ D, chi ⟨s.val, hs⟩ = rho s)
    (hreal : ∀ d, star (chi d)=chi d)
    (hdegree : Module.finrank ℚ chi.field≤2)
    (hcyclotomic : chi.field≤cyclotomicField 12)
    (hfield : ∀ d : D, chi (MulAut.conjNormal phi d) = chi d)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hB : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3*p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput D)
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3*p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt D (complement phi m) chi ell (residue ell hell)))
    (hcentralizer : Subgroup.centralizer (S : Set A) = ⊥)
    (hfull : Function.Surjective (conjugationAction S))
    (cover : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
    (thetaU : OrdinaryIrreducibleCharacter U)
    (hchar : ∀ u, thetaU.character u = rho (cover.projection u)) :
    ∃ Q : CyclotomicMatchedPairRealization U thetaU thetaU.automorphismStabilizer,
      Q.pair.alpha.field = cyclotomicField (24 * p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hSD : S ≤ D := by
    rintro _ ⟨x, _hx, rfl⟩
    change (SemidirectProduct.inl x : A).right = 1
    rfl
  have ho : orderOf (phi : A) = 2 ^ a * m := by
    calc
      orderOf (phi : A) = orderOf (CyclicAutomorphismAmbient.generatorAut
          (automorphism sigma r hr)) :=
        orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective _
      _ = orderOf (automorphism sigma r hr) :=
        (orderOf_injective (Subgroup.zpowers (automorphism sigma r hr)).subtype
          Subtype.val_injective _).symm
      _ = 2 ^ a * m := horder.trans hrange
  have htorus : torusOrder p=24 := by simp only [torusOrder,if_neg hp3]
  have hBp : Nat.Coprime 24 p := by
    have h8 : Nat.Coprime 8 p := by simpa using hodd.coprime_two_left.pow_left 3
    have h3 : Nat.Coprime 3 p :=
      (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (fun he => hp3 he.symm)
    exact h8.mul_left h3
  let raw (j : Fin (2 ^ a)) := Classical.choice
    (E7DiagonalOriginalLowerR44.exists_original_raw p hp hodd hF hE sigma r hr C iota
      hiota hprime hstable T0 hT hcentral thetaT htheta hgate hLang horder a m
      (j : ℕ) hrange hnonabelian)
  have raw24 (j : Fin (2^a)) : E7DiagonalSamePairR43.RawCarrier S D phi
      (cyclotomicField (24*p))
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24*2^a)) ^ (j : ℕ)) := by
    simpa only [htorus] using raw j
  exact E7OrderSixRealParentOriginalPairR48.exists_original_cover_pair S D hSD phi hsplit
    chi rho (fun s => hrestrict s (hSD s.property)) hreal hdegree hcyclotomic hfield a m
    p ho hm hodd hBp hA hD hB residue hpublished hsets hcentralizer raw24 hfull
    cover hS thetaU hchar

end Feit.E7OrderSixOriginalRealGeometryR48
