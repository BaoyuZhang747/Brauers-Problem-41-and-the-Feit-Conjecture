import Feit.E7DiagonalOriginalLowerR44

/-! Literal exc:e7-diagonal-field-subgroup (current e7_field_diagonal.tex
101--215). X and its two field bounds are precisely the proposition's
hypotheses. The lower subgroup, character, line and matched pair are
constructed from the actual prime-Levi/E6/torus data. The conclusion is for
the original conjugation image; no full-Aut(S) identification is required. -/

noncomputable section
namespace Feit.E7DiagonalManuscriptConclusionR44
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier

local instance (p : ℕ) : NeZero (torusOrder p) := ⟨ne_of_gt (torusOrder_pos p)⟩

variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]
  [Finite F] [Finite E] (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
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
  (a m : ℕ) (hrange : r = 2 ^ a * m)

local notation "A" => LangCarrierGeometryR11.Ambient sigma r hr
local notation "D" => LangCarrierGeometryR11.normal sigma r hr
local notation "S" => E7DiagonalE6DerivedR44.derived sigma r hr
local notation "phi" => SemidirectProduct.inr
  (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))

include hp hodd hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange in
theorem original_diagonal_field_subgroup
    [hSNormal : (S).Normal]
    (hnonabelian : ¬ IsMulCommutative S)
    (rho : Irr S) (upper : CharacterExtensions S rho)
    (hA : BrauerRealisationInput A)
    (hupper : upper.val.field ≤ cyclotomicField (torusOrder p * 2 ^ a * p))
    (hmiddle : ∀ d : (D ⊔ Subgroup.zpowers ((phi : A) ^ (2 ^ a)) : Subgroup A),
      upper (d : A) ∈ cyclotomicField (torusOrder p * p))
    (hcentralizer : Subgroup.centralizer (S : Set A) = ⊥) :
    ∃ H : Subgroup A, ∃ P : CyclotomicMatchedPairData S H rho.realization (conjugationImage S),
      P.alpha.field = cyclotomicField (torusOrder p * p) ∧ P.lowerDimension = 1 ∧
      ∀ g : A, (P.upper.character g : ℂ) = upper.val g := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hSD : S ≤ D := by
    rintro _ ⟨x, _hx, rfl⟩
    change (SemidirectProduct.inl x : A).right = 1
    rfl
  have hgen (q : A ⧸ D) : q ∈ Subgroup.zpowers (QuotientGroup.mk' D (phi : A)) :=
    CyclicAutomorphismAmbient.generator_spans (automorphism sigma r hr) q
  have hcard : Nat.card (A ⧸ D) = 2 ^ a * m :=
    (CyclicAutomorphismAmbient.quotient_card (automorphism sigma r hr)).trans
      (horder.trans hrange)
  have hfour : 4 ∣ torusOrder p := by
    unfold torusOrder
    split <;> norm_num
  have hBp : (torusOrder p).Coprime p := by
    have h8 : Nat.Coprime 8 p := by simpa using hodd.coprime_two_left.pow_left 3
    by_cases hp3 : p = 3
    · simpa only [torusOrder, if_pos hp3] using h8
    · have h3 : Nat.Coprime 3 p :=
        (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (fun he => hp3 he.symm)
      simpa only [torusOrder, if_neg hp3, show 8 * 3 = 24 by decide] using h8.mul_left h3
  let raw (j : Fin (2 ^ a)) := Classical.choice
    (E7DiagonalOriginalLowerR44.exists_original_raw p hp hodd hF hE sigma r hr C iota
      hiota hprime hstable T0 hT hcentral thetaT htheta hgate hLang horder a m
      (j : ℕ) hrange hnonabelian)
  exact E7DiagonalSamePairR43.exists_same_pair S D hSD rho upper hA phi a
    (torusOrder p) m p hgen hcard hfour hodd hBp hupper hmiddle hcentralizer raw

end Feit.E7DiagonalManuscriptConclusionR44
