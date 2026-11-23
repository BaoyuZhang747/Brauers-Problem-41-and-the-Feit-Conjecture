import Feit.OriginalParabolicCoefficientGlobalR13
import Feit.OriginalParabolicCoefficientReturnR13

/-! The one original-field return has the same cochain on the whole original
ambient group. The quotient cochain is transported by the actual eta inverse. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicCoefficientGlobalReturnR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientModelR13
  OriginalParabolicCoefficientGlobalR13 CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N H : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (conjugationAction (N.subgroupOf H) h l) = τ.character l)
  (hB : BrauerRealisationInput (InvariantLowerFiniteCoverR13.Cover
    (N.subgroupOf H) τ hinv))
  (P Q U W : Subgroup N)
  (hLP : H.subgroupOf N ≤ P) (hLQ : H.subgroupOf N ≤ Q)
  (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hLU : (H.subgroupOf N) ⊓ U = ⊥) (hLW : (H.subgroupOf N) ⊓ W = ⊥)
  (hfactorP : ∀ p : P, ∃ l : H.subgroupOf N, ∃ u : U, (p : N) = l * u)
  (hfactorQ : ∀ p : Q, ∃ l : H.subgroupOf N, ∃ w : W, (p : N) = l * w)
  [(U.subgroupOf P).Normal] [(W.subgroupOf Q).Normal]
  (hWP : W ⊓ P = ⊥) (k : ℕ) (hk : 0 < k)
  (hUcard : Nat.card U = k ^ 2) (hWcard : Nat.card W = k ^ 2)
  [Representation.IsIrreducible (Representation.coind P.subtype
    (coordinateScalarExtension (algebraMap cyclotomicClosure ℂ)
      (inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
        (leviRepresentation H N τ hinv hB))))]

local instance subgroupFintype (S : Subgroup A) : Fintype S := Fintype.ofFinite _

local notation "K" => cyclotomicClosure
local notation "CV" => Fin (Module.finrank ℂ V) → K

local notation "RP" => inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
  (leviRepresentation H N τ hinv hB)
local notation "RQ" => inflate Q (H.subgroupOf N) W hLQ hWQ hLW hfactorQ
  (leviRepresentation H N τ hinv hB)
local notation "Act" => OriginalParabolicPairActionR13.action N H
local notation "Lower" => InvariantLowerCoefficientOperatorsR13.operator
  (N.subgroupOf H) τ hinv hB

local notation "Normal" => InvariantLowerCyclotomicModelR13.normal
  (N.subgroupOf H) τ hinv hB

variable (hNH : N ⊔ H = ⊤)

def quotientReturn (v : H ⧸ N.subgroupOf H → Kˣ) (x : A ⧸ N) : Kˣ :=
  v ((CoprimeMultiplicitySourceGeometryR2.quotientEquiv N H hNH).symm x)

theorem quotientReturn_mk (v : H ⧸ N.subgroupOf H → Kˣ) (h : H) :
    quotientReturn N H hNH v (QuotientGroup.mk' N (h : A)) =
      v (QuotientGroup.mk' (N.subgroupOf H) h) := by
  unfold quotientReturn
  rw [← CoprimeMultiplicitySourceGeometryR2.quotientEquiv_mk N H hNH h,
    MulEquiv.symm_apply_apply]

variable (s : H →* Equiv.Perm Bool)
  (hP : ∀ h, P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then Q else P)
  (hU : ∀ h, U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then W else U)

local notation "Upper" => OriginalParabolicCoefficientUpperR13.upperUnit
  N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
  hWP k hk hUcard hWcard s hP hU
local notation "Global" => globalUnit N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
  hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU
local notation "Cover" => CoprimeMultiplicitySourceGeometryR2.factor N H hNH

theorem globalUnit_return (γ : K ≃+* K)
    (T : CV ≃ₛₗ[RingHomClass.toRingHom γ] CV)
    (hT : ∀ l x, T (Normal l x) = Normal l (T x))
    (v : H ⧸ N.subgroupOf H → Kˣ)
    (hq : ∀ h x, T ((Lower h : Module.End K CV) x) =
      (v (QuotientGroup.mk' (N.subgroupOf H) h) : K) • (Lower h : Module.End K CV) (T x))
    (a : A) (f : Representation.coindV P.subtype RP) :
    coindEquiv γ T P.subtype RP
      (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP γ T hT)
      ((Global a : Module.End K (Representation.coindV P.subtype RP)) f) =
    (quotientReturn N H hNH v (QuotientGroup.mk' N a) : K) •
      (Global a : Module.End K (Representation.coindV P.subtype RP))
        (coindEquiv γ T P.subtype RP
          (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP γ T hT) f) := by
  let n := CommonLift.normalPart N H Cover a
  let z := CommonLift.representative N H Cover (QuotientGroup.mk' N a)
  have hz : QuotientGroup.mk' N (z : A) = QuotientGroup.mk' N a :=
    CommonLift.representative_quotient N H Cover _
  have hv : v (QuotientGroup.mk' (N.subgroupOf H) z) =
      quotientReturn N H hNH v (QuotientGroup.mk' N a) := by
    rw [← hz, quotientReturn_mk]
  change coindEquiv γ T P.subtype RP
      (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP γ T hT)
      (Representation.coind P.subtype RP n ((Upper z : Module.End K _) f)) =
    (quotientReturn N H hNH v (QuotientGroup.mk' N a) : K) •
      Representation.coind P.subtype RP n ((Upper z : Module.End K _)
        (coindEquiv γ T P.subtype RP
          (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP γ T hT) f))
  rw [coindEquiv_right,
    OriginalParabolicCoefficientReturnR13.upperUnit_return N H τ hinv hB P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU
      γ T hT (fun h => v (QuotientGroup.mk' (N.subgroupOf H) h)) hq, hv]
  exact (Representation.coind P.subtype RP n).map_smul _ _

theorem exists_original_return (F : IntermediateField ℚ ℂ)
    (hτ : characterField τ.character ≤ F)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure F σ) :
    ∃ vA : A ⧸ N → Kˣ,
      ∃ T : CV ≃ₛₗ[RingHomClass.toRingHom σ.toRingEquiv] CV,
      ∃ hT : ∀ l x, T (Normal l x) = Normal l (T x),
        vA 1 = 1 ∧
        (∀ h x, T ((Lower h : Module.End K CV) x) =
          (vA (QuotientGroup.mk' N (h : A)) : K) • (Lower h : Module.End K CV) (T x)) ∧
        ∀ a (f : Representation.coindV P.subtype RP),
          coindEquiv σ.toRingEquiv T P.subtype RP
            (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP
              σ.toRingEquiv T hT)
            ((Global a : Module.End K (Representation.coindV P.subtype RP)) f) =
          (vA (QuotientGroup.mk' N a) : K) •
            (Global a : Module.End K (Representation.coindV P.subtype RP))
              (coindEquiv σ.toRingEquiv T P.subtype RP
                (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP
                  σ.toRingEquiv T hT) f) := by
  obtain ⟨v, T, hT, hv, hq, _⟩ :=
    OriginalParabolicCoefficientReturnR13.exists_original_return N H τ hinv hB P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU F hτ σ hσ
  refine ⟨quotientReturn N H hNH v, T, hT, ?_, ?_, ?_⟩
  · simpa only [quotientReturn, map_one] using hv
  · intro h x
    simpa only [quotientReturn_mk] using hq h x
  · intro a f
    exact globalUnit_return N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
      hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU σ.toRingEquiv T hT v hq a f

end Feit.OriginalParabolicCoefficientGlobalReturnR13
