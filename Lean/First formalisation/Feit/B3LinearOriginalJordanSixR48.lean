import Feit.B3LinearOriginalSixCensusR48
import Feit.B3LinearOriginalJordanSupportR48

/-! The original Jordan packet and the literal six signed ranges have exactly
the same support after restriction. The actual multiplicity dictionary
1,2,1 and a literal restriction-of-induction equivalence are the source
inputs. The six-range support and count are proved by the raw original
shape calculation; no six-character Jordan restriction is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalJordanSixR48
open Representation B3LinearOriginalShapeSourceR48 B3LinearOriginalSixFamilyR48
open B3LinearCrossedOperatorsR46 B3LinearOriginalProjectorR46
open scoped BigOperators Classical

variable {D G VD V : Type} [Group D] [Finite D] [Group G] [Fintype G]
  [AddCommGroup VD] [Module ℂ VD] [FiniteDimensional ℂ VD]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ D VD) (inc : G →* D) (J : Fin 3 → Irr D)
  (hGM : ∀ chi : Irr D, characterInnerProduct (chi : D → ℂ) R.character =
    ∑ i : Fin 3, if J i = chi then (B3LinearOriginalJordanSupportR48.multiplicity i : ℂ) else 0)
  (rho : Representation ℂ G V) (E : Representation.Equiv (R.comp inc) rho)
  (p : Fin 3 → IntertwiningMap rho rho) (hp : ∀ k, IsIdempotentElem (p k))
  (A n Tab : Fin 3 → Type) [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)]
  [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  (q : ℝ) (S : ∀ k, RawShape (A:=A k) (n:=n k) (Tab:=Tab k)
    (p k).range.toRepresentation k (q : ℂ))
  (hshape : ∑ k : Fin 3, p k=1)

include hGM E hshape in
theorem original_jordan_restriction_support :
    {chi : Irr G | ∃ i : Fin 3, Irr.LiesAbove inc chi (J i)}=
      Set.range (character rho p hp A n Tab q S) := by
  ext chi
  change (∃ i : Fin 3, Irr.LiesAbove inc chi (J i)) ↔
    chi ∈ Set.range (character rho p hp A n Tab q S)
  rw [← B3LinearOriginalJordanSupportR48.original_restriction_support R inc J hGM chi]
  rw [Representation.char_iso E]
  exact B3LinearOriginalSixCensusR48.original_constituent_support rho p hp A n Tab q S hshape chi

local instance wholeCommutantRing : Ring (IntertwiningMap rho rho) :=
  fast_instance% { (inferInstance : Semiring (IntertwiningMap rho rho)),
    (inferInstance : AddCommGroup (IntertwiningMap rho rho)) with
    intCast := fun z => z • (1 : IntertwiningMap rho rho),
    intCast_ofNat := natCast_zsmul _, intCast_negSucc := negSucc_zsmul _ }

variable (T1 T2 J0 : (IntertwiningMap rho rho)ˣ)
  (hbraid : T1*T2*T1=T2*T1*T2) (hja : J0*T1=T2*J0) (hjb : J0*T2=T1*J0)
  (hHL : ∀ x : IntertwiningMap rho rho, ∃ u v : Fin 6 → ℂ,
    x=(∑ k, u k • word T1.val T2.val k)+(∑ k, v k • word T1.val T2.val k)*J0.val)
  (hrestrict : ∀ k (x : ↥(p k).range.toSubmodule),
    (((corrected T1 T2 J0).val)^2) (x : V)=
      ((S k).alpha (((S k).correctedUnit : A k)^2) x : V))

include hp hGM E hshape hbraid hja hjb hHL hrestrict in
theorem original_jordan_restriction_count (hq : 1 < q) :
    Nat.card {chi : Irr G | ∃ i : Fin 3, Irr.LiesAbove inc chi (J i)}=6 := by
  have hz (x : IntertwiningMap rho rho) : Commute (((corrected T1 T2 J0).val)^2) x :=
    (B3LinearOriginalSixDistinctR48.original_corrected_central T1 T2 J0 hbraid hja hjb hHL x).pow_left 2
  rw [original_jordan_restriction_support R inc J hGM rho E p hp A n Tab q S hshape]
  exact original_six_character_count rho p hp A n Tab q S
    (((corrected T1 T2 J0).val)^2) hz hrestrict hq

end Feit.B3LinearOriginalJordanSixR48
