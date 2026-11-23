import Feit.F4RationalNormalizedPieceR31
import Feit.CuspidalSignedVirtualBridgeR29
import Feit.CyclotomicVirtualTraceComparisonInputR29
import Feit.LocalCyclotomicRestrictionR29

/-! The fixed one-eigenvalue graded family on the literal two-part preimage.
Its geometric realization and signed trace coefficient remain independent
source obligations. Normalization, virtual returns, invariance and the single
extension are deductions. Arbitrary nonzero signed degree is retained. -/
noncomputable section
open scoped TensorProduct BigOperators
namespace Feit.F4RationalGradedFamilyR31
open CyclicQuotientActionExtension F4RationalGradedPullbackR31
open LocalCyclotomicRestrictionR29 (localRestriction localRestriction_commutes)

variable {A B K : Type*} [Group A] [Finite A] [Field K]
  (N : Subgroup A) [N.Normal] (a : A) (m : ℕ)
  (D : Geometry (B := B) (conjugationAction N a) m) (mu : Kˣ) (thetaK : N → K)

/-- Coordinates of the SAME finite graded filtration, fixed before beta or sigma. -/
structure Data where
  count : ℕ
  degree : Fin count → ℕ
  dimension : Fin count → ℕ
  multiplicity : Fin count → ℕ
  pullback : ∀ i, (admissible D)ᵐᵒᵖ →* Module.End K (Fin (dimension i) → K)
  scalarF : ∀ i, pullback i (MulOpposite.op (admissibleFrobenius D)) =
    (ModularCyclicExtension.scalarUnit mu).val
  isotypicTrace : ∀ i n, (normal D (pullback i)).character n =
    (multiplicity i : K) * thetaK n

variable (F : Data N a m D mu thetaK)
  {Ω : Type*} [Field Ω] [Algebra K Ω]
  (hm : 0 < m) (horder : orderOf (QuotientGroup.mk' N a) = m)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' N a) = ⊤) (ha : a ^ m = 1)
  (beta : Ωˣ) (hbeta : beta ^ m = Units.map (algebraMap K Ω).toMonoidHom mu)

def representation (i : Fin F.count) :
    Representation Ω A (Ω ⊗[K] (Fin (F.dimension i) → K)) :=
  F4RationalNormalizedPieceR31.representation N a m hm horder hgen ha
    D (F.pullback i) mu (F.scalarF i) beta hbeta

theorem character_subgroup (i : Fin F.count) (n : N) :
    (representation N a m D mu thetaK F hm horder hgen ha beta hbeta i).character (n : A) =
      (F.multiplicity i : Ω) * algebraMap K Ω (thetaK n) := by
  rw [representation, F4RationalNormalizedPieceR31.character_subgroup,
    F.isotypicTrace, map_mul, map_natCast]

theorem character_return (i : Fin F.count) (sigma : Ω ≃ₐ[K] Ω)
    (nu : A ⧸ N →* Ωˣ)
    (hnu : (nu (QuotientGroup.mk' N a) : Ω) = sigma (beta : Ω) / (beta : Ω))
    (g : A) :
    sigma ((representation N a m D mu thetaK F hm horder hgen ha beta hbeta i).character g) =
      (nu (QuotientGroup.mk' N g) : Ω) *
        (representation N a m D mu thetaK F hm horder hgen ha beta hbeta i).character g :=
  F4RationalNormalizedPieceR31.character_return N a m hm horder hgen ha
    D (F.pullback i) mu (F.scalarF i) beta hbeta sigma nu hnu g

variable [CharZero Ω] (j : cyclotomicClosure →ₐ[ℚ] Ω)

/-- The comparison family is selected once, before every coefficient response. -/
theorem exists_virtual_family
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input A Ω j) :
    ∃ V : Fin F.count → VirtualCharacter A, ∀ i g,
      j (VirtualCharacter.closureCharacter (V i) g) =
        (representation N a m D mu thetaK F hm horder hgen ha beta hbeta i).character g := by
  classical
  have each (i : Fin F.count) : ∃ V : VirtualCharacter A, ∀ g,
      j (VirtualCharacter.closureCharacter V g) =
        (representation N a m D mu thetaK F hm horder hgen ha beta hbeta i).character g := by
    let R := representation N a m D mu thetaK F hm horder hgen ha beta hbeta i
    let e := (Module.finBasis Ω (Ω ⊗[K] (Fin (F.dimension i) → K))).equivFun
    let Rc := e.conjRingEquiv.toMonoidHom.comp R
    obtain ⟨V, hV⟩ := hcompare.2 _ Rc
    refine ⟨V, fun g => (hV g).trans ?_⟩
    change LinearMap.trace Ω _ (e.conj (R g)) = LinearMap.trace Ω _ (R g)
    exact LinearMap.trace_conj' (R g) e
  exact Classical.axiomOfChoice each

variable [Algebra ℚ K] [IsScalarTower ℚ K Ω]

include hm horder hgen ha hbeta in
/-- The degree may be3 on the actual two-power quotient; it is never tested
against the full exceptional quotient unless that is the actual group A/N. -/
theorem exists_extension
    (theta : Irr N) (htheta : ∀ n, algebraMap K Ω (thetaK n) = j (theta.closureValue n))
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input A Ω j)
    (d : ℤ) (hd : ∑ i, (-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ) = d)
    (hd0 : d ≠ 0) (hcoprime : d.natAbs.Coprime (Nat.card (A ⧸ N)))
    (ell : (localRestriction (Kv := K) j).range → A ⧸ N →* cyclotomicClosureˣ)
    (hell : ∀ tau : (localRestriction (Kv := K) j).range, ∀ sigma : Ω ≃ₐ[K] Ω,
      localRestriction j sigma = tau.val →
      j (ell tau (QuotientGroup.mk' N a) : cyclotomicClosure) =
        sigma (beta : Ω) / (beta : Ω)) :
    ∃ X : CharacterExtensions N theta, ∀ sigma : Ω ≃ₐ[K] Ω,
      Irr.galoisConjugate hA (localRestriction j sigma) X.val =
        X.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine
          (ell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩)).comp (QuotientGroup.mk' N)) := by
  classical
  letI : IsCyclic (A ⧸ N) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, hgen⟩
  let R := representation N a m D mu thetaK F hm horder hgen ha beta hbeta
  obtain ⟨V, hV⟩ := exists_virtual_family N a m D mu thetaK F hm horder hgen ha
    beta hbeta j hcompare
  let eps : Fin F.count → ℤ := fun i => (-1) ^ F.degree i
  let traces := fun i g => (R i).character g
  let total := CuspidalSignedVirtualBridgeR29.signedSum eps V
  have hres : ∀ n : N, VirtualCharacter.character total n = (d : ℂ) * theta n := by
    intro n
    have h := CuspidalSignedVirtualBridgeR29.restriction j eps V traces hV N theta
      F.multiplicity (fun i n => by
        change (R i).character (n : A) = _
        rw [character_subgroup, htheta, map_mul, map_natCast]) n
    simpa only [eps, hd] using h
  have hdnonzero : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hinv (g : A) (n : N) : theta (conjugationAction N g n) = theta n := by
    apply mul_left_cancel₀ hdnonzero
    rw [← hres, ← hres]
    simp only [conjugationAction_apply_coe, VirtualCharacter.character, Irr.apply_conj]
  have hfixed (sigma : Ω ≃ₐ[K] Ω) :
      Irr.galoisConjugate hN (localRestriction j sigma) theta = theta := by
    have hf (n : N) : localRestriction j sigma (theta.closureValue n) = theta.closureValue n := by
      apply j.injective
      calc
        j (localRestriction j sigma (theta.closureValue n)) = sigma (j (theta.closureValue n)) :=
          localRestriction_commutes j sigma _
        _ = sigma (algebraMap K Ω (thetaK n)) := congrArg sigma (htheta n).symm
        _ = algebraMap K Ω (thetaK n) := sigma.commutes _
        _ = j (theta.closureValue n) := htheta n
    ext n
    simpa only [Irr.galoisConjugate_apply, hf, Irr.closureValue_coe]
  let Gamma := (localRestriction (Kv := K) j).range
  let t : Gamma → A ⧸ N →* ℂˣ := fun tau => CuspidalSignedVirtualBridgeR29.complexLine (ell tau)
  have hfixGamma : ∀ tau : Gamma, Irr.galoisConjugate hN tau.val theta = theta := by
    intro tau
    obtain ⟨sigma, hsigma⟩ := tau.property
    rw [← hsigma]
    exact hfixed sigma
  have hreturn : ∀ tau : Gamma, VirtualCharacter.galois hA tau.val total =
      VirtualCharacter.twist total ((t tau).comp (QuotientGroup.mk' N)) := by
    intro tau
    obtain ⟨sigma, hsigma⟩ := tau.property
    apply CuspidalSignedVirtualBridgeR29.galois_return j eps V traces hV hA
      sigma.toRingEquiv tau.val
      (fun z => (localRestriction_commutes j sigma z).symm.trans
        (congrArg (fun s => j (s z)) hsigma)) ((ell tau).comp (QuotientGroup.mk' N))
    intro i g
    let nu : A ⧸ N →* Ωˣ := (Units.map j.toMonoidHom).comp (ell tau)
    have hnu : (nu (QuotientGroup.mk' N a) : Ω) = sigma (beta : Ω) / (beta : Ω) :=
      hell tau sigma hsigma
    exact character_return N a m D mu thetaK F hm horder hgen ha beta hbeta i sigma nu hnu g
  obtain ⟨X, hX⟩ := CyclicCoprimeVirtualExtensionR11.exists_extension N theta hA hN hQ
    hinv Gamma hfixGamma total d hres hcoprime t hreturn
  exact ⟨X, fun sigma => hX ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩⟩

end Feit.F4RationalGradedFamilyR31
