import Feit.E8CubicReturnAmbientPairR54
import Feit.G2OriginalSelectedAmbientR31
import Feit.CyclotomicMatchedRealization

/-! Attach the actual cubic ambient pair to the original character's full
stabilizer. The original field-recognition input selects its stabilizing power;
the existing selected-action theorem derives the exact transported action
image. No desired full image or matched result is a premise. Original cubic
extension/factorization/geometry obligations remain explicit and internal. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicSelectedSourceR54
open CyclicNormCarrier CyclicNormExtensionReturns CyclotomicKummerCocycle
  E8CubicOriginalLeastConductorR51 E8CubicReturnAmbientPairR54

variable {S G H : Type} [Group S] [Fintype S] [Group G] [Group H]
  (field : MulAut S) (f0 : ℕ)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition field f0) (chi : Irr S)
local notation "phi" => field ^ (orderOf field /
  Nat.card (CyclicCharacterStabilizerR12.stabilizer field chi))
local notation "A" => CyclicAutomorphismAmbient.Ambient phi
local notation "N" => CyclicAutomorphismAmbient.normal phi

/- The same selected ambient and lower carrier now realise the original
chi with its complete stabilizer, preserving the cubic lower field. -/
include recognition in
theorem exists_selected_cubic_full_stabilizer
    (X : CharacterExtensions N (normalCharacter phi chi))
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (htheta : (normalCharacter phi chi).field ≤ K)
    (L : Subgroup A) (h : A) (hLN : L ≤ N)
    (hc : h ∈ Subgroup.centralizer (L : Set A))
    (f : ℕ) (hperiod : period N h = f)
    (hq : QuotientGroup.mk' N h = CyclicAutomorphismAmbient.generator phi)
    (e : G × H ≃* L) (g : G) (y : H)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hy : ∀ x, x ∈ Subgroup.zpowers y)
    (m : ℕ) (hm : 0 < m) (hgo : orderOf g = 3) (hyo : orderOf y = m)
    (hpower : h ^ f = (e (g, 1) : A))
    (xi zeta : ℂˣ) (hxi : IsPrimitiveRoot (xi : ℂ) 3)
    (hzeta : IsPrimitiveRoot (zeta : ℂ) m)
    (alpha : cyclotomicClosureˣ)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = xi)
    (hLower : cyclotomicField (Nat.lcm 3 m) ≤ cyclotomicClosure)
    (hKL : K ≤ cyclotomicField (Nat.lcm 3 m))
    (hB : BrauerRealisationInput A)
    (hC : Subgroup.centralizer (N : Set A) = ⊥) (hproper : L < N)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hfactor : ∀ delta,
      E8CubicOriginalPhaseR51.scalarReturn N (normalCharacter phi chi) X K hK htheta hB h delta =
        ratio alpha delta.val * b delta)
    (hmod : RootModulus K hK b m) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization
        (CyclicAutomorphismAmbient.characterStabilizer chi),
      Q.ambient = A ∧ HEq Q.normal N ∧ HEq Q.lower (carrier L h) ∧
      Q.pair.alpha.field = cyclotomicField (Nat.lcm 3 m) ∧
      Q.pair.lowerDimension = 1 := by
  obtain ⟨mu, P, hmu, hgvalue, hyvalue, hfield, hdim, hupper, hlower⟩ :=
    E8CubicReturnAmbientPairR54.exists_original_cubic_pair phi chi X K hK htheta
      L h hLN hc f hperiod hq e g y hg hy m hm hgo hyo hpower xi zeta hxi hzeta
      alpha halpha hLower hKL hB hC hproper b hfactor hmod
  let Q := P.realizationOfUpperTrace chi.realization
    (CyclicAutomorphismAmbient.characterStabilizer chi)
    (CyclicAutomorphismAmbient.normalEquiv phi).symm
    (fun n => P.upper_affords n)
    (G2OriginalSelectedAmbientR31.selected_action_image field f0 recognition chi)
  exact ⟨Q, rfl, HEq.rfl, HEq.rfl, hfield, hdim⟩

end Feit.E8CubicSelectedSourceR54
