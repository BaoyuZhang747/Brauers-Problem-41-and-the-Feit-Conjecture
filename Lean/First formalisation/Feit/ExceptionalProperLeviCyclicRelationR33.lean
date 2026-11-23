import Feit.SkewLeviSignedVirtualProjectiveR9
import Feit.CyclicIrreducibleExtension
import Feit.QuotientCharacterCommonReturnR11
import Feit.CoprimeMultiplicitySourceGeometryR2

/-! The cyclic, faithful original ambient case of the proper-Levi argument.
The same signed cohomological contraction constructs both extensions and the
matched pair. The raw contraction, original invariance and field comparison
are internal attachment obligations, not new cited conclusion-shaped inputs.
The actual exceptional group, Levi, series and outer-action dictionary is
attached separately. No Lang or cohomology theorem is reconstructed here. -/
noncomputable section
namespace Feit.ExceptionalProperLeviCyclicRelationR33
open ClassicalCompactSupportInterfaceR8
open CoprimeMultiplicitySourceGeometryR2

/-- Cyclic invariance and the actual signed cohomological comparison produce
the original lower character and one matched pair on the same ambient group. -/
theorem exists_matched_from_signed_contraction
    {k : Type} [Field k] {p : ℕ} [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
    (X : Geometry k) (ell : CoefficientPrime p)
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    [IsCyclic (A ⧸ N)]
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥)
    (action : OddDualityFiberGeometryR2.Ambient N H →* CategoryTheory.Aut X.obj)
    (s : ℕ) (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hinvLower : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (hfields : chi.field ≤ theta.field)
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action
        (VirtualDiagonalCentralizer.normalProductInclusion N H x)) (theta : _ → ℂ) =
      fun n => (-1 : ℂ)^s * chi n)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N),
      P.alpha = theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm ∧
      P.alpha.field = theta.field := by
  have hC : VirtualDiagonalCentralizer.centralizer N ≤ H := by
    rw [show VirtualDiagonalCentralizer.centralizer N = ⊥ from hcentral]
    exact bot_le
  have hc (c : VirtualDiagonalCentralizer.centralizer N) : (c : A) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← hcentral]
    exact c.property
  have hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer N,
      action (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) = 1 := by
    intro c
    have he : c = 1 := Subtype.ext (hc c)
    rw [he, map_one, map_one]
  letI : IsCyclic (H ⧸ N.subgroupOf H) :=
    isCyclic_of_injective (quotientEquiv N H hcover).toMonoidHom
      (quotientEquiv N H hcover).injective
  obtain ⟨U⟩ := CyclicIrreducibleExtension.nonempty_characterExtensions N chi hinv
  obtain ⟨V⟩ := CyclicIrreducibleExtension.nonempty_characterExtensions
    (N.subgroupOf H) theta hinvLower
  let beta := SkewLeviSignedVirtualR8.signedVirtual C X ell N H hC action hdiag s
  obtain ⟨Z, Y, hZ, hY, _, hreturns⟩ :=
    VirtualCentralizer.extensions_with_common_return_and_normalized_centralizer
      N H hcover hC chi theta ⟨U.val, U.property⟩ ⟨V.val, V.property⟩ hfields beta
      (SkewLeviSignedVirtualR8.signed_field C X ell N H hC action hdiag s hp hInt
        theta.field.toSubfield)
      (SkewLeviSignedVirtualProjectiveR9.product_pairing_one
        C X ell N H hC action hdiag s chi theta hcontract)
      (hBrauer A) (hBrauer H) (hBrauer (VirtualDiagonalCentralizer.Ambient N H))
      (hBrauer _) (hBrauer (A ⧸ N))
  let low := theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm
  have hlow : low.field = theta.field :=
    (theta.realization.pullback_field _ (intersectionEquiv N H).symm.surjective).trans
      theta.realization_field
  let R := ((hBrauer A).realise Z.realization).representation
  let T := ((hBrauer H).realise Y.realization).representation
  have hR : ∀ n : N, (R.character (n : A) : ℂ) = chi.realization.character n := by
    intro n
    exact (((hBrauer A).realise Z.realization).affords n.val).trans
      ((congrFun Z.realization_character n.val).trans
        ((hZ n).trans (congrFun chi.realization_character n).symm))
  have hT : ∀ m : (N ⊓ H : Subgroup A),
      (T.character ⟨m.val, m.property.2⟩ : ℂ) = low.character m := by
    intro m
    have hy := hY ((intersectionEquiv N H).symm m)
    change Y ⟨m.val, m.property.2⟩ = theta ((intersectionEquiv N H).symm m) at hy
    exact (((hBrauer H).realise Y.realization).affords _).trans
      ((congrFun Y.realization_character _).trans
        (hy.trans (congrFun theta.realization_character _).symm))
  let geo := geometry N H hcover hC hproper
  let P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N) :=
    cyclotomicMatchedPairOfRepresentations N H chi.realization low geo R T hR hT
      (1 : Subgroup.centralizer (N : Set A) →* cyclotomicClosureˣ)
      (by intro c v; rw [hc c, map_one]; simp)
      (by
        intro c v
        have he : (⟨c.val, geo.centralizer_le c.property⟩ : H) = 1 := Subtype.ext (hc c)
        rw [he, map_one]
        simp)
      (by
        intro tau hfix
        have ht : FixesFieldInCyclotomicClosure theta.field tau := by
          rwa [hlow] at hfix
        obtain ⟨a, hZa, hYa⟩ := hreturns tau ht
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          N H Z Y (hBrauer A) (hBrauer H) tau a hZa hYa
        exact ⟨Q⟩)
  exact ⟨P, rfl, hlow⟩

end Feit.ExceptionalProperLeviCyclicRelationR33
