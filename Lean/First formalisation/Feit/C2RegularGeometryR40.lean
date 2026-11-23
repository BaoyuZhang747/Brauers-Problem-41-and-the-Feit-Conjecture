import Feit.C2RegularLowerCarrierR40
import Feit.OuterSemidirectCentralizerR38
import Feit.MatchedPairs
import Mathlib.Algebra.Group.Subgroup.Finite

/-! The SAME lower carrier has the required matched-pair geometry.
Its properness follows from the original group-order inequality; its
centralizer follows from the actual outer field action. -/
noncomputable section
namespace Feit.C2RegularGeometryR40

/-- The constructed central/trace line and lower group retain their geometry. -/
theorem exists_lower_geometry {N Q : Type*} [Group N] [Group Q]
    (U : Subgroup N) (rho : OrdinaryIrreducibleCharacter N)
    (hZ : Nat.card (Subgroup.center N) = 2) (hU : Odd (Nat.card U))
    (lambda : U →* ℂˣ) (phi : Q →* MulAut N)
    (hUstable : ∀ q : Q, ∀ u : U, phi q (u : N) ∈ U)
    (hZfixed : ∀ q : Q, ∀ z : Subgroup.center N, phi q (z : N) = (z : N))
    (hline : ∀ q : Q, ∀ u : U,
      lambda ⟨phi q (u : N), hUstable q u⟩ = lambda u)
    (houter : ∀ q, phi q ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hcard : 2 * Nat.card U < Nat.card N) :
    ∃ H : Subgroup (N ⋊[phi] Q), ∃ Y : H →* ℂˣ,
      MatchedPairGeometry (SemidirectProduct.inl : N →* N ⋊[phi] Q).range H ∧
      H.comap SemidirectProduct.inl = Subgroup.center N ⊔ U ∧
      (∀ a : N ⋊[phi] Q, a ∈ H ↔ a.left ∈ Subgroup.center N ⊔ U) ∧
      characterField (fun h => (Y h : ℂ)) =
        characterField (fun u => (lambda u : ℂ)) ∧
      (∀ z : Subgroup.center N, ∀ u : U, ∀ q : Q,
        ∃ h : H, (h : N ⋊[phi] Q) =
          SemidirectProduct.inl ((z : N) * (u : N)) * SemidirectProduct.inr q ∧
          Y h = rho.centralCharacter z * lambda u) := by
  classical
  let M : Subgroup N := Subgroup.center N ⊔ U
  let T : Subgroup (N ⋊[phi] Q) := SemidirectProduct.inl.range
  obtain ⟨H, Y, hcomap, hmem, hcover, _, hfield, hvalue⟩ :=
    C2RegularLowerCarrierR40.exists_lower_carrier U rho hZ hU lambda phi
      hUstable hZfixed hline
  obtain ⟨e, _, _, _, _⟩ :=
    C2RegularCentralLineR40.exists_central_line U rho hZ hU lambda
  have hcardM : Nat.card M = 2 * Nat.card U := by
    calc
      Nat.card M = Nat.card (Subgroup.center N × U) := (Nat.card_congr e.toEquiv).symm
      _ = 2 * Nat.card U := by rw [Nat.card_prod, hZ]
  have hM : M ≠ ⊤ := by
    intro heq
    rw [heq, Subgroup.card_top] at hcardM
    exact (ne_of_lt hcard) hcardM.symm
  have hT : T.Normal := by
    dsimp [T]
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hcentral : Subgroup.centralizer (T : Set (N ⋊[phi] Q)) ≤ H := by
    rw [show T = (SemidirectProduct.inl : N →* N ⋊[phi] Q).range from rfl,
      OuterSemidirectCentralizerR38.centralizer_normal phi houter]
    rintro _ ⟨z, hz, rfl⟩
    apply (hmem _).mpr
    exact (show Subgroup.center N ≤ Subgroup.center N ⊔ U from le_sup_left) hz
  have hlower : T ⊓ H < T := by
    refine lt_iff_le_and_ne.mpr ⟨inf_le_left, ?_⟩
    intro heq
    apply hM
    apply top_unique
    intro n _
    have hn : (SemidirectProduct.inl n : N ⋊[phi] Q) ∈ T ⊓ H := by
      rw [heq]
      exact ⟨n, rfl⟩
    change n ∈ Subgroup.center N ⊔ U
    rw [← hcomap]
    exact hn.2
  refine ⟨H, Y, ⟨hT, hcentral, ?_, hlower⟩, hcomap, hmem, hfield, hvalue⟩
  intro a
  obtain ⟨n, h, hn⟩ := hcover a
  exact ⟨⟨SemidirectProduct.inl n, ⟨n, rfl⟩⟩, h, hn⟩

end Feit.C2RegularGeometryR40
