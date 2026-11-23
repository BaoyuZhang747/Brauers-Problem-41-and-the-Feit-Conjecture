import Feit.G2SplitJordanRationalityR31
import Feit.G2OriginalIsolatedNonsplitR30

/-! The original split cubic rationality attachment.
The dual standard longest lift is fixed by the ordinary pinned Frobenius.
Its action on the SAME dual split torus constructs the rational inverter;
no rational conjugator, fixed partition, or G2 rationality is supplied.
The source application identifies T0 and n with that actual dual pinning. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalSplitRationalityR31
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 LangFixedTransporterR3
open G2OriginalIsolatedNonsplitR30 G2SplitJordanRationalityR31

theorem original_rationality
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) f)]
    (hp3 : p ≠ 3) (hq : 3 ≤ p ^ f) (hqmod : p ^ f % 3 = 1)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    [Finite (fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))]
    (s : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (hs : orderOf s = 3)
    (J : Source (T := fixed (pointEnd L sigma) f) s (p ^ f))
    (T0 : Subgroup (base L ⟶ Gdual.X))
    (hsT0 : (s : base L ⟶ Gdual.X) ∈ T0)
    (n : base L ⟶ Gdual.X) (hpin : pointEnd L sigmaDual n = n)
    (hn : ∀ t : T0, n * (t : base L ⟶ Gdual.X) * n⁻¹ = (t : base L ⟶ Gdual.X)⁻¹)
    (chi : Irr (fixed (pointEnd L sigma) f))
    (hchi : ∃ i : Fin 3, J.character i = chi) :
    chi.field = ⊥ ∧ ∀ g, ∃ c : ℚ, chi g = (c : ℂ) := by
  let psi := dualPointFrobenius L Gdual sigmaDual hdual
  have hfix : psi n = n := hpin
  have hfixpow : ∀ k : ℕ, (psi ^ k) n = n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      change (psi ^ k) (psi n) = n
      rw [hfix, ih]
  let v : fixedSubgroup (psi ^ f) := ⟨n, hfixpow f⟩
  have hv : v * s * v⁻¹ = s⁻¹ := by
    apply Subtype.ext
    change n * (s : base L ⟶ Gdual.X) * n⁻¹ = (s : base L ⟶ Gdual.X)⁻¹
    exact hn ⟨s, hsT0⟩
  have hq2 : 2 ≤ p ^ f := by omega
  obtain ⟨i, hi⟩ := hchi
  constructor
  · rw [← hi]
    exact le_antisymm (field_le_bot s hs (p ^ f) hq2 J v hv i) bot_le
  · intro g
    rw [← hi]
    exact character_rational s hs (p ^ f) hq2 J v hv i g

end Feit.G2OriginalSplitRationalityR31
