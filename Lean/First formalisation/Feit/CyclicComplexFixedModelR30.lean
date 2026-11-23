import Feit.CyclicComplexCharacterReturnR20

/-! Package the already constructed scalar extension on an abstract module.
The chosen comparison and the exact extension expression are retained. All
coefficient fixedness follows from the identity return over the model field. -/
noncomputable section
namespace Feit.CyclicComplexFixedModelR30
open CyclicAutomorphismAmbient CyclicComplexConstituentExtensionR20

variable {K G V W : Type*} [Field K] [Algebra K ℂ] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]

/-- The SAME model and comparison give one extension before all coefficients. -/
theorem exists_extension
    (phi : MulAut G) (Rk : Representation K (Ambient phi) V)
    (tau : Representation K G V) (eta : Representation ℂ G W)
    (t : Representation.Equiv eta (IntegralReduction.baseChange (k := ℂ) tau))
    [Representation.IsIrreducible eta]
    (hrest : ∀ g, Rk (SemidirectProduct.inl g) = tau g)
    (F : Set ℂ) (hF : ∀ c : K, algebraMap K ℂ c ∈ F) :
    ∃ R : Representation ℂ (Ambient phi) W,
      R = extension phi Rk tau eta t ∧
      Representation.IsIrreducible R ∧
      (∀ g, R (SemidirectProduct.inl g) = eta g) ∧
      ∀ (s : ℂ ≃+* ℂ), (∀ z : ℂ, z ∈ F → s z = z) →
        ∀ a, s (R.character a) = R.character a := by
  refine ⟨extension phi Rk tau eta t, rfl,
    extension_irreducible phi Rk tau eta t hrest,
    extension_inl phi Rk tau eta t hrest, ?_⟩
  intro s hs a
  have hcompat : ∀ c : K, s (algebraMap K ℂ c) =
      algebraMap K ℂ ((RingEquiv.refl K) c) := by
    intro c
    exact hs _ (hF c)
  have hreturn : ∀ b x,
      (LinearEquiv.refl K V) (Rk b x) =
        (1 : K) • Rk b ((LinearEquiv.refl K V) x) := by
    intro b x
    exact (one_smul K (Rk b x)).symm
  simpa only [map_one, one_mul] using
    CyclicComplexCharacterReturnR20.extension_character_return
      phi Rk tau eta t (RingEquiv.refl K) s hcompat
      (LinearEquiv.refl K V) (fun _ => 1) hreturn a

end Feit.CyclicComplexFixedModelR30
