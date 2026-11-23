import Feit.FullProjectiveCentralizerR6

/-! Actual scalar-compatible matrix homomorphisms transport the full
projective centralizer. Equivalences give an iff when the scalar map is
also an actual equivalence. These are group calculations, with no source,
fixed-point, rationality or classification premise. -/

namespace Feit.FullProjectiveCentralizerTransportR6
open Matrix FullProjectiveCentralizerR6
variable {K L I J : Type*} [Field K] [Field L]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem map_mem (f : GeneralLinearGroup I K →* GeneralLinearGroup J L)
    (c : Kˣ →* Lˣ) (hscalar : ∀ z, f (GeneralLinearGroup.scalar I z) = GeneralLinearGroup.scalar J (c z))
    (s g : GeneralLinearGroup I K) (hg : g ∈ fullCentralizer K I s) :
    f g ∈ fullCentralizer L J (f s) := by
  obtain ⟨z, hz⟩ := (mem_fullCentralizer_iff K I s g).mp hg
  apply (mem_fullCentralizer_iff L J (f s) (f g)).mpr
  refine ⟨c z, ?_⟩
  have he := congrArg f hz
  simpa only [map_mul, hscalar] using he

theorem equiv_mem (f : GeneralLinearGroup I K ≃* GeneralLinearGroup J L)
    (c : Kˣ ≃* Lˣ) (hscalar : ∀ z, f (GeneralLinearGroup.scalar I z) = GeneralLinearGroup.scalar J (c z))
    (s g : GeneralLinearGroup I K) :
    f g ∈ fullCentralizer L J (f s) ↔ g ∈ fullCentralizer K I s := by
  constructor
  · intro hg
    obtain ⟨z, hz⟩ := (mem_fullCentralizer_iff L J (f s) (f g)).mp hg
    apply (mem_fullCentralizer_iff K I s g).mpr
    refine ⟨c.symm z, ?_⟩
    apply f.injective
    rw [map_mul, map_mul, map_mul, hscalar, MulEquiv.apply_symm_apply]
    exact hz
  · exact map_mem f.toMonoidHom c.toMonoidHom hscalar s g

end Feit.FullProjectiveCentralizerTransportR6
