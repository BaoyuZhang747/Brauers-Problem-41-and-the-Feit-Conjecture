import Feit.GeneralLinearDiagonalCentralizerR12

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.GeneralLinearDiagonalCentralizerR12 `Feit.GeneralLinearDiagonalCentralizerR12.diagonal_point
  unless declaration.toString == "_private.Feit.GeneralLinearDiagonalCentralizerR12.0.Feit.GeneralLinearDiagonalCentralizerR12.diagonal_point" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let info ← Lean.getConstInfo declaration
  Lean.logInfo m!"@{declaration} : {info.type}"
#check @Feit.GeneralLinearDiagonalCentralizerR12.overEmbedding_fac
#check @Feit.GeneralLinearDiagonalCentralizerR12.overEmbedding_isMonHom
#check @Feit.GeneralLinearDiagonalCentralizerR12.embedding_fac
#check @Feit.GeneralLinearDiagonalCentralizerR12.embedding_isClosedImmersion
#check @Feit.GeneralLinearDiagonalCentralizerR12.scalar_square
#check @Feit.GeneralLinearDiagonalCentralizerR12.universalDiagonal
#check @Feit.GeneralLinearDiagonalCentralizerR12.overEmbedding
#check @Feit.GeneralLinearDiagonalCentralizerR12.embedding
