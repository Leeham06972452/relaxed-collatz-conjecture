import RelaxedCollatz.Builder

set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <|
  RelaxedCollatz.Certificate.Builder.replay `RelaxedCollatz.Certificate.Bands "proofs/Bands.bin"
