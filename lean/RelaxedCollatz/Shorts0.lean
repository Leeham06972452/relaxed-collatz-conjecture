import RelaxedCollatz.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <|
  RelaxedCollatz.Certificate.Builder.replay `RelaxedCollatz.Certificate.Shorts0 "proofs/Shorts0.bin"
