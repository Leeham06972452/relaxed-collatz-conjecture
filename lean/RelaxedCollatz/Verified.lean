import RelaxedCollatz.Data

namespace RelaxedCollatz.Certificate

/-- The sole computational proof. All use of the certificate flows through
this closed Boolean statement. -/
theorem verified : verify windows rules = true := by
  native_decide

end RelaxedCollatz.Certificate
