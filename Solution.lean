module
public import proofs.SharedResourceDynamics.ClassicalPermanence
public import proofs.SharedResourceDynamics.CounterexampleDynamics
public import proofs.SharedResourceDynamics.EntropyConvergence
public import proofs.SharedResourceDynamics.HomogeneousStability
public import proofs.SharedResourceDynamics.SubmissionAlgebra
public import proofs.SharedResourceDynamics.TransportedBalancedStability
public import proofs.SharedResourceDynamics.TransportedClassicalPermanence

@[expose] public section

/-! Full-scope private source entrypoint. The imported modules supply all
eleven SharedResourceSubmission endpoints with their ordinary definitions.
The independent Challenge is never imported into the proof environment.

Verification status is recorded in the source-bound receipts. The
independent Challenge is a statement carrier and supplies no proof authority.
-/
