# Lean proofs

Lean 4 proofs of every theorem and table in [the paper](../paper/insider.pdf). [FORMALIZATION.md](../FORMALIZATION.md) matches each statement to its Lean theorem, says what is not covered and explains how to run the checks.

- `Insider.lean` imports every proof file.
- `AxiomCheck.lean` prints the axioms behind each of the 121 headline theorems.
- `ProofAudit.lean` audits the axioms of every declaration in the project.
- [`PROOF_NOTES.md`](PROOF_NOTES.md) describes the arguments that differ from the paper.
- `tools/` holds the two scripts that turn the certificates into Lean files.
