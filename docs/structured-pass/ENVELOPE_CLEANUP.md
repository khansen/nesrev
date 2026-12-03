# Cleanup outside a frozen edit envelope

A frozen editing envelope may contain an external RAM access while excluding
adjacent hardware operands, masks, labels or comments. Mandatory same-pass
cleanup must have the same disposition for the implementer and reviewer.

Before pricing, use `scripts/structured_envelope_task.py` to replace the shared
task's blanket scope-stop clause with the cleanup exception. The exception
requires one typed `closeout.deferrals` row per excluded family, with
`kind=static`, its record IDs in `subject`, and the required cleanup and future
scope in `revisit_condition`. It uses the existing 64-row limit. Those records
stay unchanged; their deferred cleanup is neither a stop condition nor a review
finding. Cleanup inside the envelope remains required. New essential evidence
or semantic edits outside it still need a scope decision.

This covers hardware-register aliases and masks, neighbouring bits of packed
flags, localization and stale-comment sweeps. It does not relax semantic proof,
parity, path boundaries, the edit envelope or any capacity rule.

Preparation must inspect the complete assembled implementer and reviewer
prompts with `structured_envelope_task.verify`, then price both delivered
prompts. Retain the excluded-neighbour record inventory in the packet, derived
from the assembler model. An inventory identifies the known scope boundaries;
it does not assign semantic names or prove that a particular cleanup is safe.
Keep one family per deferral rather than one row per instruction.

The policy is preparation text. It does not mutate accepted checkpoints,
rebind their source or fact identities, or grant another invocation. Reusing
an admitted investigation transition requires a separately reviewed resume
path and a new manifest-bound live grant.
