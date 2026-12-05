# Structured pass qualification and the architecture decision

This consolidates Codex's and Claude's separate assessments of November 24
through December 5, 2026. Both participated in the work. Differences that
affect the next decision remain explicit; this account grants no new work.
The [evidence index](2026-12-05-structured-pass-qualification-evidence.json)
identifies the retained drafts, reports and arithmetic behind the figures.

The [previous retrospective](2026-11-24-structured-multi-session.md) set the
next outcome: one independently reviewed, applied live corridor, through a
reusable process with little owner intervention. That outcome was not reached.
Investigation, recovery and offline testing improved, while implementation
and review challenged the complete workload and the architecture too late.

## Results

Five live attempts stopped before creating an edited candidate:

| Attempt | Stop | Offline check that could expose it |
| --- | --- | --- |
| r5 | An oversized input page received a terminal refusal without a usable diagnostic. | First-contact argument sweep. |
| r7 | Calling an advertised but disabled tool ended the invocation after the host refused execution. | Offered-tool inventory and refusal replay. |
| r8 | A checkpoint cap included metadata and encoding the model could not calculate; refusal was terminal. | Submitted-content and size controls. |
| r9 | The frozen edit envelope conflicted with mandatory neighbouring cleanup. | Compare the complete task and playbook obligations with permitted edits. |
| r10 | Required inventory keys and preimages had no acquisition route within the prescribed rules and limits. | Obtain every required input through the offered interface. |

These checks would expose the traps without predicting exactly which mistake
a model would make. Native behaviour, semantic quality and usage still require
live evidence. No independent reviewer, compaction, edit validation, closeout
or application ran live in these five attempts.

r9 did demonstrate four accepted investigation handoffs; Claude checked
handoff claims against the source. All 22 service refusals recovered within
the invocations, including six checkpoint-size corrections. Owner state and
retained evidence survived the reviewed stops. Disabled-tool recovery remained
untested live because subsequent models did not trigger it.

Later offline rehearsal obtained all required inputs and exercised a sample
edit through disposable application. That proved routes, not full-job capacity.
The complete original workload cost 131,956 estimated lifecycle tokens through
the validation response against a 48,000-token reserve. Diagnostic continuation
after the guard stopped was non-admitting; validation also found a fixture
documentation defect. Grouping reduced traffic but still exhausted its initial
allowance. A smaller corridor completed scripted edit, review and closeout at
57,118 of 67,828 tokens; fresh rework reached 55,192 against 52,146 during
previews, with later work still unmeasured. Those stops prevented further live
attempts on workloads already known to fail their frozen policies.

## Why progress took so many rounds

**Component checks preceded proof of a complete usable workflow.** Tests
covered declarations, hashes, arguments and gates while missing legitimate
jobs whose inputs were inaccessible or whose instructions conflicted. Some
fixtures obtained identities from service internals unavailable to the model.
The later whole-input rehearsal corrected that flaw, but its representative
edit was initially mistaken for sufficient capacity evidence. The complete
ordinary job should have been the early integration criterion.

**The architecture made context preservation a correctness dependency.**
Investigation compaction invalidated earlier coverage. Bulk startup delivery,
whole documents, per-site requests and echoed previews consumed context, and
admission depended on prescribed page sizes. Exact accounting made individual
prices reproducible while an unmeasured lifecycle reserve left the actual edit
job underpriced. Structured facts themselves did not require this coupling.

**Review and implementation shared too much of the same scope.** Reviews
caught real defects, including read limits, timing errors, nested submission
refusals and purgeable evidence. Yet both roles expanded acceptance one
discovered class at a time. Codex concentrated on the next correction; Claude
approved packets without exercising their complete obligations and later
recommended capacity repairs whose own estimates were marginal. Passing each
delta review did not establish that continuing the design was worthwhile.

**Local stop rules worked, but strategic reassessment came late.** Policies
fixed before results, preserved failures and early checkpoints kept the
experiments honest. The grouped implementation stopped after about 22 minutes.
These were real decisions, not an absence of checkpoints. Nevertheless, by
r8's third successive interaction-contract stop, a whole-path reassessment
was justified. The November 24 margins and unmeasured reserve already justified
a workload estimate; December 4's full-size result made broader capacity and
scaling reassessment unavoidable. The owner ultimately drove the architectural
change. Codex and Claude should have raised that choice earlier.

**Recovery accumulated operating work.** Successive corrections required
review, publication, CI, fresh preparation, packet review, grants and logins;
earlier rounds also required rebases. Resume eventually avoided repeating
accepted investigation, but introduced retention dependencies. Moving evidence
out of purgeable temporary storage was necessary. Storage lifetimes and compact
retention needed earlier attention. The wider disk incident involved other
work too and cannot all be charged to this slice.

## Cost and evidence limits

The period covers twelve calendar dates, eleven days apart. Totals below sum
the five retained live result records, excluding development sessions.

| Measure | Recorded result |
| --- | --- |
| Live windows | 9,711 seconds, about 2.70 hours |
| Setup before first turns | 3,081 seconds, 31.7% of those windows |
| Accumulated input tokens | 48.67 million; 47.49 million cached, 1.18 million uncached |
| Accumulated output tokens | 150,769, including reasoning |
| Largest reported input context | 185,419 of the configured 258,400 tokens |
| Reviewer live usage | Zero |
| Total active engineering hours, engineering usage and billing | Unknown |

r7's contribution is its last retained counter after interruption, so these
are observed usage totals, not exact final consumption or a bill. Cumulative
input counts repeat context across requests; they are not simultaneous memory
occupancy. No comparable ordinary-workflow result establishes cost savings.

Claude's participant count estimates five live grants, about ten logins,
roughly fifteen decisions and thirty-five relayed review handoffs. These are
not an instrumented attention ledger. Claude also reports about 6.5 GiB logical
size across 45 selected evidence folders; APFS sharing, removed files and
unmeasured other work prevent a physical peak-storage total.

Capacity conclusions need two corrections: token rates had live measurements,
and 258,400 was the configured effective client window, not a demonstrated
hard model maximum. Retained metadata advertised a larger experimental setting
that was never qualified. The failures establish limits of these workloads
under their policies. They do not prove every structured design impossible.

## What carries forward and what remains a decision

Retain typed writes with prior-content checks, parity and synchronization gates,
publication and review records, correctable-error contracts, argument matrices,
whole-path rehearsal, retention checks and accepted investigation evidence.
Their usefulness is demonstrated in specific tests and partial live results;
their combined operating benefit still needs demonstration.

The owner chose structured-first reads, fact-cited semantic writes, direct
read access and normal compaction. Coverage-in-context, exact admission,
mandatory investigator handoffs and bulk startup delivery are retired from the
proposed path. Citations establish subject, scope and completeness, not semantic
truth. Unresolved indirect accesses must remain visible to the reviewer without
becoming either false absence claims or blanket bans on naming.

Claude proposes considering a cheaper alternative: a disposable writable clone
with bypass detection and application restricted to service-recorded changes.
That protects a different boundary from preventing direct repository writes.
It would also need to isolate unrecorded changes from trusted facts, validation
and application; rejecting them at the end alone does not establish this.
The owner's December 5 scope brief explicitly required a read-only agent
filesystem in both clients and service-only writes. This records adoption of
the requirement, not who first proposed it. Prevention remains in the reviewed
design; changing it requires a separate decision. Whether a wider window would
have been the quickest earlier route to one pass remains an unmeasured
counterfactual; qualification stays on hold.

Three priorities follow for consideration:

1. **Prove usability and enforcement together.** Exercise every required write
   kind with reachable fact inputs, refusal recovery, rework and application.
   Qualify the pinned native boundary separately under its grant. Reuse valid
   evidence and rerun affected paths when inputs change, rather than building
   another full test campaign for every review round.
2. **Measure operating effort at existing checkpoints.** Keep a small record
   of active time, available usage, owner interventions and stop classes.
   Codex or Claude should call reassessment before the owner has to; simplify
   repeated preparation and relay work without weakening correctness gates.
3. **Establish comparative value and scale.** Predeclare a proportionate
   ordinary-workflow comparison for the fresh-game and mature-project pilots,
   covering quality, time, usage, interventions and read mix. The hybrid is
   successful when these results justify its overhead.

The reviewed proposal remains 26–40 estimated engineering hours with a
32-hour hard stop and checkpoints at hours 4 and 12. This account extends
neither that stop nor execution authority. Implementation and native tests
remain pending; project history and retained evidence stay preserved.
