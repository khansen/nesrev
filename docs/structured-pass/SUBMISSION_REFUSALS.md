# Submission-dependent refusals

A valid outer argument shape does not make its contents valid. Preparation must
run the argument/paging matrix **and** the submission-content and refusal-policy
tests. These use the actual role bridge and the frozen native source model;
there is no model invocation.

The argument matrix also inserts an unknown key into each nested object in its
search, edit and checkpoint examples, including objects inside arrays. It runs
through the real role bridge, requires the affected field in each diagnostic,
and checks that a refused submission changes no state beyond its audit journal.

The machine-readable [inventory](SUBMISSION_REFUSALS.json) lists each remaining
terminal code, its reason, its delivered rule and the function sites that can
raise it. The inventory includes constructor, coordinator and certification
checks as an over-approximation of the offered routes. Its test also pins the
offered-operation set and edit-owner modules. Adding a terminal site, including
another use of an existing code, requires an explicit inventory review.
This is not a proof against every possible Python exception. The bridge still
treats unexpected exceptions as terminal; real content controls are needed
alongside the static guard.

## Recoverable content

| Submission | Recovery before mutation |
|---|---|
| `checkpoint` | Invalid claims, citations, dependencies and decisions identify their fields. Oversize reports the submitted canonical bytes, complete handoff wire bytes and effective cap. Shorten claims/decisions while preserving citations and unknowns, then resubmit in the same turn. |
| `citation` and claim input citations | Use delivered native records or original declared input spans. Assignment and contract inputs describe the process and are not citable evidence. Fixed non-citable IDs are named; arbitrary submitted text is not echoed. |
| `preview` / amendment via `preview(cid=...)` | Correct declaration/expression selection, current preimages, data order, grouping, physical adjacency and removal of live references before confirmation. A refusal registers neither a preview nor a candidate revision. |
| `localize` | Select global declarations and an earlier global owner, localize intervening globals together, keep every reference inside that scope, exclude JSR/JMP references, and keep new/existing local names unique. These rules come from the same owner table as the diagnostics. |
| Mixed documents | A conflicting current-pass deferral can be corrected to its retained disposition. Submitted scorecard `fields` accept only `focus` and `notes`; unknown names and wrapper column names are correctable mistakes, refused before preparing a draft. The wrapper still owns its results. |
| Verdict and rework text | Reports need the operation's `Verdict:` line, the learning section and the size bound. Unknown tickets refer back to the delivered review edges. Rework requires the changes-requested phase. A malformed report is refused before a report file or verdict-history entry is written. |
| Search continuation | A token of the wrong shape, value or length is correctable; copy the previous response's token or omit it on the first page. |

Legacy `propose` and `amend` are not offered corridor operations. The supported
amendment route is a new preview with `cid`, followed by confirmation; it runs
the same content checks as an initial preview.

## Terminal checks

The operation reference delivers the common boundary rule before submissions.
The detailed inventory distinguishes:

- Role, path, generated-content and wrapper-owned boundaries. These are access
  refusals even when no mutation occurred.
- Missing or changed operator configuration, stored preimages, source models,
  receipts, histories and immutable outputs. Caller-supplied stale preimages
  are separate, correctable checks.
- Certification, parity, semantic and layout failures after candidate
  validation begins. The candidate may already be marked rejected; no verified
  result exists to publish. The caller must stop, not relabel the failure as a
  request-format mistake.
- Unsupported stored artifact layouts and indivisible evidence exceeding the
  transport limit. Paging-aware reductions are correctable where the route
  actually supports them.
- Frozen-plan transitions, conflicting accepted handoffs and exhausted
  review/publication authority. The caller cannot authorize a new phase or
  expand its coverage by resubmitting prose.
- Unexpected internal failures.

Some codes therefore have two contexts. `SOURCE_EDIT_SCOPE` is correctable when
the request cannot safely localize its selected labels; it remains terminal if
the certified output has a different scope. `DOCUMENT_PREIMAGE_MISMATCH` is
correctable for a supplied digest and terminal for a changed stored file.
`INVESTIGATION_CHECKPOINT_TOO_LARGE` is correctable during staging and terminal
when a coordinator verifies supposedly accepted handoffs or transition caps.
`WRAPPER_OWNED_FIELD` is correctable for submitted scorecard keys, but terminal
in `run_closeout` if a service-prepared draft already contains wrapper results.
`RequestError` selects the former behavior without weakening the latter.

## Checkpoint size identity

The cap counts the entire `investigation-handoff-*` input after the service adds
its binding, source identities and coverage summary, paginates it, and applies
the text transport's escaping and envelopes. `submitted_bytes` counts only the
canonical `{claims, decisions}` object. It is not the handoff wire size.

Both staging and finalization put the coordinator's fixed session-slot identity
in the handoff. The native thread ID remains bound separately in the final
audit and workflow state. The final audit still authenticates every delivery
and invalidates pre-compaction coverage; the size fix does not accept a
checkpoint based on a provisional read receipt alone.

An oversize stage writes no submission blob or accepted pointer. A successful
stage is still provisional. A stop leaves the previous accepted checkpoint or
nothing. Retry submissions consume context and time; the checkpoint reservation
does not claim to price unlimited attempts. Packet reviews must disclose those
extra submission bytes against the existing margin.
