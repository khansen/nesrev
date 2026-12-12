# Structured writes with structured-first reads

The opt-in `hybrid-v1` service uses the existing edit, certification,
publication, independent review, closeout and application lifecycle. It does
not require investigation handoffs, read receipts, context admission prices,
fixed editing reserves or bulk startup delivery. The legacy corridor profiles
remain available for retained evidence and earlier clients.

This is an offline service interface. It does not authorize a native client,
provider call, login or application to an owner's checkout. Native boundary,
resume, compaction and authentication qualification are separate from the
scripted service tests.

## Reads and claims

Both roles receive navigation, search, inspection, procedure and RAM evidence
views. Raw files remain readable. `status.read_path` is one service-owned
symlink that follows the current published generation. A native launcher must
protect both this link and its resolved targets; a symlink is not a sandbox.
Clients keep their own writable scratch outside the service state. The service
never reads client scratch for facts, validation or application.

Use `contract` for operation shapes and citation rules, and
`contract(section=fields)` for nested fields. `contract(section=reads)` describes
structured views and search predicates. Guidance is retrieved as needed.
Queries can be repeated after compaction. Response paging is a transport bound,
not a quota on an evidence question or a context budget.
Historical guidance retains its pinned text and carries an explicit hybrid
applicability notice so its retired accounting rules cannot silently return.

`fact` issues a generation-bound result from the native assembler model:

| Family | Subject and complete set | Limit of the claim |
|---|---|---|
| `references` | Declaration and all native bound references | Does not infer raw, indirect or fall-through transfers |
| `ram` | CPU address and native access categories | Indexed possibilities and unresolved indirect destinations remain distinct from exact accesses |
| `record` | Native statement or declaration | Does not prove a procedure boundary |
| `expression` | Native expression and its descendants | Preserves native binding and numeric facts, not an authored interpretation |
| `data` | Selected native data extent and operands | Format meaning still needs review |

A fact ID binds the entire service result, including its source and model
identity, generation, subject, set digest, count and unresolved cases. It does
not certify that an agent read every page or understood it. An absence claim
must preserve the query's scope and unknowns; zero exact writers with unresolved
indirect accesses is not proof of no other writer.

Semantic writes supply `citations`, using IDs returned by `fact`. Renames and
localizations require the selected declaration's complete reference set. RAM
judgments require the selected address, including negative or deferred results.
Constants and operand replacements require their native subjects and applicable
RAM sets. Native certification checks computed constant values as well as
literal values. Data reflow requires facts covering every selected record.
Typed data-extent and blob-disposition claims require facts covering the row's
native data subject, including labels introduced or renamed in the batch.
Explicit data-format claims use `claims: [{kind: "data_format", subject, fact_id}]`.
The cited data subject must match exactly and appear in that operation's citations.

Missing, stale and wrong-subject citations are correctable. The accepted project
generation is unchanged. A computed expression's missing RAM subject is found
at native certification: its disposable candidate is rejected before gates or
publication. `FACT_STORE_CHANGED` is an integrity failure and stops the operation.
Raw reads cannot substitute for citations. Natural-language truth remains the
independent reviewer's responsibility; the service does not parse prose into
semantic assertions.

Publication retains complete fact sets and their operation bindings. Review
pages show their subject, completeness, counts, unknowns and digest alongside
the full per-site edit diff. `fact_detail` retrieves the historical rows on
demand; it does not require the old generation to remain current. This avoids
forcing a reviewer to read every unrelated indirect access to inspect a citation.

## Scoped documents and inventories

`document_slice` returns a selected zero-based, end-exclusive line range, its
hash and the current file hash. `document_patch` replaces that range only,
checking both prior hashes and preserving all other bytes. Its replacement-size
limit does not limit the unchanged document. Existing document ownership and
generated-file restrictions apply.

`ram_rows` accepts selected CPU addresses and returns each inventory key, row
hash and three editable fields, plus one file hash. It reuses the inventory-key
fix without a mandatory investigation transition. It does not expand every
inventory column or require reading unrelated rows.

## Tools with side effects

`job` accepts only `project-inventory`, `project-next-pass`, `project-verify`,
`project-process-check` or `project-docs-check`. It materializes the selected
service generation in disposable service scratch and runs the pinned base's
wrapper with a fixed environment and project argument. There is no command,
executable, environment or working-directory argument. `job_result` pages the
log and selected pass-preparation artifacts. The scratch checkout is removed
afterwards; small receipts, logs and output artifacts remain.

These outputs are advisory. Jobs neither publish their regenerated files nor
become a source of current fact citations. Validation and closeout still run
their own canonical gates on the candidate. Native assembly and structured
model generation stay in preparation and certification; clients do not build
an arbitrary assembler or run arbitrary wrapper commands through the writer.

## External writer transport

Operator preparation selects a session, role and Unix socket. For example:

```sh
python3 -B scripts/structured_hybrid_transport.py serve --config WRITER_CONFIG
python3 -B scripts/structured_hybrid_transport.py client --config CLIENT_CONFIG
```

The writer runs outside the client boundary. The forwarding client knows only
its endpoint and capability. Neither request arguments nor tool calls can select
another role, session, host executable or shell command. A reviewer endpoint
cannot request source mutations. Configuration directories and capability files
are private to their role. Native launch policy must prevent reading the peer's
capability or the writer configuration.

This transport alone is not filesystem enforcement. The native tests must still
prove denied direct writes, protected credential reads, allowed scratch writes,
and successful typed writes through the external service, with the exact pinned
clients and generated policies.

## Qualification evidence

The synthetic full-cycle test obtains identities through offered responses and
uses both fixed-role sockets. It exercises all citation-bearing write families,
an unresolved indirect RAM subject, refused and corrected writes, publication,
review, rework with fresh facts, second review, closeout and disposable application.
Its assembler and parity checks are real; its quality-wrapper outputs are
explicitly simulated. A separate real-project rehearsal must run production
gates on the full declared workload.

Discarding a scripted consumer's history and re-querying is an offline recovery
control, not evidence of native compaction. Scripted verdicts test review mechanics,
not model judgment. The first live pilot and the independent large-project
viability pass remain separate milestones.
