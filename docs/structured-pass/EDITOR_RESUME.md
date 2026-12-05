# Restore an accepted investigation before editing

The offline restore path preserves a completed investigation when its first
editor stopped without creating a candidate. It does not resume a failed client
or continue editing across fresh contexts after publication. A live packet and
a separate owner grant are still required.

Before sealing the next application packet, run the
[editor input rehearsal](EDITOR_READINESS.md). Its response-derived requests,
complete input coverage and lifecycle receipt are checked by packet preflight;
a valid restoration and capacity price alone do not establish edit readiness.

`structured_editor_resume.inspect` checks the stopped pair, finished native
investigator audits, quiescent processes, accepted checkpoints, citations,
compaction windows and full inventory coverage. The editor must have no
candidate, artifact, publication or closeout. The independently reviewed
transition must equal the receipt recomputed from those checks.

`restore` makes a new persistent session, workflow and store. It relocates
storage configuration while preserving the plan, generation, source capture,
input manifest, fact IDs, checkpoint bytes and coverage receipt. The original
attempt remains unchanged and pinned, including its native rollouts, profile
configuration and consumed invocation history. A changed source pin, native
audit, citation or coverage binding refuses restoration. Gate temp caches are
cleared in the new copy before any packet is sealed.

Before temporary native profiles can be cleaned up, `retain_source` binds a
hash-verified persistent copy of each purgeable pin. Original filenames remain
provenance; admission reads the indexed backing files instead. The index must
contain exactly the original pin set and hashes. Persistent originals remain
checked in place. A missing or changed backing file refuses every subsequent
restoration/admission check. Native artifact bytes and evidence identities are
never rewritten to relocate them.

The preparation record is written only after the copied evidence passes the
same checks. Failed preparations have no completed `resume.json` admission.
They must be kept as failed work or removed explicitly, never treated as an
accepted checkpoint.

## Allocation and admission

The frozen input manifest contains its original startup allocation. Rewriting
it would invalidate the accepted capture, so an approved allocation adjustment
is a separately pinned preparation decision. `render` applies that decision
only to fresh role profiles. The inherited assembly remains independently
verifiable; the effective prompt must equal the original prefix plus the normal
renderer using the approved allocation. The reviewer budget's configuration
hash is updated during this fresh preparation, before authorization.

The editor's bound price uses its actual restored status, delivered recipe,
source and edit reads, final prompt and declaration. The baseline must first be
recomputed under the approved allocation. No smaller delivery subsidizes an
unreserved increase, and the window, rates, margin, lifecycle reserve and
handoff caps retain their standing policy. Both initial client admission and
pair verification check this price.

The reviewer has a separately approved, pinned capacity policy and its own
rendered allowance. Its preparation prices both rounds using the whole edit
envelope, full before/after record shapes, repeated retained-review metadata,
the maximum metadata page per round and the existing lifecycle reserve. The
reviewer receives an explicit `limit=40` recipe. Its startup reads use the real
reviewer route; shared evidence reads keep their prepared charge.
The reviewer uses published before/after pages for operands, because the frozen
edit-target input is unavailable after publication. Its prepared price retains
the old operand-page charge as conservative headroom. Mandatory full-range review
uses the reviewer's conversation allowance; the existing per-question ceilings
continue to govern additional semantic evidence questions. The accepted
transition and handoffs remain available as historical evidence.

This is a projection, not an unpublished candidate. It does not measure future
names, document changes or findings. Before each reviewer launch, the launcher
prices the actual published review pages for every edge needed in the
continuing thread. The first turn also reserves the projected second round.
The real first status replaces the pre-publication status; later status reads
are additional charges. A failed price refuses before starting the client.
The turn record stores the result and a digest of the priced pages. Unchanged
edges already read in the same thread remain available; additional repeated
reads still count against the delivered allowance. Native framing retains the
earlier editor basis; it is not a new measurement of the reviewer client.

## Persistent launch dependencies

Use a short persistent directory outside every Git checkout for client profiles
and pair state, such as a run directory under `~/.nesrev/structured/`. Client
workspaces must remain source-free. A short path also avoids native socket
path-length limits; system temporary directories are not a retention mechanism.

The subscription adapter initially creates image workspaces in system temp.
Call `persist_reviewer_workspace` on a fresh, unused reviewer profile before
allocation rendering. It copies the exact media, updates the read policy and
existing prompt paths, and rebinds the unused budget's configuration hash. It
refuses used or authorized profiles. Reprice the actual resulting prompts.

Every new packet must call `structured_retention.packet_preflight(root, manifest)`
both before sealing and during the read-only launch precheck, alongside its
existing hash and integrity checks. Pass the complete `files`, `external_pins`
and `symlinks` maps, including witness, tool and historical-evidence dependencies.
The location check rejects system temporary/cache trees and any symlink hop
through them, even when the final target is persistent. Repository-local
ignored storage is persistent; a directory's name alone does not make it system
temp. Unsealed disposable tests may still use temporary storage.

For an already constructed manifest, the same check is available as:

```sh
python3 -B scripts/structured_retention.py --packet <packet-root>
```

This location check supplements hash verification and grants no execution
authority. Do not modify a sealed historical packet to retrofit it; its failing
preflight is useful evidence, and the next packet must carry the new check.

## New authorization, existing lifecycle

The resumed pair has five editing slots: implementer, reviewer, implementer,
reviewer, implementer. There are no new investigator slots. The old attempt's
consumed calls remain history; its unused slots and authorization do not become
a new grant. Fresh client profiles start the first editor and reviewer without
old conversation history. Subsequent rework and closeout use the existing
threads and one-use session slots.

Every turn rechecks the retained transition. After publication its citations
remain historical evidence tied to their original generation; they are never
rebound to changed facts. Application still requires the normal independent
approval, closeout, pair plan verification and target checks.

Preserve the original project's base commit as an ancestor of the application
target. Rebasing that project branch before application can break this check
even when its source tree is unchanged. Publish the tooling independently and
defer the project rebase until the resumed pass finishes; do not rewrite the
frozen base or bypass the application's ancestry check.

The offline regression fixture restores an accepted investigation, performs a
real service preview, confirmation, validation, publication, verdict and
closeout, then applies through the pair launcher to a disposable repository.
It also refuses changed plans before application. It does not execute a native
client, prove a live model's judgment or replace a reviewed launch packet.
