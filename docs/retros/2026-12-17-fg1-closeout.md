# FG-1 closeout, 17 December 2026

**Use the ordinary pair for the next measurement.** An implementer and an
independent reviewer completed one static pass on the original frame and
controller task. The hybrid service demonstrated useful controls, but neither
client qualified for isolated sign-in. FG-1 closes with the hybrid experiment
paused. The 20-hour checkpoint and 46-hour overall limit retire with it.

## What reached the reader

The [previous assessment](2026-12-05-structured-pass-qualification.md)
identified two obstacles on this task. The fixed edit list omitted instructions
next to a control register write. Required memory records were inaccessible.
The ordinary pair could follow the register shadow across routines and check
all 16 interrupt-handler bytes plus three more inputs used by the waits.
The review distinguished a scalar mode byte from two indexed clears that
only reach its neighbours. Ownership of that adjacent block remains open.

The reviewer accepted the first committed range in round one. All 32,768
program bytes matched the supplied reference, including in a separate rebuild.
The warning count stayed at 23. Process and documentation checks passed.
Verification allowed unresolved labels, which fell from 1,181 to 1,155.
The reviewer traced the code independently and relied on the committed-head
packet for the gates. The pass made no runtime claims.

## What the clock measured

| Interval | Recorded time |
| --- | ---: |
| Hybrid development, qualification and reporting through the last diagnostic | 8.41 h |
| Ordinary preparation and baseline checks | 9.6 min |
| Live preflight and startup | 6.0 min |
| Release to committed review packet | 13.2 min |
| Review handoff to approval | 7.8 min |
| Approval to archive commit | 2.0 min |

The live ordinary segment took about 29 minutes. The packet arrived at
8.89 cumulative hours and the archive at 9.06. The ledger excludes recorded
owner and external review waits. The live segment includes the pair's own
review and prompt delays. The hybrid total includes building the machinery
and produced no comparable accepted pass. These figures cannot establish a
speed ratio, sustained throughput or a cost per game. Exact model time,
complete tool counts and provider usage are unknown.

## What the hybrid experiment established

Both native clients resumed and compacted across publication and rework in
a disposable project. The service checked citations, rejected stale inputs
and kept review decisions tied to the current generation. After compaction
the reviewer saw an earlier file reminder alongside a fresh read. A script
chose the replies and verdicts, so model judgment under that conflict remains
untested. Paired probes showed the expected outcomes. Sparse OS logs could
neither attribute all denials nor establish complete network visibility.

The first device login failed before a code was issued. In a separate
account-free test the proxy accepted the connection, but Apple's local
trust check returned an invalid result and the sandbox denied a trust-service
lookup. That leaves the original login cause and a logout alert unresolved.
Even a successful handshake would leave credentials and client privileges
to isolate from model-controlled tools. Revisit that separation before
spending another login.

## What the ordinary workflow cost the operator

The setup preview accepted a misspelled Codex configuration key. The real
client rejected it. The coordinator restarted the exited pane with the
intended human reviewer setting. Automatic instruction loading also stopped
at 32,768 of 51,596 bytes. Both roles explicitly read the complete file
before work began. The scoped commit command needed no visible Codex Git
prompt, leaving actual human routing unverified.

The coordinator answered eleven Claude prompts in manual mode without prior
authority. Four involved Git diff pipelines, six used shell inspection and
one used a relative path to the symbol helper. The owner later ratified the
restart and the eleven decisions, corrected their attribution in the local
record and reserved future approvals for the owner. A manual setting alone
does not identify who intervened.

Validate the actual client settings before starting the pair, make room for
the whole instruction file and provide narrow read-only review commands.
Then measure several consecutive passes under separate authorization.
Record completion, review findings, rework, elapsed time and who answered
each prompt. Keep the same quality gates. One assisted pass leaves the
[goal of low-intervention operation](../MANIFESTO.md) open.
