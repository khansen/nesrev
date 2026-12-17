# Hybrid loopback retrospective, December 15, 2026

## What the clients demonstrated

Could each native client resume a session, compact, get fresh evidence and
act within its role? Each did so on its own fixed checkout in a separate,
independently reviewed case. Codex confirmed a disposable draft with a citation in
revision 5. The combined campaign stopped on Claude's first file read. We
kept the Codex evidence and ran only Claude in revision 6. Claude read the
source again, queried fresh facts and received the service's refusal when
it tried to preview an edit. The editor state stayed unchanged.

A local server scripted model replies, summaries and usage for the native
clients. Positive controls succeeded and protected probes failed as expected.
The native log queries for the two successful cases returned no records.
For this scripted test we accepted paired outcomes as evidence. We could
neither identify the OS rule responsible nor establish complete network
visibility. An empty login keychain lookup could also mean the item was
absent. These cases left model judgment, cost under load, authentication
and publication untested.

## Why three rehearsals missed a stop

In each case, we tested a nearby operation and left the deciding check for
the campaign. Review relied on the same evidence and missed the same gap.

| Stop | What the rehearsal missed | What exposed the difference |
| --- | --- | --- |
| r3, before client launch | Policy generation depended on the working directory. Helpers launched elsewhere. | Replaying actual dispatch through the generator reproduced eight mismatches. Changing only the directory fixed all eight. |
| r4, after confirmation | The runner compared the submitted edit to stored operations. The service stored citations separately. | Running the final comparison on persisted state verified both the operations and their indexed citations. |
| r5, restricted file read | The simulator could open a symlink. The client also checked whether the requested spelling lay inside its physical working directory. | Two names for the same file gave opposite results under the client's path checks. |

The four campaigns took 62.9 seconds in total from setup through cleanup.
The ledger grew by 2.27 active hours across preparation, related PR work,
corrections, runs and reporting. Recorded review waits were excluded. Each
stop led to another review and owner grant. The
[session playbook](../../agent_playbook/AGENT_SESSION_OPERATIONS.md#delivered-inputs)
describes how to rehearse the deciding check.

## What a fresh read leaves unresolved

During manual compaction Claude sent the full synthetic file to the local
token counter. The next request included the earlier file as a reminder
before Claude read it again. Both copies agreed because the checkout never
changed. We needed to change the file between reads and check which
generation the service would accept for an edit or review.

The [subsequent publication test](2026-12-17-fg1-closeout.md#what-the-hybrid-experiment-established)
put the old reminder and a fresh read in the same request. The service
rejected stale inputs. Scripted replies still leave open how a model would
reason about the two versions.
