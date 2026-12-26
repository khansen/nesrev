# Pass-cycle permissions

The tmux launcher's default `--permissions pass-cycle` previews a small local
permission profile, asks for explicit consent, and installs it before starting
agents. `--check` prints the same rules without installing them or prompting.
An unchanged profile reuses the recorded consent. Changing the project, roles,
tool paths, or generated settings requires confirmation again. Only the owner
may answer permission or trust prompts. Coordinators relay them to the owner.

For each managed Codex role, `--check` and fresh launch run the selected
executable with the planned arguments followed by `features list`. This
checks the CLI parser in a temporary directory with a separate home and
closed input. A rejection stops setup before consent or project creation.
The launcher requests `approvals_reviewer="user"` and sets
`project_doc_max_bytes` to at least 64 KiB, growing with the root
`AGENTS.md` byte count. Check actual instruction loading and prompt routing
separately during an authorized session. Parser acceptance alone establishes
neither, and it does not test login, account limits or model availability.

The implementer receives grants for `stage-project` and `commit-project`, which
validate explicit file paths and staged changes for the selected project,
plus `start-pass`, `reready`, `archive`, `status`, and
response publication. Both roles
receive `checkout-status` for live inspection and `find-project-symbols` for
source searches without shell loops, plus `trace-project` and `analyze-project`
for project evidence tools.
The reviewer receives `review-git`, `review-search`, `review-rom`, `review-analogue`,
`approve`, `request-changes`, `status`, and review publication. Adding the
analogue command requires fresh consent on the next managed launch. The
existing search and hex dump grants stay within the selected project.
Claude file-edit grants cover the selected
project for the implementer and only its `tmp` directory for the reviewer.
Codex requests `workspace-write`, `on-request`, and human approval review. Managed
Claude roles require explicit model and effort options and default to manual
approval for unlisted actions. No blanket Git, Python, shell, or make grant is
added. Codex's omitted model and effort options remain omitted.

The managed Claude reviewer also receives the four
[exact wrapper forms](../docs/CLAUDE_PERMISSION_PLAN.md#exact-reviewer-wrapper-grants)
for regeneration checks and hidden-code inventory. No argument suffix or wildcard
is granted. The trailer override requires the project's audited intake decision.
These wrappers execute trusted repository code and can write derived outputs;
they are not read-only operations. Implementer and Codex grants are unchanged.
Installing this grant delta requires fresh consent, including for an existing
profile. Live matching of pipelines and unrelated inspection commands remains a
separate measurement; fewer prompts are not yet established.

The local files are ignored by Git, including in older project checkouts:

| File | Purpose |
|---|---|
| `.codex/rules/nesrev-pass-cycle.rules` | Grants for the roles running Codex |
| `.agents/permissions/implementer.json` | Claude implementer settings, when selected |
| `.agents/permissions/reviewer.json` | Claude reviewer settings, when selected |
| `.agents/permissions/agent_review_request_log.py` | Observer for managed Claude roles in manual mode |
| `.agents/permissions/commands.md` | Exact command forms for this checkout |
| `.agents/permissions/receipt.json` | Consent, managed-file hashes and requested launch configuration |

Codex loads project rules at startup after workspace trust. **Both Codex agents
share those project rules**; role ownership is enforced by the handoff protocol
and review instructions, not a filesystem boundary. Other Codex sessions in this
checkout can also use the installed rules. Claude receives its role's settings
through `--settings` with `--setting-sources project`, retaining repository
instructions such as `AGENTS.md`. User and local settings, including their grants,
plugins, hooks and model preferences, are excluded without editing them.
Project `.claude/` files other than the excluded `settings.local.json` must be
committed, unchanged against HEAD and the index, and non-symlinked. The launcher
also refuses ignored or untracked project inputs, and rechecks after consent.
The receipt hashes accepted project files and the root `AGENTS.md`; inspect any
committed project settings' grants, hooks and plugins before consent. These
behaviors follow the native
[Codex rules](https://developers.openai.com/codex/rules) and
[Claude permissions](https://code.claude.com/docs/en/permissions) mechanisms.

<a id="observing-permission-requests"></a>
## Observing permission requests

With fresh consent, the launcher adds two [Claude hooks](https://code.claude.com/docs/en/hooks#permissionrequest)
to the managed `default` profile. The hook receives the client's event
including tool arguments. It saves only UTC time, role, event and a fixed
tool category. It returns no permission decision. The owner still answers
prompts. The consent receipt covers both the settings and the observer code.

Use the `permission-requests.jsonl` path printed at launch under
`.agents/logs/tmux-*/`. The adjacent `workspace.json` lists the configured
roles. Look for a `SessionStart` row per role, then count only
`PermissionRequest` rows by role and time interval. One workspace can span
several passes. A missing startup event or a logging error leaves coverage
unknown. A startup event alone cannot prove continuous observation.

These events measure requests delivered to the hook. They cannot establish
that a person saw a prompt, who answered or the outcome. Record confirmed
decisions separately. Codex, trust dialogs, sandbox network prompts,
`dontAsk`, `inherit` and `bypass` are outside this measurement.

## Other permission sources

Codex's existing user/project rules remain in effect. Managed policy still
applies to Claude; setting-source selection does not pin account connectors,
auto-memory, ancestor instructions or environment inputs. These limits also
apply when measuring permission behavior. The generated rules block direct `git push`
and `git -C <checkout> push`; matching raw add, commit, reset, restore, checkout,
switch, rebase, merge, clean, config, worktree, and branch commands require approval. These
patterns do not cover every equivalent Git invocation or indirect script.
Never push `projects`, regardless of available permissions. This profile trusts
the named handoff script, repository code it invokes, and Git hooks; it is a
convenience configuration for cooperating agents, not containment for hostile
code. Trace drivers, analyzers and their dependencies, including tools the agent writes
during the pass, are trusted code with desktop access outside the Codex sandbox;
the grants do not constrain their effects or input/output paths. An analyzer
name does not make execution read-only. Installation,
network, direct emulator launches, builds, and other unlisted requests may still prompt.

For each managed Claude role, set both `--<role>-model` and `--<role>-effort`,
or their native equivalents in `--<role>-cmd`. Missing or duplicate selections
refuse before installation or agent startup. The receipt records the actual
argument values, excluded sources and remaining ambient inputs; it does not
claim a model was available or settings were loaded. Its
`observed_setting_sources` remains null; collect loading evidence separately
during an authorized live session, including evidence that each managed Claude
role exercised received the hash-matched root `AGENTS.md` before inspection. `workspace.json` records each
launch's profile and the same configuration, including for `inherit` and `bypass`.
A version-1 receipt requires
fresh consent for this change even when the generated grant files are unchanged.

`--claude-permission-mode dontAsk` is an opt-in alternative for managed Claude
roles; unmatched permission requests are denied rather than presented for
approval. The default remains `default`. Changing this mode requires fresh
consent, and it cannot be combined with `inherit` or `bypass`. Zero prompts is
not success if required inspection is denied or evidence is missing. Authentication,
usage limits, questions and other stops remain possible. The
[bounded permission plan](../docs/CLAUDE_PERMISSION_PLAN.md) separates offline
configuration checks from separately authorized measurements and grant decisions.

## Commands that match the grants

Read `.agents/permissions/commands.md` and use the commands printed in the
watcher prompts. Run them separately, without output redirection, environment
assignments, or a surrounding script. In Codex, request sandbox escalation when
the protected Git or handoff state requires it; a matching allow rule handles
that escalation without another human prompt. Do not wrap the command in a
different interpreter or silently broaden the rules to address a refusal.

The launcher fixes the Python executable, handoff script, and `--repo` path in
both grants and prompts. For live branch, HEAD and working-tree inspection,
use the argument-free `checkout-status` command printed in the guide and
handoffs. It returns JSON with `root`, `branch`, `head`, `changes` (Git
porcelain-v2 records) and `commit_gpg_sign`. It works before review
initialization and disables Git's optional index refresh. Detached HEAD has
a null `branch`. An unborn branch has a null `head`. The existing `status`
command reports saved review state.

`commit_gpg_sign` reports the effective Git signing preference inherited by
`commit-project`. It defaults to false when unset. If the value is null
(unavailable) or conflicts with the owner's instructions, stop before
committing and ask the owner. The helper leaves the setting unchanged.

Direct `git branch`, `git config` and `git worktree` still prompt, including
read-only forms: a narrower allow cannot override a matching Codex prompt rule.
Use the approved inspection command from the outset; it accepts no arbitrary
Git options, paths or command suffixes.

### Inspect a review without shell pipelines

Every new review and re-review prompt links a `.index.txt` beside the
prompt. It lists the packet hash and one-based packet lines for sections,
file changes and diff hunks. Within Project Diff, `+;` points to additions
containing a semicolon. This text search can include strings or prose.
Check the original lines in context. For example, if the index says
`450 @@ -20,4 +30,6 @@`, read the packet around line 450 and the new file
around line 30. If a heading or hunk header differs at its listed line,
the index is stale. A restart reuses the saved prompt. For older prompts
or a missing or stale index, inspect the original packet and committed range.
The index supplies no evidence of correctness or review coverage.

For shared headings, open the linked `.playbooks.txt` with native Read.
Its first lines give the index range for each tracked top-level playbook.
Within each range, the numbers locate headings and anchors in the original
file. Read the required playbooks directly, including when an older prompt
lacks the index or an entry has moved.

With native Read, use an offset and limit for each separate window of
callers, tables, inventory rows or comments. Use the symbol helper below
to find multiple sites in one call, then read those windows directly.
Use standalone commands from the start. If a necessary check such as an
independent calculation needs approval, wait for the owner. Preserve the
check even when measuring [permission requests](#observing-permission-requests).

During review or re-review, use the guide's `review-git <slug>` command
with `diff` for the committed review range, `log` for its project commits,
or `show` for the head commit's project patch. Each accepts one optional
repository-relative file under `projects/<slug>/`. The helper checks the
active project and checked-out head and takes both commit IDs from the
handoff. It disables pagers, external diffs, text conversion and rename
detection. It accepts no Git options or revision arguments. For example,
inspect one source file with `review-git demo diff projects/demo/asm/demo.asm`
after the full checkout-specific prefix. Use native file reading and search
for nearby context. Run each command on its own.

Use native read/search tools only when available in the current session. For
literal symbol searches without a native Grep tool, use the guide's
`find-project-symbols <slug> <project-file> <symbol>…`
command instead of a compound shell loop. It accepts 1–64 literal whole-symbol
tokens and one explicit UTF-8 project file, prints matching lines as JSON,
and writes nothing. Paths outside the selected project, symlinks, directories,
and shell/regex expressions are refused. No matches is a successful empty
result.

For expressions and ROM bytes during review or re-review, use the following
standalone commands after the checkout-specific prefix in the guide. Both
check the selected project and require the reviewed head to be checked out.

- `review-search demo projects/demo/asm/demo.asm 'Slot\+|\$01[AB]0'`
  searches the committed file with ripgrep's default regex engine. Quote
  the expression as a single argument. No ripgrep options or user config
  apply. Supply one regular UTF-8 text file up to 16 MiB and a single-line
  expression up to 512 characters. Results give one-based lines, with
  up to 200 matches per page and a size limit. If `next_line` is a number,
  append it after the expression and repeat until it is null. An empty
  result means no matches in the remaining range. Use this for spelling
  and navigation. Get assembler facts from [structured output](TOOLING.md#rule-one-structured-output).
- `review-search demo projects/demo/docs/reverse_engineering/inventory/deferrals.csv ',closed$'`
  finds closed rows in the committed ledger. The same command searches project
  documentation and other UTF-8 text files.
- `review-rom demo 0x210 32` reads 32 bytes from the local reference in
  16-byte hex rows. Offsets start at the first byte of the file, including
  the iNES header and any trainer. Supply a decimal or hexadecimal offset
  and a length of 1–512 bytes wholly inside the file. The committed
  `project.conf` must give one literal `REF_NES` (legacy `REF_BIN`) under
  `projects/demo/reference/`. The reader takes no path, executes no config,
  and refuses links. Its head identifies the configuration. The ROM remains
  a local input. Use the verification gate to establish parity.

### Compare the declared analogue

During review or re-review, use `review-analogue` with the **active** project
after the same checkout-specific prefix. The helper selects the other project
from the single `Analogue:` declaration in the pass 1 scorecard notes at the
reviewed commit. Missing, ambiguous, self and `none` selections stop the
command. It accepts no comparison project, path or revision argument.

- `review-analogue demo search '(?i)drag|throttle' 20` searches the analogue's
  committed assembly from line 20. Omit the line number to start at the top.
  The expression, pagination and output limits match `review-search`.
  The committed `ASM_FILE` must name a single literal `.asm` file directly
  inside that project's `asm/`.
- `review-analogue demo compare 0x210 32 0x230 16` looks for two exact spans
  of the active program in the analogue's program. Use 1–32 offset and
  length pairs in decimal or hex, 1–512 bytes apiece and at most 4096 bytes
  total. All offsets count from file byte zero, including the iNES header
  and any trainer. Translate banked addresses before use. Only PRG bytes
  participate. The helper reads both local PRGs (up to 4 MiB each) using
  their committed reference assignments and the same link checks as
  `review-rom`. It reports PRG starts, lengths and hashes, then the first
  16 matching file offsets per span, including overlaps. An empty list
  means no exact match. `truncated` means more matches exist.

Compare individual rows and tails when a larger block differs. Check the
readers and index bounds in both programs before naming any shared data.
Identical bytes can serve different purposes or have no current reader.
Independent calculations can still require owner approval.

If a necessary inspection falls outside these commands, follow the existing
approval policy. Never omit the check or switch modes to avoid a prompt.

Both roles use `trace-project <slug> run_<scenario>.py -- <arguments>`
for desktop captures and `analyze-project <slug> analyze_<scenario>.py -- <arguments>`
for existing evidence analyzers. Each selects a regular, non-symlinked Python tool under
`projects/<slug>/tools/trace/`, replaces the helper process with that driver from
the repository root without a shell, and forwards arguments literally. The driver
retains the helper's PID and receives signals directly; callers observe its exit
or signal status. The first `--` separates helper arguments from driver arguments;
an additional `--` is passed to the driver. It accepts
no arbitrary interpreter or script path. Capture drivers must use the supervised
`scripts/run_fceux_trace.py` lifecycle and explicit scenario acceptance. This
helper validates dispatch, not the driver's implementation or capture evidence;
changing drivers and dependencies retain the trust described above. Codex must
request escalation on the exact printed helper command, rather than directly
launching the driver and repeatedly requesting a new prefix. Claude reviewer
settings include both grants; Codex roles share project rules as described above.
Runtime discovery remains implementer-owned; independent reviewers may replay
bounded evidence scenarios. Ad-hoc Python, shell loops, and scratch scripts
remain outside these grants. Do not relocate a refused scratch script to the
trusted tool directory to bypass approval. Reusable analyzers belong in the
project's reviewed tooling. This profile does not disable Claude's sandbox or
override administrator restrictions. Managed Claude excludes user settings
as described above.

Keep commands that may prompt separate from routine reads. If a supported form
still prompts, record the exact command, loaded permission mode and observed
intervention. Do not treat an escalation request as proof that a human approved.
Report unknown when the harness does not expose whether a human approved.
Do not switch permission modes to make a scoped smoke test pass.

The implementer writes a commit message with a normal
file-edit tool to `projects/<slug>/tmp/commit-message.txt`, then uses the printed
`stage-project <slug> -- <file> <file>` and `commit-project <slug>` commands.
Staging validates the whole list before invoking Git with literal pathspecs.
It accepts existing files and exact tracked deletions under `projects/<slug>/`;
directories, globs, pathspec magic, outside paths, and symlinks are refused.
List both the old and new filenames to stage a rename. Commit checks every
staged path belongs to the selected project, reads the fixed message file, and
accepts no extra paths or Git options. Pre-existing unrelated staged changes
block the commit and remain untouched. These commands cannot establish whether
an agent actually reviewed the specified files; that remains its responsibility.

Raw Git staging and commit commands have no generated allow grant. The generated
prompt rules cover their direct and checkout-scoped forms. Upgrading an older
profile replaces its managed raw-Git grants after fresh consent; stop and restart
agents so they load the new rules. Independently configured user grants remain.

All reviewer scratch files belong in `projects/<slug>/tmp/`: review drafts,
extracts, notes, and temporary scripts. This reviewer-specific rule takes
precedence over the general implementation-helper path `tmp/projects/<slug>/`;
OS temporary directories and agent-global scratchpads are outside these grants.
Read/search original packets and source directly when possible. Create or update
scratch files with native file-writing/editing tools from the outset.
File-edit grants do not authorize shell writes: redirection (`>`), `mkdir`,
`cp`, and `mv` may still prompt even inside the permitted directory. Request
approval for necessary shell operations; do not broaden permissions or switch
tools to evade a refusal.

Reviewers publish their draft Markdown through the handoff tool. The generated
`import-artifact --kind review --source <draft>` command copies it into the
current review round, then `approve` or `request-changes` records the verdict.
Implementer responses use `--kind response` before `reready`. Import rejects
the wrong turn, sources outside project scratch space, empty/non-Markdown
files, and destination symlinks. A draft can replace its current-round copy
while that role still owns the turn. Verdict and archive checks are unchanged.

<a id="live-permission-smoke"></a>
## Live permission smoke test

After a permission change, use fresh agents and a known, bounded capture
scenario before authorizing another batch. The launcher can run only these
probes, without selecting a pass or starting either handoff watcher:

```sh
python3 scripts/agent_review_tmux.py --project my_game --smoke-only /tmp/smoke.json
```

The specification names existing source and trace inputs; it does not contain
arbitrary shell commands. For example, adapt these names to the project:

```json
{
  "inspection": {
    "path": "projects/my_game/asm/my_game.asm",
    "symbols": ["UpdateActors", "SpawnProjectile"]
  },
  "trace": {
    "driver": "run_actor_scene.py",
    "arguments": ["--scenario", "known-room"]
  }
}
```

Prepare any listing/xref inputs required by that driver first. `--check` with
the same specification validates setup without launching agents or captures.
The smoke mode requires `pass-cycle`, refuses to reconnect to an existing
session, and keeps saved review state unchanged. Smoke sessions are tagged with
`@nesrev_review_smoke=1`; a normal launch refuses to reconnect to them and prints
the command to stop the session first. After both agents say READY,
confirm readiness in the startup pane. Both inspect the checkout; by default
the reviewer runs the symbol search twice and the implementer runs the real
capture twice to exercise grant reuse. Help/version output cannot substitute
for a capture.
Each agent reports commands, exits, evidence paths, mode and interventions,
then stops. The launcher does not automatically certify success or release a
pass; the operator checks those results against the session/tool logs.

To exercise the reviewer path, add `"trace_role": "reviewer"` and an optional
`"analysis"` object with `"driver": "analyze_actor_scene.py"` and an `"arguments"`
array naming an existing capture and scratch output. The selected trace role
runs analysis then capture, twice in order; the other role runs only source
searches. This avoids competing emulator launches between roles. The default
trace role remains implementer for older specifications. Analyzer help/version
output is refused, just like capture help. Stop on the first failed command
or scenario. A trace driver that only checks supervisor completion needs a
scenario-validation wrapper before use here: it must reject missing gameplay
evidence and report the new capture's semantic acceptance. Reanalyzing an old
capture does not validate the new replay.

Acceptance requires both captures' scenario checks, both analyses when supplied,
and both source searches
to succeed under the intended unchanged modes, without manual per-command
approval. Setup trust/consent is separate. Preserve any failure or intervention
as evidence; a mode change invalidates the unattended result. Stop this smoke
session before launching the next separately authorized semantic task.
Compare every executed command with the generated standalone command, including
the interpreter, helper path, project and arguments. Existing broad grants may
allow a different spelling without a prompt; that does not validate this profile.
An approval log that says only `rule` cannot identify which rule matched.
Record emulator startup stalls separately from permission decisions: a capture
timeout after Lua initialization with no frame advancement is an emulator stall,
not evidence of a permission refusal. Preserve it and stop the smoke for assessment.
Smoke sessions created before this marker was introduced must also be stopped;
the launcher cannot identify those untagged sessions as smoke-only.

<a id="recovery-and-custom-setups"></a>
## Recovery and custom setups

`--permissions bypass` explicitly selects native bypass for both roles:
Codex gets `--dangerously-bypass-approvals-and-sandbox`; Claude and agy get
`--dangerously-skip-permissions`. This is broad execution access, not the scoped
profile. No profile consent is requested and no managed permission files are
created, removed, or rewritten. `--check` prints the selected native commands.
Model/effort options remain independent. Other native options, including
competing permission modes, require `--permissions inherit`; unknown agents
are refused rather than assigned a guessed bypass flag.

Bypass prompts use the current project's handoff and staging/commit helpers,
not a possibly stale saved command guide.
Every bypass watcher delivery appends the current permission instructions,
explicitly overriding saved guide directions in pending older handoffs. The
original prompt and review state are preserved; a missing context file blocks
delivery rather than silently falling back to the old directions.

Review ownership, verification, the startup reference choice, and the no-push
rule still apply. Authentication, trust, administrator restrictions, usage
limits, and missing evidence can still block work; bypass is not an
unattended-completion guarantee. Reconnecting keeps the running mode; restart
to change it.

If a routine command still prompts, compare it with the generated guide and
check workspace trust and the agent's loaded permissions. Do not allow a
generic interpreter, `env`, shell, or all Git commands just to silence it.
Claude's `/permissions` lists its loaded rules. Codex's `execpolicy check`
can test an exact argument list against specified rule files; it is not an
audit of every loaded setting or of scripts' behavior.

The launcher refuses to overwrite unowned or edited permission files and rejects
symlinked permission paths. Inspect and move the conflicting file aside, then
rerun setup and review the new preview. A partially failed installation can
need the same cleanup; it does not start agents. No global files are changed.

`--permissions inherit` skips profile management and supports custom wrappers
and native options beyond model/effort selection. It leaves existing rules
intact, including a previously installed pass-cycle profile. To remove that
profile, stop its agents and remove only the files listed above; then launch
with `--permissions inherit`. Keep unrelated `.codex` and `.agents` content.
Changing settings or relaunching does not update a running matching tmux
session: reconnect preserves its agents. Use the README's restart procedure
at a safe handoff point. A trust prompt or organizational policy is never
automatically bypassed by the launcher.

<a id="antigravity"></a>
## Antigravity CLI

Antigravity (`agy`) supports `inherit` and explicit `bypass` in either role.
The launcher has no managed agy `pass-cycle` profile and refuses that selection
before scaffolding, consent, or agent startup. Adding `--sandbox` alone does not
install the helper grants or Git restrictions described above. The profile's
`--smoke-only` mode therefore does not support agy either.

With `inherit`, choose agy's native settings in `--*-cmd`, such as `agy --sandbox`,
and check the effective policy in its `/permissions` UI. This applies to both
roles; existing profiles remain untouched. The launcher writes no global or
Antigravity project settings. Its [settings documentation](https://antigravity.google/docs/settings?tab=cli)
describes the global settings file and the additional permission scopes.
Sandbox availability and saved settings can affect approval behavior; verify
the live session before treating a run as unattended.

With `bypass`, supply only model/effort agent options; the launcher adds
`--dangerously-skip-permissions`. Authentication, trust, administrator policy,
review ownership, verification, and the no-push rule still apply.
