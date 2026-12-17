# NESrev

## Purpose

**NESrev's product is the reverse-engineering process.** Given a game's ROM and
reference material, the aim is one reusable workflow from intake and recovery
through semantic work, runtime evidence, independent review and closeout, with
little bespoke intervention, reliable recovery and honest reporting of open
questions. It must become practical across hundreds of games not yet started.

Disassemblies and documents are artifacts that should be reproducible; existing
projects provide reusable knowledge and a validation corpus. The
[NESrev manifesto](docs/MANIFESTO.md) sets the basis for priorities and explains
how artifact quality tests the process. The instructions below describe the
current workflow, whose limits remain explicit. The
[process baseline plan](docs/PROCESS_BASELINE_PLAN.md) records the reconciled
assessment and a staged fresh-game trial recommendation; selection and execution
authorization remain pending.

## Start a project with two agents

One command sets up an implementer, an independent reviewer, and their automatic
handoffs. Use it for a new game or to continue an existing project's pass cycle.
The default goal is **reviewed gold standard**, as defined by the
[quality checklist](agent_playbook/QUALITY_REVIEW.md#gold-standard-assessment).
The agents can stop for files, permissions, account limits, or gameplay traces
that need your help. This is not a guarantee of unattended completion.

<a id="before-your-first-run"></a>
### Before your first run

You need this repository and its [toolchain](agent_playbook/NEW_PROJECT.md#prerequisites), Python 3, tmux,
and your chosen agent apps installed and signed in. The default implementer is
Codex. The default reviewer is Claude if installed, otherwise a separate Codex
session. You can choose Codex, Claude, or Antigravity CLI (`agy`) for either
role; examples are below.
Their normal usage charges and limits
apply. Git must have your name and email configured so the implementer can
save commits. Bring your own reference ROM and game manual; FAQs and guides
are optional. The agents do not obtain those for you. You can explicitly
choose to proceed without a manual at startup, accepting lower semantic precision.

Open Terminal in the repository folder. Replace `my_game` in the examples
with your project’s folder name and `<claude-model>` with your selected model.
These examples select Claude explicitly; [choose two Codex roles](#choose-your-agents)
instead if Claude is unavailable.
This optional check starts no agents and creates no project:

```sh
python3 scripts/agent_review_tmux.py --project my_game --check \
  --reviewer-cmd claude --reviewer-model "<claude-model>" --reviewer-effort high
```

If a required tool is missing, install it using the diagnostic or toolchain
instructions, then repeat the check. It checks local tools and Git identity;
you still complete account and permission prompts when the agents start.
Doctor also reports PDF/OCR tools. Use `make project-doctor PROJECT=my_game`
to check requirements for that project's supplied manuals and FAQs.
PDFs require Poppler (`pdftotext`, `pdftoppm`) and Tesseract so both text and
scanned pages can be read; image scans require Tesseract with recognition
language data. Plain text and HTML do not require these tools. The launcher
checks again after you confirm your files and waits with installation guidance
if anything is missing. It does not install software automatically.

Doctor also reports **FCEUX**, an optional emulator for runtime analysis. If
installed, the implementer can use Lua to simulate controller inputs, replay
movies, capture frames, and trace game state. Missing FCEUX does not block
startup or static analysis; the agent asks for installation or access if it
later needs it. Doctor does not launch the emulator; capture support is checked
when used.

### Start and let the agents work

1. Run this command with your project's folder name in place of `my_game`.
   Use lowercase letters, numbers, and underscores.

   ```sh
   python3 scripts/agent_review_tmux.py --project my_game \
     --reviewer-cmd claude --reviewer-model "<claude-model>" --reviewer-effort high
   ```

2. The launcher shows the local permissions it proposes. Type **yes** to
   allow routine commits and review handoffs for this checkout. It remembers
   that choice; no global settings or unrestricted bypass are enabled.
   Finish each agent's workspace-trust prompt when it starts.
   The launcher creates the project folders if needed. For a new
   project, copy your ROM to `projects/my_game/reference/my_game.nes` in this
   checkout. The file must be an iNES `.nes` image, not a bare program dump.
   Copy the manual (PDF, scans, or text) into
   `projects/my_game/docs/game_reference/manuals/`. Put any optional FAQs or
   guides into `projects/my_game/docs/game_reference/faqs/`. These source files
   stay outside Git. The implementer derives mapper and ROM sizes itself.
3. Press **Ctrl+b**, release both keys, then press **w**. Select `agents`.
   The left pane is the implementer; the right pane is the reviewer. Switch
   panes with **Ctrl+b**, then an **arrow key**. Finish any login/trust prompts
   in each pane and wait until both say **READY** and finish their turns.
4. Use **Ctrl+b**, then **w** to select `watchers`. Press **Enter** in the
   startup pane when your reference set is ready. The launcher lists the
   manual and optional FAQ folders. If no manual is available, it warns that
   the final disassembly's terminology and semantic precision will likely be
   lower, and waits. To proceed anyway, type **continue without a manual**.
   Pressing Enter alone does not skip a missing manual; an empty file or
   `.gitkeep` does not count. Your explicit choice is remembered on restart.
   Existing projects use the same check. The launcher switches back to the agents. They now
   perform intake if needed, then implement, review, fix, and archive passes
   automatically. The watchers deliver each handoff; you do not copy prompts
   between agents.

The implementer must read the supplied references and prepare the terminology
crosswalk before semantic analysis. Missing or unreadable manuals require your
input unless you explicitly chose to continue without one; the crosswalk must
record that decision and limitation. A “no references available” note alone
does not waive this step. A launcher
presence check cannot establish that a file is the correct, readable manual;
the agents check that, choose the document's OCR language, and check extracted
text against the pages during reference preparation and intake review.

Routine Git commits and review handoffs use a **pass-cycle permission profile**.
`--check` previews its exact rules without installing them; the normal launch
asks once before installation. The agents receive matching command examples,
and staging accepts explicit files in the selected project. The commit command
refuses unrelated staged changes. Review drafts are written into the project's
`tmp` folder before the handoff tool publishes them. Other commands can still
need approval, including builds under Claude, installations, network access,
and unusual Git operations. Only the owner may answer permission or trust
prompts. Coordinators can relay requests. The [manual Claude request log](agent_playbook/AGENT_PERMISSIONS.md#observing-permission-requests)
records hook events without storing commands or answering prompts.
Managed Claude roles retain project instructions, exclude user/local settings,
guard project `.claude/` inputs against uncommitted changes, and require explicit
model and effort choices; managed policy still applies. Codex's existing user
rules remain, and its project rules are shared by both Codex sessions. This
does not isolate the agents from each other.
For live branch, HEAD and working-tree inspection, use the approved
`checkout-status` command in the generated guide. Raw `git branch` inspection
can still prompt. Reviewers use `review-git` for the committed project diff,
log and head patch. `find-project-symbols` replaces compound symbol-search loops.
Both roles receive `trace-project` for desktop captures and `analyze-project` for
the selected project's trusted evidence analyzers. Both commands execute trusted
project code; analyzer execution is not read-only. Before another batch, use
[`--smoke-only <spec.json>`](agent_playbook/AGENT_PERMISSIONS.md#live-permission-smoke)
to test repeated inspection and real captures with fresh agents, then stop.
See [permission scope and recovery](agent_playbook/AGENT_PERMISSIONS.md).

Runtime captures can use a standard FCEUX installation; a custom build is not
required. The [optional local workaround](scripts/patches/fceux/LOCAL_BUILD.md)
documents specific macOS startup/config issues, setup from a clone, and migration
back to a fixed standard release. The [upstream handoff](scripts/patches/fceux/upstream/README.md)
preserves the FCEUX/Homebrew patches and evidence for future contributors.
Cloning NESrev does not install or activate either patch.

For custom agent wrappers or to use your existing permission setup, add
`--permissions inherit`. This skips installation and does not remove rules
you previously installed. A running tmux workspace keeps its original settings;
new permissions take effect when you restart it through the documented recovery
procedure.

For an explicitly unattended run, select native permission bypass for both
agents:

```sh
python3 scripts/agent_review_tmux.py --project my_game --permissions bypass
```

This uses Codex's `--dangerously-bypass-approvals-and-sandbox` or Claude/agy's
`--dangerously-skip-permissions`, according to the agent chosen for each role.
Selecting bypass authorizes it; there is no additional profile-consent prompt.
It grants broad command access, creates no scoped permission profile, and leaves
existing settings intact. Startup still waits for both agents and your reference
choice; authentication, administrator policy, usage limits, and genuine missing
input can still block work. Reconnecting preserves the running permission mode;
restart to change it. Unsupported agents require `--permissions inherit` and
their native options in `--implementer-cmd` / `--reviewer-cmd`.

To leave the screen while work continues, press **Ctrl+b**, then **d**.
Keep the computer awake and online. Run the same launch command to reconnect;
it keeps the running agents and their current task. Detaching does not stop
agent work or usage. Avoid **Ctrl+c** or closing individual panes unless you
intend to interrupt an agent.

For another authorized pass with the same pair, follow
[session continuation](agent_playbook/AGENT_SESSION_OPERATIONS.md#continue-agent-pair).
Reconnecting with a different `--task` does not update their assignment. Before
archiving, preserve observed prompts or mode changes using
[coordinator observations](agent_playbook/AGENT_SESSION_OPERATIONS.md#coordinator-observations).

### Know when your help is needed

The implementer attempts runtime analysis itself before asking you to play or
trace. It may download TASVideos `.fm2` input movies to replay against your ROM,
checking that the replay reaches the intended scenario. ROMs, manuals, and FAQs
still come from you.
The supplied [FCEUX runner](agent_playbook/templates/trace/README.md#supervised-captures)
limits capture time, cleans up its emulator after failures, and checks that the
requested scenario completed before reporting success.

Questions that need human judgment, such as identifying an ambiguous sound,
are collected into a batch with short clips or screenshots and clear choices.
You might see `NEEDS INPUT: 3 questions` with a packet to open and reply to as
`Q1: A; Q2: B; Q3: unsure`. The implementer prepares the samples and continues
independent work before stopping for answers. A blocking permission or missing
file is requested immediately. You should not need to set debugger watches
or play a whole game just to answer a question.

- **NEEDS INPUT** means the implementer has stopped and gives you a specific
  next action. Supply the file or answer, then tell it to continue in the
  implementer pane. Permission prompts may appear directly in either agent.
- **GOLD STANDARD APPROVED** means the reviewer assessed the whole project
  against the quality checklist, strict CI passed, and the implementer saved
  the final review archive. An individual pass approval or green KPI report
  is not this completion signal. The final message includes the archive path.
- If an agent exits or hits a usage limit, the launcher does not restart it
  automatically. Inspect its pane. To rebuild the workspace after resolving
  the problem, end both agents' turns first, then run
  `tmux kill-session -t nesrev-review` in another terminal and repeat the launch
  command. Saved commits and review state remain; unsaved chat context does not.
- If the reviewer watcher reports **startup watcher exited before confirmation
  completed**, startup failed before both watchers were armed. Inspect the
  startup pane in `watchers`, resolve its error, and use the restart procedure
  above. Waiting longer or simply reconnecting will not restart a dead watcher.

The agents are instructed never to push `projects`. Choose models and effort
separately below; managed Claude roles require both. Permission sources depend
on the selected profile as described above. Advanced command overrides and
the handoff protocol are in
[TOOLING.md](agent_playbook/TOOLING.md#agent-review-handoff).

<a id="choose-your-agents"></a>
### Choose your agents

To have Claude implement and Codex review:

```sh
python3 scripts/agent_review_tmux.py --project my_game --reviewer-cmd codex \
  --implementer-cmd claude --implementer-model "<claude-model>" --implementer-effort high
```

To use Codex for both roles, even when Claude is installed:

```sh
python3 scripts/agent_review_tmux.py --project my_game --reviewer-cmd codex
```

To use Claude for both roles:

```sh
python3 scripts/agent_review_tmux.py --project my_game \
  --implementer-cmd claude --implementer-model "<claude-model>" --implementer-effort high \
  --reviewer-cmd claude --reviewer-model "<claude-model>" --reviewer-effort high
```

To use Antigravity CLI as reviewer with its saved model and permission settings,
plus its terminal sandbox:

```sh
python3 scripts/agent_review_tmux.py --project my_game \
  --reviewer-cmd 'agy --sandbox' --permissions inherit
```

Use `--implementer-cmd 'agy --sandbox'` for Antigravity implementation, or both
options for two Antigravity sessions. `inherit` applies to both roles and installs
no permission profile. The launcher does not manage scoped `pass-cycle` grants
for agy, so that combination is refused before creating a workspace. Explicit
`--permissions bypass` is also supported with plain `--reviewer-cmd agy` (and/or
`--implementer-cmd agy`); it selects bypass for both roles. See the
[permission details](agent_playbook/AGENT_PERMISSIONS.md#antigravity).

The launcher supplies agy's `--prompt-interactive` startup prompt; omit prompt,
print, help/version, and resume options from `--*-cmd`. Each role needs its own
fresh conversation for subsequent tmux handoffs. Authenticate with `agy` first.
Run `agy models` to list available model IDs, then use `--reviewer-model` or
`--implementer-model` if you want to override the saved model. The integration
uses the [documented interactive CLI interface](https://antigravity.google/docs/cli/reference)
and has been checked against agy 1.4.8.

Each role always gets its own session. Add `--check` to any command to check
that selection without starting an agent session. Choices apply when creating a workspace;
reconnecting keeps the agents already running. An explicitly chosen app that
is missing produces an error, rather than silently choosing another app.

<a id="choose-models-and-effort"></a>
### Choose models and reasoning levels

**Managed Claude roles require explicit model and effort selections.** Their
user/local model preferences are excluded, so omission could otherwise
silently select client defaults. Codex and agy retain defaults when their options
are omitted. Claude also retains that behavior with `inherit` or `bypass`.
The launcher does not edit the apps' global configuration.

Choose independently for each role:

| Option | Choice |
| --- | --- |
| `--implementer-model` | Implementer's model name or alias |
| `--implementer-effort` | Implementer's inference/reasoning level |
| `--reviewer-model` | Reviewer's model name or alias |
| `--reviewer-effort` | Reviewer's inference/reasoning level |

For example, leave model selection to two Codex roles and choose effort levels:

```sh
python3 scripts/agent_review_tmux.py --project my_game \
  --reviewer-cmd codex --implementer-effort high --reviewer-effort medium
```

To choose models too, replace the quoted placeholders with names supported by
your agents. Select each app explicitly when using its model names so the
automatic reviewer fallback cannot switch apps:

```sh
python3 scripts/agent_review_tmux.py --project my_game \
  --implementer-cmd codex --implementer-model "<codex-model>" --implementer-effort high \
  --reviewer-cmd claude --reviewer-model "<claude-model>" --reviewer-effort medium
```

The same options work with any supported app in either or both roles.
Outside managed Claude roles, any omitted choice stays with that agent. Supported models
and effort levels depend on the agent version, model, and account; the launcher
passes your choices through without substituting another model or level.
Codex effort uses its [model_reasoning_effort setting](https://developers.openai.com/codex/config-reference);
Claude and agy effort use `--effort`.
agy also accepts native `-model` and `-effort` spellings in `--*-cmd`, including
with `--permissions bypass`.
Add `--check` to see the resulting commands without starting agents. Managed
Codex roles also check the planned options with the selected CLI's
[`features list` command](agent_playbook/AGENT_PERMISSIONS.md). The agents
check model availability at startup. `--implementer-reasoning-effort` and
`--reviewer-reasoning-effort` are longer aliases for the effort options.

These options apply to new workspaces. Reconnecting keeps the running agents'
models and effort; use the recovery procedure above when you want to recreate
the workspace with different settings. With advanced `--*-cmd` arguments, set
each choice in only one place. Custom wrappers should receive their native
model/effort arguments inside `--*-cmd`.

## Multi-Project Workspace

Use `projects/` for per-ROM isolation. Each project should live under its own
directory (`projects/<slug>/`) with its own `asm/`, `reference/`, `docs/`,
and `build/` directories. Project-local `scripts/`, `tools/`, `notes/`, and
`mods/` directories are optional and should be created only when they carry
project-specific content.

Create a new isolated project scaffold with:

```sh
make project-init PROJECT=<project_slug>
```

Run this before asking the user to place the ROM. The scaffold creates
`projects/<project_slug>/reference/`; if the ROM is not present yet,
stop after scaffolding and ask the user to put it at
`projects/<project_slug>/reference/<project_slug>.nes`. See
`agent_playbook/NEW_PROJECT.md` for the end-to-end intake flow.

### Kicking off an operator

The process carries the working rules, so the prompt does not need to restate
them. A suggested starting prompt, in full:

> Work on `<slug>` toward reviewed gold standard, including runtime captures
> you can run yourself. Batch questions that need my help with prepared samples
> and replay commands. State each gap you defer as `DEFERRALS="subject ::
> what would close it"` at closeout, adding `:: runtime` for the ones only a
> trace can settle. Commit each pass and record friction in
> `PROCESS_FRICTION.md`; otherwise don't stop for feedback.

The third field is how a gap becomes runtime-gated: `subject :: what would
close it :: runtime` obliges a trace plan, and is the only way a deferral gets
that status — the tool never infers it from wording.

Everything else is the operator's to read: the outcome standard in
[AGENTS.md#mission](AGENTS.md#mission), and the rules that replace a reviewer
during a long unattended run — blocking proof-debt signals, three strikes on a
repeated deferral, triangulating before declaring a gap runtime-gated, and what
the closing trace plan must contain — in
[PASS_WORKFLOW.md#proof-debt](agent_playbook/PASS_WORKFLOW.md#proof-debt).

How manual and FAQ terminology enters pass planning, review, and gold approval
is described in the [reference-coverage cycle spec](REFERENCE_COVERAGE_CYCLE_SPEC.md).

Adding process detail to the prompt is usually the wrong fix. The prompt sets
the goal and the exit condition; a rule that belongs to every run belongs in the
playbooks, where it applies whether or not whoever starts the run remembers it.

Reference ROM/binary files are not tracked. Each user must provide their own
reference file under `projects/<slug>/reference/`.
NESrev recovery controls are authored build inputs: keep them under
`projects/<slug>/config/nesrev/` and reference them from `project.conf`.

Per-project verification/docs checks:

```sh
make project-verify PROJECT=<project_slug>
make project-docs-check PROJECT=<project_slug>
make project-ci PROJECT=<project_slug>
```

Per-project pass workflow (run from the repository root):

```sh
make project-pass-prep PROJECT=<project_slug>
make project-next-pass PROJECT=<project_slug>
make project-prior-reuse-check PROJECT=<project_slug>
make project-pass-start PROJECT=<project_slug>
make project-pass-closeout PROJECT=<project_slug>
```

Record the operator-selected corridor objective when starting a pass
(omitted fields warn but do not fail):

```sh
make project-pass-start PROJECT=<project_slug> TARGET=<corridor_anchor> \
  CORRIDOR="..." WHY_NOW="..." BOUNDARIES="..." EVIDENCE="..." OUT_OF_SCOPE="..."
```

These fields are persisted into
`docs/reverse_engineering/inventory/pass/current_pass_plan.json` and
`current_pass_plan.md` so the review objective does not live only in chat.

Optional variables:

- `project-pass-start`: append `PASS=<id>` to set the pass id and
  `TARGET=<corridor_anchor>` to record the selected corridor objective
  (without `TARGET` the wrapper warns and defaults to the first candidate).
  Exact candidate anchors, cluster names, and symbol aliases take precedence
  over membership in another candidate.
  Append `CORRIDOR=`, `WHY_NOW=`, `BOUNDARIES=`, `EVIDENCE=`,
  `OUT_OF_SCOPE=` to persist the full objective.
- `project-pass-closeout`: append `PASS=<id>` to close out a specific
  pass id rather than the latest.
- `project-prior-reuse-check`: append `STRICT=1` only after reviewing and
  clearing the advisory analogue-constant shortlist.

Use this as the default start/resume workflow for reverse-engineering passes.
`project-pass-prep` refreshes inventory and generates structured `xasm`
analysis artifacts, including owner-enriched xref JSON. Compatible xasm
outputs, including the baseline parity compare, are bundled into one assembler
pass; the filtered generic-label xref summary is generated separately because
its context is computed after applying the filter.
`project-next-pass` reads those artifacts and emits compact candidate
evidence for the next pass — advisory, not an authoritative recommender; the
operator selects the corridor objective — including caller context, outbound edge summary,
data-anchor hints, RAM-provenance hints, and a compact source excerpt for the
top targets. When generic labels are exhausted but strict raw low-address
operands remain, it can switch into `raw_ram_symbolization` mode and rank
unnamed RAM bytes/windows for the next semantic symbolization pass. It also
persists the computed briefing to
`docs/reverse_engineering/inventory/pass/next_pass.json`.
Caller names come from the detailed xref's recorded owners. Nearby-symbol
hints require matching CPU-to-output mappings, so overlapping bank addresses
do not imply proximity; missing ownership or mapping facts produce no hint.
In `raw_ram_symbolization` mode, it also maintains a persistent review queue at
`docs/reverse_engineering/inventory/raw_ram_review.csv` so already reviewed or
deferred bytes are not re-triaged from scratch every pass.
As soon as a raw RAM byte/window is inspected and judged, flush that judgment
immediately with:

```sh
make project-raw-ram-review PROJECT=<slug> ADDR=<addr> STATUS=<candidate|unreviewed|deferred|revisit|not_semantic_yet|symbolized>
```

Optional variables: `SYMBOL=<name>`, `NOTES=<text>`, `PASS=<id>`. Append
them as additional `KEY=value` arguments on the same command line.
`project-pass-start` snapshots that brief into
`docs/reverse_engineering/inventory/pass/current_pass_plan.json` and
`current_pass_plan.md` so long passes can resume cleanly after context
compaction.
`project-pass-closeout`
scans authored docs for stale old-symbol residue before the final docs gate.

For a one-screen, read-only strategy view, run:

```sh
make project-maturity-summary PROJECT=<project_slug>
```

It reports hard maturity blockers (raw low-address / absolute-ROM operands,
noncompliant data labels), soft review inventory (raw-indirect / magic-immediate
counts, inferred annotations, placeholder comments, and callable/global-label
review inventories), recent pass yield, and the current generated candidate
evidence — top actionable corridors plus deferred/mixed clusters kept as
context. It is advisory candidate evidence, not a gate, and never fails.

At subsystem maturity and gold closeout, projects keep a semantic-claims ledger
(`docs/reverse_engineering/SEMANTIC_CLAIMS.md`) recording final evidence-backed
conclusions so independent clean-room runs can be compared by meaning. Validate
its structure (not its truth) with:

```sh
make project-semantic-claims-check PROJECT=<project_slug>
```

`project-docs-check` runs its strict pass-time structural validation for every
project, while `project-maturity-check` additionally requires at least one
claim. New projects scaffold the file; it may stay sparse until gold closeout.

Mod workflow commands:

```sh
make mod-new PROJECT=<project_slug> MOD=<mod_slug>
make mod-build PROJECT=<project_slug> MOD=<mod_slug>
make mod-patch PROJECT=<project_slug> MOD=<mod_slug>
```

Optional variable: `FORMAT=ips|bps` on `mod-patch` (default `ips`).

## Build

   make

(Compiles `NESrev.java` — the home-rolled disassembler invoked by
`make project-regenerate-asm PROJECT=<slug>`. You normally don't call
`NESrev` directly; use the project-aware target instead.)

## Tests and continuous integration

Run `make test` with the [toolchain](agent_playbook/NEW_PROJECT.md#prerequisites)
installed. It checks playbook links and budgets, repository hygiene, the shell
regressions (including Python tests), and the Java disassembler tests.

The analysis-bundle suite runs its independent temporary-repository cases in
two worker processes. Other suites remain sequential. Every case still runs;
reports include subprocess diagnostics and are printed in discovery order.
Worker crashes retain available logs and identify every failed case future.
For serial debugging, run `python3 tests/analysis_bundle_test.py -v`, or select
a case with `python3 tests/analysis_bundle_test.py BundleTests.test_schema_refusals`.

The shell runner prints each test when it starts, its elapsed time and exit
status when it finishes, and the ten slowest entries at the end. During
development, select suites or individual tests with quoted shell globs:

```sh
make test-shell TEST_SUITE='agent_review*'
make test-shell TEST_CASE='lib::test_shell_runner_propagates_nonfinal_command_failures'
bash tests/shell/run_all.sh --suite 'agent_review*' --test '*::test_*watch*' --list
make test TEST_JSON=tmp/shell-tests.json
```

Suite names omit `_test.sh`; test identifiers are `suite::test_function`.
When both filters are supplied, both must match. Filtered output is labeled
`FILTERED`, and an empty selection fails. `--list` sources selected suite files
to discover functions but does not run test bodies. `make test` rejects
`TEST_SUITE` and `TEST_CASE`; run it without filters before review or merge.

`TEST_JSON` (or the runner's `--json <path>`) writes a versioned shell-run
report containing the filters, selected identifiers, per-entry elapsed seconds
and exit codes, counts, discovery time, total time, and completion status.
An existing report is replaced with an incomplete record before discovery;
only `complete: true`, `status: passed`, and `selection.filtered: false`
describe a successful full shell run. Java and playbook/hygiene results remain
in the `make test` log. Entry timings include fixture setup, sourcing and the
test subprocess, but exclude runner cleanup; total time includes discovery
and cleanup. All timings use a monotonic clock. A shell entry may contain an
entire Python suite: profile inside expensive entries before attributing cost
to individual tests. Use `--slowest N` to change the console ranking length.

[GitHub CI](.github/workflows/ci.yml) runs the same command on Ubuntu 24.04 and
macOS 15 for every pull request and push to `master`. It can also be started
manually from the Actions tab. The workflow pins its action revisions, Python,
Java, and the official XORcyst 2.0.0 source archive with its SHA-256 checksum;
update those pins deliberately when changing the supported toolchain. The
checksum is verified before extraction, and both installed tools must report
the pinned version. Both platforms exercise Bash and zsh.

Shared analysis tooling requires XORcyst 2.0.0: normal `xasm` emits listing
schema 2 without a selector. Rebuild bundles with the pinned producer and
reader; producer/reader hashes and exact arguments remain part of their identity.

The tests use synthetic fixtures and fake agent/emulator processes. No private
ROMs, manuals, agent accounts, or FCEUX installation are needed. The native
Codex execution-policy test runs only when the Codex CLI is installed; CI
reports that optional coverage explicitly in its job summary and toolchain log.
A green CI run does not replace project-specific parity or runtime evidence.

Each job has a 30-minute limit. New runs cancel older runs for the same ref,
and completed jobs retain build, toolchain, and test logs plus the shell timing
report as artifacts for 14 days, including when a check fails.

## NESrev Recovery Controls

The disassembler accepts five optional control inputs for ROMs whose
structure it cannot recover from static analysis alone:
`codepointers.csv`, `datapointers.csv`, `codeentries.txt`,
`inlinecalls.csv`, and `dataranges.csv`. Keep accepted controls under
`projects/<slug>/config/nesrev/` and set their `NESREV_*_FILE` paths in
`project.conf`; then the base `make project-regenerate-asm
PROJECT=<slug>` command is reproducible. Command-line `KEY=value`
paths are one-run overrides only. Do not invoke `NESrev` directly.
Use `make project-regenerate-check PROJECT=<slug>` to regenerate into a
temporary file and review drift without replacing the authored assembly;
add `STRICT=1` only when exact generator identity is the intended invariant.

Canonical format specifications and worked examples for all five hint
files live at
[`agent_playbook/TOOLING.md#nesrev-controls`](agent_playbook/TOOLING.md#nesrev-controls).

## Verify Binary Identity

After refactor/comment/naming passes, verify output matches the PRG ROM inside the reference iNES file:

   make project-verify PROJECT=<slug>

Full pre-commit gate (verify + process/maturity/docs checks):

   make project-ci PROJECT=<slug>
