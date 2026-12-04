"""Apply the reviewed cleanup exception to a frozen-envelope shared task.

This changes preparation text only. It neither changes the edit target set nor
authorizes a launch, and it must precede pricing the assembled role prompts.
"""
import argparse
from pathlib import Path


SCOPE_RULE = (
    "Do not expand the envelope or repeat the investigators' whole RAM workload: "
    "new essential evidence or edits outside the priced envelope need a scope decision."
)
REVISED_SCOPE_RULE = (
    "Do not expand the envelope or repeat the investigators' whole RAM workload. "
    "New essential evidence or semantic edits outside the priced envelope need a scope "
    "decision; required cleanup follows the exception below."
)
CLEANUP_RULE = (
    "Playbook-required cleanup outside the frozen edit envelope goes into typed "
    "closeout.deferrals, rather than stopping the pass or becoming a review finding. "
    "This covers hardware-register aliases and masks, neighbouring bits of packed "
    "flags, label localization and stale-comment sweeps. Keep those records unchanged. "
    "Write one kind=static row per family, naming its excluded record IDs in subject "
    "and the required cleanup and future scope in revisit_condition, within the existing "
    "64-row limit. Both implementer and reviewer apply this exception. Review still "
    "checks cleanup inside the envelope and whether each excluded family has its deferral."
)


def apply(task):
    """Replace the conflicting stop clause without trimming other instructions."""
    if task.count(SCOPE_RULE) != 1 or CLEANUP_RULE in task or REVISED_SCOPE_RULE in task:
        raise ValueError('ENVELOPE_TASK_SCOPE_AMBIGUOUS')
    return task.replace(SCOPE_RULE, REVISED_SCOPE_RULE + ' ' + CLEANUP_RULE)


def verify(task, prompts):
    """Check the complete, actually assembled inputs for both editing roles."""
    if set(prompts) != {'implementer', 'reviewer'}:
        raise ValueError('ENVELOPE_TASK_ROLES_MISSING')
    for name, text in [('task', task), *prompts.items()]:
        if (text.count(CLEANUP_RULE) != 1 or text.count(REVISED_SCOPE_RULE) != 1
                or SCOPE_RULE in text or task not in text):
            raise ValueError('ENVELOPE_TASK_RULE_MISSING: ' + name)
    return {'roles': sorted(prompts), 'same_rule': True, 'scope_exception': True}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    text = apply(args.source.read_text())
    with args.destination.open('x') as stream:
        stream.write(text)
