#!/usr/bin/env bash

test_preserve_projects_before_rebase() {
  python3 "${REPO_ROOT}/tests/projects_rebase_hook_test.py"
}
