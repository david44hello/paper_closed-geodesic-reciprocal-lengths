#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
# Version 1.00: statement checksums, forbidden constructions, full build, axiom reports.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
if grep -rnwE 'sorry|admit|native_decide|unsafe|implemented_by|extern|csimp|axiom|debug\.skipKernelTC' \
  RecipLen GeodesicReciprocal Solution.lean PrintAxioms.lean
then
  echo 'A forbidden construction was found.' >&2
  exit 1
else
  status=$?
  if ((status != 1)); then exit "$status"; fi
fi
test "$(grep -c '^theorem ' Challenge.lean)" = "$(grep -c '^  sorry$' Challenge.lean)"
lake env lean --version
lake build RecipLen GeodesicReciprocal
lake build Challenge Solution
python3 scripts/audit.py
