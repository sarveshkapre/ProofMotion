#!/bin/sh
# Run from a non-synced working copy. Use the supplied, compiled PM_ROOT.
set -eu
cd "$(dirname "$0")/.."
mkdir -p build
sh tools/lean-env.sh tools/Verify.lean >build/verify.log
if grep -Eq 'sorry|ofReduceBool|error:|warning:' build/verify.log; then cat build/verify.log; exit 1; fi
cmp build/verify.log evidence/Verify.log
sh tools/lean-env.sh --run tools/Catalog.lean >build/catalog.json
cmp build/catalog.json evidence/catalog.json
printf '%s\n' 'The Lean proof and generated catalog match.'

