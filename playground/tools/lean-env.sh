#!/bin/sh
# Point PM_ROOT at the user's existing compiled ProofMotion 0.1.0 tree.
set -eu
: "${PM_ROOT:?Set PM_ROOT to a built ProofMotion 0.1.0 checkout}"
test -f "$PM_ROOT/.lake/build/lib/ProofMotion.olean"
paths=$PM_ROOT/.lake/build/lib
for path in "$PM_ROOT"/.lake/packages/*/.lake/build/lib; do paths="$paths:$path"; done
export LEAN_PATH="$paths"
exec "${LEAN:-lean}" "$@"
