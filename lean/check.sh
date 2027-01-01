#!/usr/bin/env bash
# Run in a Lean 4.37.0 environment with the matching mathlib on LEAN_PATH.
set -euo pipefail
: "${LEAN_PATH:?Run this script under lake env in a built mathlib project.}"
# Lake can supply search entries relative to the calling directory.
IFS=: read -r -a entries <<< "$LEAN_PATH"
for i in "${!entries[@]}"; do
    case "${entries[i]}" in
        /*) ;;
        *) entries[i]="$PWD/${entries[i]}" ;;
    esac
done
LEAN_PATH=$(IFS=:; printf '%s' "${entries[*]}")
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH" LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
while IFS= read -r mod; do
    mkdir -p "$tmp/$(dirname "$mod")"
    printf 'Checking %s\n' "$mod"
    lean -j1 -s16384 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean"
done < modules.txt
