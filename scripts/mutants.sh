#!/bin/sh
# Mutation check: apply each planted bug in mutants/, run the command its first line
# names, and expect it to fail.
#
#   scripts/mutants.sh [mutants/NN-name.patch]...
#
# Each patch starts with `# expect-fail: CMD` and a one-line description. A patch with
# `# expected-survivor: WHY` is an equivalent mutant: it should pass, and the reason says
# why that's fine. The run fails if any other mutant survives, or a survivor is caught.
# Patches apply to a clean tree and are reverted after each run, also on Ctrl-C.
set -u
cd "$(dirname "$0")/.."
if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "mutants apply to a clean tree: commit or stash first" >&2
  exit 2
fi
[ $# -gt 0 ] || set -- mutants/*.patch
current=""
log=$(mktemp)
trap 'rm -f "$log"' EXIT
trap '[ -n "$current" ] && git apply -R "$current"; exit 130' INT TERM

caught=0 survived=0 expected=0 surprises=""
for p in "$@"; do
  cmd=$(sed -n '1s/^# expect-fail: //p' "$p")
  desc=$(sed -n '2s/^# //p' "$p")
  why=$(sed -n 's/^# expected-survivor: //p' "$p")
  [ -n "$cmd" ] || { echo "$p: no expect-fail line" >&2; exit 2; }
  git apply "$p" || { echo "$p doesn't apply" >&2; exit 2; }
  current=$p
  start=$(date +%s)
  if sh -c "$cmd" > "$log" 2>&1; then passed=1; else passed=0; fi
  git apply -R "$p"
  current=""
  secs=$(( $(date +%s) - start ))
  name=$(basename "$p" .patch)
  # A mutant must be a program that builds: a compile error isn't a caught bug. (In
  # Lean the proof is part of the build, so only a parse or name error counts here.)
  if [ $passed -eq 0 ] && grep -qE 'error\[E[0-9]+\]|could not compile|unexpected token|[Uu]nknown (identifier|constant)' "$log"; then
    survived=$((survived + 1)); verdict="DOESN'T BUILD"; surprises="$surprises $name"
  elif [ $passed -eq 0 ] && [ -z "$why" ]; then
    caught=$((caught + 1)); verdict="caught"
  elif [ $passed -eq 1 ] && [ -n "$why" ]; then
    expected=$((expected + 1)); verdict="survives (equivalent)"
  elif [ $passed -eq 1 ]; then
    survived=$((survived + 1)); verdict="SURVIVED"; surprises="$surprises $name"
  else
    survived=$((survived + 1)); verdict="CAUGHT, but marked equivalent"; surprises="$surprises $name"
  fi
  printf '%-34s %-30s %4ss  %s\n' "$name" "$verdict" "$secs" "$desc"
done
echo "$caught caught, $expected equivalent survivors, $survived unexpected"
[ -z "$surprises" ] || { echo "unexpected:$surprises"; exit 1; }
