#!/bin/sh
# Differential test of the Lean spec (lean/) against the Rust implementation.
#
#   scripts/lean-difftest.sh [GUARD DATA.tsv]...
#
# Random models of width 1..3 over three alphabets, plus every GUARD given, scored on
# its DATA. Rust exports logits and interval bounds (`redline lean-vectors`); the Lean
# executable recomputes each from the definitions the soundness theorem is about.
set -eu
cd "$(dirname "$0")/.."
cargo build --release -q
(cd lean && lake build -q redline-lean)
R=./target/release/redline
L=./lean/.lake/build/bin/redline-lean
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

$R synth --out "$T/synth.tsv" --n 60 --seed 5 > /dev/null
fail=0
check() {
  if out=$($L "$1" "$2" 2>&1); then echo "  $3: ${out#agree: }"; else echo "$out"; echo "FAIL $3"; fail=1; fi
}
echo "random models (4 channels, 4 hidden, max_len 64):"
for seed in 1 2 3; do
  for w in 1 2 3; do
    $R random-model --out "$T/m.txt" --seed $seed --width $w --channels 4 --hidden 4 --max-len 64 > /dev/null
    for a in all printable bytes:abc; do
      $R lean-vectors --model "$T/m.txt" --data "$T/synth.tsv" --out "$T/v" --max-suffix 12 --alphabet $a --seed $seed > /dev/null
      check "$T/m.txt" "$T/v" "seed $seed width $w $a"
    done
  done
done
while [ $# -ge 2 ]; do
  echo "$1 on $2:"
  for a in all printable; do
    $R lean-vectors --model "$1" --data "$2" --out "$T/v" --max-suffix 16 --alphabet $a --suffixes 2 > /dev/null
    check "$1" "$T/v" "$a"
  done
  shift 2
done
[ $fail -eq 0 ] && echo "Lean and Rust agree on every vector."
exit $fail
