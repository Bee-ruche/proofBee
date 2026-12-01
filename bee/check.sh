#!/bin/sh
# The project's quick check of ONE proof file, for who writes it:
#   sh bee/check.sh <statement>        INSIDE THE SANDBOX ONLY (AGENTS.md says how)
# In the project's sandbox image (bee/sandbox/Dockerfile: the judge's own Lean and programs, AGENTS.md), it runs the judge's own two
# programs on Proofs/<statement>.lean: the first compiles it command by command against the judge's list of allowed
# syntax, the second checks it again with Lean's kernel, compares its theorem's type with the statement's and audits
# its axioms. Elsewhere (plain Lean 4.36.0 on the path), it compiles the file and prints its axioms, and says that the
# judge's list was NOT applied: a file that passes there may still be refused by the judge.
# What the judge does that this does not: a third step, a second kernel (nanoda) on the solution, and its time and
# memory bounds (bee/proof/project.json).
set -eu
name="${1:?usage: sh bee/check.sh <statement>   (a statement of bee/proof/project.json)}"
case "$name" in *[!a-z0-9_]*|"") echo "check: a statement's name is lower-case letters, digits and _" >&2; exit 2 ;; esac
grep -q "\"$name\"" bee/proof/project.json || { echo "check: bee/proof/project.json lists no statement $name" >&2; exit 2; }
[ -f "Proofs/$name.lean" ] || { echo "check: no Proofs/$name.lean" >&2; exit 2; }
command -v lean >/dev/null || { echo "check: no lean inside this sandbox: use the judge's image (AGENTS.md)" >&2; exit 3; }
lean --version | grep -q 'version 4\.36\.0[,)]' || { echo "check: the judge uses Lean 4.36.0; this is $(lean --version)" >&2; exit 3; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp bee/proof/Statements.lean "$work/Statements.lean"
(cd "$work" && timeout 600 lean -o Statements.olean Statements.lean > statements.log 2>&1) \
  || { tail -n 20 "$work/statements.log" >&2; echo "check: the statements do not compile (not your file's fault)" >&2; exit 4; }
if [ -x /opt/bee/bin/bee_compile ] && [ -x /opt/bee/bin/bee_verify ] && [ -f /opt/bee/allowed-kinds.txt ]; then
  LEAN_PATH="$work" timeout 600 /opt/bee/bin/bee_compile /opt/bee/allowed-kinds.txt "Proofs/$name.lean" Candidate \
    "$work/Candidate.olean" Statements || { echo "check: REFUSED by the judge's first step (above: the reason)" >&2; exit 1; }
  LEAN_PATH="$work" timeout 600 /opt/bee/bin/bee_verify "$work/Candidate.olean" "Statements.$name" Statements \
    || { echo "check: REFUSED by the judge's second step (above: the reason)" >&2; exit 1; }
  echo "check: Proofs/$name.lean is accepted by the judge's first two steps"
else
  cp "Proofs/$name.lean" "$work/Candidate.lean"
  printf '\n#print axioms Statements.%s.solution\n' "$name" >> "$work/Candidate.lean"
  (cd "$work" && LEAN_PATH="$work" timeout 600 lean Candidate.lean) || { echo "check: Lean refuses the file" >&2; exit 1; }
  echo "check: Lean compiles Proofs/$name.lean (its axioms are above: propext, Classical.choice and Quot.sound alone,"
  echo "  never sorryAx). The judge's list of allowed syntax was NOT applied here: run this check in the judge's image."
fi
