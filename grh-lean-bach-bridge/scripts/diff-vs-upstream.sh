#!/usr/bin/env bash
# Diff every vendored file of code/ (Erdos985/, Ankeny/, Miller/, Vendor/) against
# senamakel/conjectures-lean at commit f34a5482921096c7f0a7c40e43aca1dc21987635 (folders
# conjectures/erdos-985, conjectures/ankeny-grh and conjectures/miller-grh), reading the
# upstream files from the git objects of that commit (not from the working tree).
#
# usage: scripts/diff-vs-upstream.sh UPSTREAM_GIT_CHECKOUT
#   e.g. git clone https://github.com/senamakel/conjectures-lean <dir>
# Prints the unified diff (files new here are listed as "NEW <path> sha256 <hash>") and a summary line, then
# checks the summary and the SHA-256 of the diff against the values recorded below.
# Exit 0 only if both match; 1 on a mismatch; 2 on a bad checkout or a git or diff error.
set -euo pipefail
U=${1:?usage: diff-vs-upstream.sh UPSTREAM_GIT_CHECKOUT}
PIN=f34a5482921096c7f0a7c40e43aca1dc21987635
EXPECTED_SUMMARY="# files: 94; identical to upstream: 79; changed: 13; new: 2"
EXPECTED_DIFF_SHA256=4d06a7be97be3c3fa4f8964b94766ad006fdb68c9674c89bcab319a55d286481
if ! git -C "$U" cat-file -e "$PIN^{commit}" 2>/dev/null; then
  echo "not a git checkout containing commit $PIN: $U" >&2; exit 2
fi
cd "$(dirname "$0")/../code"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
n=0; changed=0; new=0
while IFS= read -r f; do
  n=$((n+1)); up=""
  for d in erdos-985 ankeny-grh miller-grh; do
    if git -C "$U" cat-file -e "$PIN:conjectures/$d/$f" 2>/dev/null; then up=conjectures/$d/$f; break; fi
  done
  if [[ -z $up ]]; then echo "NEW $f sha256 $(sha256sum < "$f" | cut -d' ' -f1)" >> "$T/diff"; new=$((new+1)); continue; fi
  git -C "$U" show "$PIN:$up" > "$T/up" || { echo "git show failed: $up" >&2; exit 2; }
  if ! cmp -s "$T/up" "$f"; then
    changed=$((changed+1)); rc=0
    diff -u --label "upstream/$f" --label "bridge/$f" "$T/up" "$f" >> "$T/diff" || rc=$?
    if [[ $rc != 1 ]]; then echo "diff failed on $f (exit $rc)" >&2; exit 2; fi
  fi
done < <(find Erdos985 Vendor Ankeny Miller -type f | LC_ALL=C sort)
summary="# files: $n; identical to upstream: $((n-changed-new)); changed: $changed; new: $new"
cat "$T/diff"; echo "$summary"
sha=$(sha256sum < "$T/diff" | cut -d' ' -f1)
echo "# diff sha256: $sha"
if [[ $summary != "$EXPECTED_SUMMARY" ]]; then echo "MISMATCH: expected '$EXPECTED_SUMMARY'" >&2; exit 1; fi
if [[ $sha != "$EXPECTED_DIFF_SHA256" ]]; then echo "MISMATCH: expected diff sha256 $EXPECTED_DIFF_SHA256" >&2; exit 1; fi
echo "# backport diff matches the recorded summary and hash"
