#!/usr/bin/env bash
# Modified 2026-11-28 for the standalone project layout and pinned endpoint check.
# Build the 4.34.1 closure from its public sources. Overrides reuse verified revisions.
set -euo pipefail
scripts=$(cd "$(dirname "$0")" && pwd -P)
out=$(realpath -m "${1:?usage: reproduce-closed.sh NEW_DIRECTORY}")
mkdir "$out"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
[[ $(lean --version) == 'Lean (version 4.34.1,'* ]] || { echo "Lean 4.34.1 required" >&2; exit 1; }
checkout() {
  local directory=$1 url=$2 revision=$3
  shift 3
  git init -q "$directory"
  git -C "$directory" remote add origin "$url"
  if [[ $# -gt 0 ]]; then
    git -C "$directory" sparse-checkout init --cone
    git -C "$directory" sparse-checkout set "$@"
    git -C "$directory" fetch --filter=blob:none --depth=1 origin "$revision"
  else
    git -C "$directory" fetch --depth=1 origin "$revision"
  fi
  git -C "$directory" -c advice.detachedHead=false checkout -q --detach FETCH_HEAD
  [[ $(git -C "$directory" rev-parse HEAD) == "$revision" ]]
}
math_pin=d13f23b723b8a846827a245b89c10fc7d3f11612
oai_pin=3344da59991ed94f9ba711217b29c1d760badfa6
math=${MATHLIB_CHECKOUT:-$out/mathlib}
oai=${OPENAI_MATH_CHECKOUT:-$out/openai-math}
if [[ -z ${MATHLIB_CHECKOUT:-} ]]; then
  checkout "$math" https://github.com/leanprover-community/mathlib4.git "$math_pin"
  (cd "$math" && lake exe cache get)
fi
if [[ -z ${OPENAI_MATH_CHECKOUT:-} ]]; then
  checkout "$oai" https://github.com/openai/math.git "$oai_pin" lean/OAI lean/patches
fi
math=$(realpath -e "$math")
oai=$(realpath -e "$oai")
[[ $(git -C "$math" rev-parse HEAD) == "$math_pin" ]]
[[ $(git -C "$oai" rev-parse HEAD) == "$oai_pin" ]]
export LEAN_PATH="$math/.lake/build/lib/lean"
for lib in "$math"/.lake/packages/*/.lake/build/lib/lean; do
  [[ ! -d "$lib" ]] || LEAN_PATH+=":$lib"
done
objects="$out/oai-lib"
mkdir "$objects"
if [[ -z ${OAI_OBJECT_DIR:-} ]]; then
  checkout "$out/pnt" https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git \
    c39a751132c88b6e8080b74c74023fd95b3d8be0
  checkout "$out/rellich" https://github.com/abenenson/rellich-kondrachov.git \
    70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23
  git -C "$out/pnt" apply "$oai/lean/patches/PrimeNumberTheoremAnd-lean4341.patch"
  git -C "$out/rellich" apply "$oai/lean/patches/rellich-kondrachov-lean4341.patch"
  python3 -I "$scripts/build-oai.py" "$oai" "$out/pnt" "$out/rellich" "$objects"
else
  # Recompile the upstream theorem itself even when its imports come from a cache.
  imports=$(realpath -e "$OAI_OBJECT_DIR")
  endpoint=OAI/NumberTheory/DirichletL/Nonvanishing
  git -C "$oai" show "$oai_pin:lean/$endpoint.lean" | cmp - "$oai/lean/$endpoint.lean"
  mkdir -p "$objects/${endpoint%/*}"
  LEAN_PATH="$imports${OAI_EXTRA_LIBS:+:$OAI_EXTRA_LIBS}:$LEAN_PATH" lean -DautoImplicit=false --root="$oai/lean" \
    -o "$objects/$endpoint.olean" "$oai/lean/$endpoint.lean"
  cmp "$objects/$endpoint.olean" "$imports/$endpoint.olean"
  echo "Recompiled OAI.NumberTheory.DirichletL.Nonvanishing matches the cached object byte for byte."
  # Lean resolves a namespace from one library directory. Use the verified copy there.
  objects=$imports
fi
code=$(realpath "$scripts/../code")
lib="$out/lib"
mkdir "$lib"
export LEAN_PATH="$lib:$objects${OAI_EXTRA_LIBS:+:$OAI_EXTRA_LIBS}:$LEAN_PATH"
mapfile -t modules < "$scripts/modules.txt"
for module in "${modules[@]}" MillerSharp.Closed; do
  path=${module//./\/}
  base=$code
  [[ ! -f "$code/lean-4.34.1/$path.lean" ]] || base="$code/lean-4.34.1"
  mkdir -p "$(dirname "$lib/$path.olean")"
  lean -DautoImplicit=false --root="$base" -o "$lib/$path.olean" "$base/$path.lean"
  echo "built $module"
done
exec bash "$scripts/check.sh" closed "$out/checks"
