#!/bin/sh
# Runs the generated dynamic pilot modules in the toolchain image. The pilot
# output directory is mounted at /pilot; the repository is read-only at /src.
set -u
PILOT=${1:-/pilot}
SECONDS_LIMIT=${PILOT_LEAN_TIMEOUT:-90}
SCRATCH=$(mktemp -d /tmp/dynamic-union-pilot.XXXXXX) || exit 1
OUT="$SCRATCH/olean"
SRC="$SCRATCH/src"
mkdir -p "$OUT" "$SRC"
LP=$(cd /opt/proofci/spike/core && lake env printenv LEAN_PATH)
export LEAN_PATH="$LP:$OUT:$SRC"

# Lean refuses input files outside the current module root. Assemble only the
# named pilot inputs in the private scratch root for this invocation.
cp /src/spike/dynamic/Dyn.lean "$SRC/Dyn.lean"
for f in PilotNumber.lean PilotNumberWrong.lean PilotDiff.lean PilotWrongDiff.lean; do
  if [ -f "$PILOT/$f" ]; then cp "$PILOT/$f" "$SRC/$f"; fi
done
cp /src/tests/fixtures/dynamic-union-pilot/proofs/PilotProofs.lean "$SRC/PilotProofs.lean"
cd "$SRC"

run_lean() {
  name=$1
  file=$2
  if timeout "$SECONDS_LIMIT" lean "$file" >"$PILOT/$name.stdout" 2>"$PILOT/$name.stderr"; then
    echo 0 >"$PILOT/$name.status"
  else
    echo $? >"$PILOT/$name.status"
  fi
}

timeout "$SECONDS_LIMIT" lean -o "$OUT/Dyn.olean" Dyn.lean >"$PILOT/dyn-build.stdout" 2>"$PILOT/dyn-build.stderr"
rc=$?
echo "$rc" >"$PILOT/dyn-build.status"
if [ "$rc" -ne 0 ]; then exit 0; fi

build_module() {
  mod=$1
  [ -f "$SRC/$mod.lean" ] || return 0
  if timeout "$SECONDS_LIMIT" lean -o "$OUT/$mod.olean" "$SRC/$mod.lean" >"$PILOT/$mod.build.stdout" 2>"$PILOT/$mod.build.stderr"; then
    echo 0 >"$PILOT/$mod.build.status"
  else
    echo $? >"$PILOT/$mod.build.status"
  fi
}

build_module PilotNumber
build_module PilotNumberWrong
run_lean correct "$SRC/PilotDiff.lean"
run_lean wrong "$SRC/PilotWrongDiff.lean"
run_lean proof "$SRC/PilotProofs.lean"
exit 0
