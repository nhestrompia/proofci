#!/bin/sh
# Runs the generated dynamic pilot modules in the toolchain image. The pilot
# output directory is mounted at /pilot; the repository is read-only at /src.
set -u
PILOT=${1:-/pilot}
OUT="$PILOT/olean"
SECONDS_LIMIT=${PILOT_LEAN_TIMEOUT:-90}
mkdir -p "$OUT"
LP=$(cd /opt/proofci/spike/core && lake env printenv LEAN_PATH)
export LEAN_PATH="$LP:$OUT:$PILOT"
cd /src/spike/dynamic

run_lean() {
  name=$1
  file=$2
  if timeout "$SECONDS_LIMIT" lean "$file" >"$PILOT/$name.stdout" 2>"$PILOT/$name.stderr"; then
    echo 0 >"$PILOT/$name.status"
  else
    echo $? >"$PILOT/$name.status"
  fi
}

if [ ! -f "$OUT/Dyn.olean" ] || [ "$OUT/Dyn.olean" -ot Dyn.lean ]; then
  timeout "$SECONDS_LIMIT" lean -o "$OUT/Dyn.olean" Dyn.lean >"$PILOT/dyn-build.stdout" 2>"$PILOT/dyn-build.stderr"
  rc=$?
  echo "$rc" >"$PILOT/dyn-build.status"
  if [ "$rc" -ne 0 ]; then exit 0; fi
fi
echo 0 >"$PILOT/dyn-build.status"

# Lean refuses input files outside the current module root. Copy the generated
# files and the fixed proof into a writable temporary root inside the container.
SRC=/tmp/pilot-src
mkdir -p "$SRC"
cp "$PILOT"/*.lean "$SRC"/ 2>/dev/null || true
cp /src/tests/fixtures/dynamic-union-pilot/proofs/PilotProofs.lean "$SRC"/
cd "$SRC"

build_module() {
  mod=$1
  [ -f "$PILOT/$mod.lean" ] || return 0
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
