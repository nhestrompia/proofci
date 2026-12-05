#!/usr/bin/env bash
# Select the published base or validate this run's immutable OCI artifact.
set -euo pipefail

cached=$1
hash=$2
arch=$3
artifact_root=$4

if [ "$cached" = true ]; then
  test -n "${REPO:?REPO is required}"
  ref="$REPO:base-$hash-$arch"
  # Let BuildKit resolve the verified reference directly. Pulling the mutable
  # tag into the host first would add a large copy without strengthening identity.
  echo "BASE_CONTEXT=docker-image://$ref" >> "$GITHUB_ENV"
  echo "BASE_REF=$ref" >> "$GITHUB_ENV"
  exit 0
fi

layout=$artifact_root
if [ ! -f "$layout/index.json" ]; then
  index=$(find "$artifact_root" -type f -name index.json -print -quit)
  test -n "$index"
  layout=$(dirname "$index")
fi

digest=$(python3 .github/scripts/verify_oci_layout.py "$layout" "linux/$arch")
test -n "$digest"
echo "BASE_CONTEXT=oci-layout://$layout@$digest" >> "$GITHUB_ENV"
echo "BASE_DIGEST=$digest" >> "$GITHUB_ENV"
