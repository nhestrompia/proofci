#!/usr/bin/env bash
# Pull and unpack the exact base inside the containerized builder before cache
# import. Remote cache entries do not carry base-image blobs; without those
# blobs BuildKit can reject otherwise valid cached runtime layers.
set -euo pipefail

test -n "${BASE_CONTEXT:?BASE_CONTEXT is required}"
work="${RUNNER_TEMP:-/tmp}/proofci-base-prime"
mkdir -p "$work"
printf 'FROM base\nRUN true\n' > "$work/Dockerfile"
docker buildx build \
  --file "$work/Dockerfile" \
  --build-context "base=$BASE_CONTEXT" \
  --output type=cacheonly \
  "$work"
