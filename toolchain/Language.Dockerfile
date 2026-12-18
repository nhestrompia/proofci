# Language-specific runtime closures, repacked from the release image built by
# the same CI commit. The copied files are the already-built, already-tested
# artifacts; no proof artifact is regenerated, shortened or omitted from the
# closure that can execute it.
#
# The full release image remains the fallback for mixed or unknown inputs. These
# targets only remove executables and bridges the selected language cannot use:
# - rust: no Node runtime, TypeScript translator or compiled TypeScript bridge
# - typescript: no Rust compiler/toolchain, Charon or Aeneas executables
# Both retain Lean, Lake, nanoda, the complete Aeneas Lean library and pinned
# Mathlib proof artifacts (including .olean.private files), ProofCI's runtime
# proof-term cache, system helper processes and the comparator dependencies.
ARG SOURCE=proofci-toolchain:ci
ARG DEBIAN=debian:trixie-slim@sha256:f6b08b09a05725f9431502d3b5714f5c4576e82c1a84fa1debe0c24a7e0c3ec4

FROM ${SOURCE} AS source

FROM ${DEBIAN} AS base
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git zstd xz-utils \
      gcc libc6-dev libgmp10 python3 python3-yaml bubblewrap \
 && rm -rf /var/lib/apt/lists/*

FROM base AS common
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo \
    PATH=/opt/node/bin:/opt/charon/bin:/opt/aeneas:/opt/lean/bin:/opt/cargo/bin:/usr/local/bin:/usr/bin:/bin \
    PROOFCI_AENEAS_LEAN=/opt/aeneas/backends/lean PYTHONPATH=/opt/proofci
COPY --from=source /opt/lean /opt/lean
COPY --from=source /opt/aeneas/backends/lean /opt/aeneas/backends/lean
COPY --from=source /opt/proofci/proofci /opt/proofci/proofci
COPY --from=source /opt/proofci/action /opt/proofci/action
COPY --from=source /opt/proofci/docs /opt/proofci/docs
COPY --from=source /opt/proofci/lean-runtime-cache /opt/proofci/lean-runtime-cache
RUN mkdir -p /run/user /tmp/proofci-dev && chmod 1777 /run/user /tmp/proofci-dev
ENV HOME=/tmp

FROM common AS rust
COPY --from=source /opt/rustup /opt/rustup
COPY --from=source /opt/cargo /opt/cargo
COPY --from=source /opt/charon /opt/charon
COPY --from=source /opt/aeneas/aeneas /opt/aeneas/aeneas
# assemble() copies this runtime model even for Rust. The compiled TypeScript
# bridge and Node runtime are not part of the Rust closure.
COPY --from=source /opt/proofci/spike/core/F64.lean /opt/proofci/spike/core/F64.lean
USER 1000:1000
WORKDIR /work
ENTRYPOINT ["python3", "-m", "proofci"]

FROM common AS typescript
COPY --from=source /opt/node /opt/node
COPY --from=source /opt/proofci/tools/node_modules /opt/proofci/tools/node_modules
COPY --from=source /opt/proofci/typescript /opt/proofci/typescript
COPY --from=source /opt/proofci/spike /opt/proofci/spike
USER 1000:1000
WORKDIR /work
ENTRYPOINT ["python3", "-m", "proofci"]
