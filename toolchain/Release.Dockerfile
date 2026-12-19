# ProofCI's code on top of a published toolchain base (see toolchain/Dockerfile,
# target `toolchain`). The expensive trusted Lean artifacts are built in a
# narrow-input stage so BuildKit can reuse them across ordinary ProofCI changes;
# the final stage still contains the same files as the final stage of
# toolchain/Dockerfile.
ARG BASE=proofci-toolchain:base
FROM ${BASE} AS runtime-build
USER root
COPY proofci/__init__.py proofci/claims.py proofci/lean.py proofci/lean_warmup.py proofci/resources.py proofci/sandbox.py /opt/proofci/proofci/
COPY proofci/lean/ProofciJs.lean proofci/lean/ProofciAsync.lean /opt/proofci/proofci/lean/
COPY spike/core/Core.lean spike/core/F64.lean spike/core/ProofciJs.lean spike/core/ProofciAsync.lean spike/core/CoreAsync.lean /opt/proofci/spike/core/
COPY spike/core/Spike/Rules.lean spike/core/Spike/LoopInd.lean spike/core/Spike/Safe.lean spike/core/Spike/Sim.lean spike/core/Spike/Tac.lean spike/core/Spike/ASim.lean /opt/proofci/spike/core/Spike/
COPY toolchain/bridge/lakefile.lean /tmp/bridge-lakefile.lean
COPY toolchain/bridge/install.sh /tmp/bridge-install.sh
COPY toolchain/runtime_prune.py /tmp/runtime_prune.py
RUN PYTHONPATH=/opt/proofci python3 -m proofci.lean_warmup /opt/proofci/lean-runtime-cache \
 && chmod -R a+rX /opt/proofci/lean-runtime-cache
RUN /tmp/bridge-install.sh && python3 /tmp/runtime_prune.py /opt/proofci/spike/core \
 && rm /tmp/bridge-lakefile.lean /tmp/bridge-install.sh /tmp/runtime_prune.py

FROM ${BASE}
# Copy the trusted Lean artifacts built above. Runtime source validation in
# proofci.lean ignores and rebuilds any artifact whose inputs have changed, so
# cache reuse cannot make verification accept stale trusted code.
USER root
COPY --from=runtime-build /opt/proofci/lean-runtime-cache /opt/proofci/lean-runtime-cache
COPY --from=runtime-build /opt/proofci/spike/core /opt/proofci/spike/core
COPY spike/core/lower.mjs spike/core/bridge3.mjs spike/core/abridge.mjs spike/core/action_bridge.mjs /opt/proofci/spike/core/
RUN chmod -R a+rX /opt/proofci/spike /opt/proofci/lean-runtime-cache
COPY proofci /opt/proofci/proofci
COPY action/seccomp.json /opt/proofci/action/seccomp.json
COPY docs/skills/proofci/constructs.json /opt/proofci/docs/skills/proofci/constructs.json
COPY typescript/translate.mjs typescript/probe.mjs typescript/differential.mjs typescript/shrink-core.mjs typescript/shrink-driver.mjs typescript/effect.mjs typescript/remeda.mjs typescript/paths.mjs typescript/hazard.mjs typescript/narrow.mjs typescript/hints.mjs typescript/regex.mjs typescript/mutant.mjs typescript/lean-tokens.json typescript/effect-4.1.5.manifest.json typescript/remeda-2.62.4.manifest.json typescript/bignumber.mjs typescript/bignumber-11.1.5.manifest.json /opt/proofci/typescript/
USER 1000:1000
