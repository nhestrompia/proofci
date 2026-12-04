# ProofCI's code on top of a published toolchain base (see toolchain/Dockerfile,
# target `toolchain`). Builds in seconds; produces the same image as the final
# stage of toolchain/Dockerfile.
ARG BASE=proofci-toolchain:base
FROM ${BASE}
COPY proofci /opt/proofci/proofci
COPY action/seccomp.json /opt/proofci/action/seccomp.json
COPY typescript/translate.mjs typescript/probe.mjs typescript/differential.mjs typescript/effect.mjs typescript/remeda.mjs typescript/paths.mjs typescript/hazard.mjs typescript/narrow.mjs typescript/hints.mjs typescript/regex.mjs typescript/mutant.mjs typescript/lean-tokens.json typescript/effect-4.1.5.manifest.json typescript/remeda-2.62.4.manifest.json typescript/bignumber.mjs typescript/bignumber-11.1.5.manifest.json /opt/proofci/typescript/

# The TypeScript bridge: Core (the model of JavaScript), the number model and the tactics that tie a
# function's Lean view to it, built once here. They are the image's, never the pull request's.
USER root
COPY spike/core/Core.lean spike/core/F64.lean spike/core/ProofciJs.lean spike/core/ProofciAsync.lean spike/core/CoreAsync.lean /opt/proofci/spike/core/
COPY spike/core/Spike/Rules.lean spike/core/Spike/LoopInd.lean spike/core/Spike/Safe.lean spike/core/Spike/Sim.lean spike/core/Spike/Tac.lean spike/core/Spike/ASim.lean /opt/proofci/spike/core/Spike/
COPY toolchain/bridge/lakefile.lean /tmp/bridge-lakefile.lean
COPY toolchain/bridge/install.sh /tmp/bridge-install.sh
COPY toolchain/runtime_prune.py /tmp/runtime_prune.py
RUN PYTHONPATH=/opt/proofci python3 -m proofci.lean_warmup /opt/proofci/lean-runtime-cache \
 && chmod -R a+rX /opt/proofci/lean-runtime-cache
RUN /tmp/bridge-install.sh && python3 /tmp/runtime_prune.py /opt/proofci/spike/core \
 && rm /tmp/bridge-lakefile.lean /tmp/bridge-install.sh /tmp/runtime_prune.py
COPY spike/core/lower.mjs spike/core/bridge3.mjs spike/core/abridge.mjs spike/core/action_bridge.mjs /opt/proofci/spike/core/
RUN chmod -R a+rX /opt/proofci/spike
USER 1000:1000
