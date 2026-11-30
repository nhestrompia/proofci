# ts-effect

Three functions from [t3code](https://github.com/pingdotgg/t3code) that return
`Effect.Effect`, checked end to end: `resolveInteractionMode` (from
`packages/orchestrator-mcp/src/delegatedTaskModes.ts`) and `resolveProjectId` /
`resolveThreadId` (from `packages/orchestrator-mcp/src/threadAccess.ts`). The
sources are copied verbatim under `src/`; their `@t3tools/contracts` import is
aliased to `src/contracts.ts`, which keeps the declarations they use
(`Schema.TaggedError`, string-literal mode unions). MIT license in
`LICENSE-t3code.md`.

Each function either succeeds with a value or fails with an
`OrchestratorMcpFailure` typed error. The guarantees in `proofci/` state the
exact outcome for every input — which `Settled` (fulfilled or failed, with the
failure's `_tag` and fields) each input produces. The comparison runs the
programs through `Effect.runPromiseExit` and compares `Exit.fail` on `_tag` and
fields.

```sh
proofci check
```
